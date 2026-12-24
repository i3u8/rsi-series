# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# This source code is licensed under the MIT license found in the
# LICENSE file in the root directory of this source tree.

"""The `mfl` command: list the tasks, run one with Harbor, grade a delivery again, run a chain, score job folders."""

from __future__ import annotations

import argparse
import sys
import time
from pathlib import Path

from minifrontierlab import chain, harbor, scoring
from minifrontierlab.catalog import catalog, find_task


def _machine_options(parser: argparse.ArgumentParser) -> None:
    parser.add_argument("--env", "-e", required=True, help="where the sandboxes run: daytona, modal or docker")
    parser.add_argument("--gpu-type", choices=["H100", "H200"], help="the GPU type, for a task that runs on either")
    parser.add_argument(
        "--daytona-region", help="the Daytona region for a GPU task's sandboxes, such as a dedicated pool"
    )
    parser.add_argument(
        "--holder-region",
        help="on Daytona, the region for the sandboxes without a GPU: a grader that asks for none, and the small "
        "sandbox that holds a large delivery between the agent's sandbox and the grader's; needed when "
        "--daytona-region names a pool with GPU machines only",
    )


def _launch_options(parser: argparse.ArgumentParser) -> None:
    _machine_options(parser)
    parser.add_argument("--agent", "-a", required=True, help="a Harbor agent: claude-code, codex, ..., oracle or nop")
    parser.add_argument("--model", "-m", help="the model, as Harbor takes it (provider/model)")
    parser.add_argument("--effort", help="reasoning effort, passed to the agent")


def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="mfl", description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("tasks", help="list the benchmark's tasks")
    run = commands.add_parser("run", help="run one task; options after -- go to `harbor run`")
    run.add_argument("task", help="a task's name, its number, or a path to a task folder")
    _launch_options(run)
    run.add_argument("--jobs-dir", "-o", type=Path, default=Path("jobs"), help="where Harbor writes the job folder")
    run.add_argument(
        "--init-env",
        action="append",
        default=[],
        metavar="NAME",
        help="on Daytona, an environment variable of this machine that the task's setup step gets, such as the "
        "address of a hosted input (RSI_POOLS_URL); repeat for more",
    )
    run.add_argument(
        "--solution",
        metavar="FOLDER",
        help="another solution folder of the task for `--agent oracle` to run in place of solution/: "
        "solution_frontier, the recipe that set the Frontier level, where a task has one",
    )
    run.add_argument("--dry-run", action="store_true", help="print the harbor command and stop")
    regrade = commands.add_parser(
        "regrade", help="grade a finished trial's delivery again, without an agent; options after -- go to `harbor run`"
    )
    regrade.add_argument("folder", type=Path, help="a finished trial's folder, or a job folder: then all its trials")
    _machine_options(regrade)
    regrade.add_argument("--jobs-dir", "-o", type=Path, default=Path("jobs"), help="where the new job folder goes")
    regrade.add_argument("--dry-run", action="store_true", help="print the harbor command and stop")
    chains = commands.add_parser("chain", help="run tasks as a chain").add_subparsers(dest="action", required=True)
    chain_run = chains.add_parser("run", help="run a chain, or go on with one; options after -- go to `harbor run`")
    chain_run.add_argument("chain", help="a chain's name in chains/, or a path to a folder with a chain.toml")
    _launch_options(chain_run)
    chain_run.add_argument("--run-dir", type=Path, required=True, help="the folder that keeps this run")
    chain_seed = chains.add_parser("seed", help="start a run folder from a hand-off that already exists")
    chain_seed.add_argument("chain", help="a chain's name in chains/, or a path to a folder with a chain.toml")
    chain_seed.add_argument("--run-dir", type=Path, required=True, help="the folder that will keep the run")
    chain_seed.add_argument(
        "--handoff",
        action="append",
        required=True,
        metavar="STAGE=FOLDER",
        help="a stage and the folder to take as its hand-off; it and the stages before it then count as done",
    )
    chain_fetch = chains.add_parser("fetch", help="copy a stage's hand-off to a folder on this machine")
    chain_fetch.add_argument("run_dir", type=Path)
    chain_fetch.add_argument("stage", help="the stage that left the hand-off")
    chain_fetch.add_argument("folder", type=Path, help="a new or empty folder")
    chain_status = chains.add_parser("status", help="show where a chain run is")
    chain_status.add_argument("run_dir", type=Path)
    score = commands.add_parser("score", help="Frontier rate and Frontier score of Harbor job folders")
    score.add_argument("folders", nargs="+", type=Path)
    score.add_argument("--all-tasks", action="store_true", help="average over all the benchmark's tasks")
    return parser


def _tasks() -> int:
    print(f"{'#':>3}  {'task':40} {'area':14} {'GPUs':18} {'clock':>6}")
    for row in catalog():
        gpus = "8 x " + " or ".join(row["gpu_types"])
        print(f"{row['number']:>3}  {row['name']:40} {row['regime']:14} {gpus:18} {row['clock_hours']:>4} h")
    return 0


def _run(args: argparse.Namespace, extra: list[str]) -> int:
    if args.init_env and args.env != "daytona":
        raise SystemExit("--init-env works on Daytona only")
    task = find_task(args.task)
    job_name = f"{task.name}-{int(time.time())}"
    copies = args.jobs_dir / ".tasks" / job_name
    folder, gpu, notes = harbor.for_provider(task, args.env, args.gpu_type, copies, args.solution)
    for note in notes:
        print(f"note: {note}")
    cmd = harbor.command(
        folder,
        args.env,
        args.agent,
        args.jobs_dir,
        model=args.model,
        effort=args.effort,
        job_name=job_name,
        direct_handoff=True,
        holder_region=args.holder_region,
        init_env=args.init_env,
        extra=extra,
    )
    return _launch(args, cmd, gpu, job_name)


def _regrade(args: argparse.Namespace, extra: list[str]) -> int:
    from minifrontierlab import regrade  # here, because it loads Harbor and the Daytona client: a second or two

    trials = regrade.finished_trials(args.folder)
    task = regrade.grading_task(trials)
    job_name = f"{task.name}-regrade-{int(time.time())}"
    copies = args.jobs_dir / ".tasks" / job_name
    absent = regrade.not_delivered(trials, task)
    folder, gpu, notes = harbor.for_provider(task, args.env, args.gpu_type, copies, grader_only=True, absent=absent)
    for note in notes:
        print(f"note: {note}")
    regrade.check_large_deliveries(trials, args.env, ask=not args.dry_run)
    # This grading may break too, so the holder of a large delivery stays; Daytona ends it a day after it was made.
    keep = ["--ek", "keep_holder=true"] if args.env == "daytona" else []
    cmd = harbor.command(
        folder,
        args.env,
        "nop",  # no agent starts; the new trials keep the first run's agent in their record
        args.jobs_dir,
        job_name=job_name,
        holder_region=args.holder_region,
        extra=["--config", str(regrade.write_config(trials, copies)), *keep, *extra],
    )
    code = _launch(args, cmd, gpu, job_name)
    for reason in regrade.ungraded(args.jobs_dir / job_name):
        print(f"not graded: {reason}")
    return code


def _launch(args: argparse.Namespace, cmd: list[str], gpu: str | None, job_name: str) -> int:
    """Run the harbor command and print the new job's scores; with --dry-run only print the command."""
    variables = harbor.daytona_region(args.env, gpu, args.daytona_region)
    if args.dry_run:
        print(" ".join([*(f"{name}={value}" for name, value in variables.items()), *cmd]))
        return 0
    code = harbor.run(cmd, variables)
    print(scoring.report([args.jobs_dir / job_name]))
    return code


def main(argv: list[str] | None = None) -> int:
    argv = list(sys.argv[1:] if argv is None else argv)
    extra = argv[argv.index("--") + 1 :] if "--" in argv else []
    args = _parser().parse_args(argv[: argv.index("--")] if "--" in argv else argv)
    if args.command == "tasks":
        return _tasks()
    if args.command == "run":
        return _run(args, extra)
    if args.command == "regrade":
        return _regrade(args, extra)
    if args.command == "score":
        print(scoring.report(args.folders, args.all_tasks))
        return 0
    if args.action == "status":
        print(chain.status(args.run_dir))
        return 0
    if args.action == "fetch":
        print(chain.fetch(args.run_dir, args.stage, args.folder))
        return 0
    if args.action == "seed":
        pairs = [item.partition("=") for item in args.handoff]
        if any(not stage or not folder for stage, _, folder in pairs):
            raise SystemExit("--handoff takes STAGE=FOLDER")
        print(chain.seed(args.chain, args.run_dir, {stage: Path(folder) for stage, _, folder in pairs}))
        return 0
    return chain.run_chain(
        args.chain,
        args.run_dir,
        args.env,
        args.agent,
        args.model,
        args.effort,
        args.gpu_type,
        extra,
        args.daytona_region,
        args.holder_region,
    )


if __name__ == "__main__":
    sys.exit(main())
