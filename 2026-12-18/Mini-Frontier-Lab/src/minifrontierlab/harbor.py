# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# This source code is licensed under the MIT license found in the
# LICENSE file in the root directory of this source tree.

"""Run one Harbor task folder with `harbor run`, adapted to a provider where the provider needs it."""

from __future__ import annotations

import json
import os
import re
import shlex
import shutil
import subprocess
import tomllib
from collections.abc import Mapping, Sequence
from pathlib import Path

# Modal serves H200s for a plain "H100" request; "H100!" pins the type. Daytona takes the plain names.
GPU_SPELLING = {"modal": {"H100": "H100!", "H200": "H200"}}
MODAL_MAX_CPUS = 64  # the most a Modal sandbox can have
DAYTONA_LABELS = {"project": "mfl"}  # on every Daytona sandbox, so that the benchmark's can be told from others


def daytona_labels(environ: dict[str, str] | None = None) -> dict[str, str]:
    """The labels of this machine's sandboxes. MFL_WORKER names the machine that launches (worker=<name>), so that
    several machines on one Daytona account can each list, and delete, only their own sandboxes."""
    worker = (os.environ if environ is None else environ).get("MFL_WORKER", "").strip()
    return {**DAYTONA_LABELS, **({"worker": worker} if worker else {})}


# Harbor's Daytona environment with what a long run needs, such as large deliveries passed from sandbox to sandbox.
DAYTONA_HANDOFF = "minifrontierlab.daytona_handoff:DaytonaHandoff"


def gpu_types(task_dir: Path, grader: bool = False) -> list[str]:
    """The GPU types the task's agent machine may have, as plain names.

    With `grader`, the grader's machine: its own list when the task gives one, else the agent's."""
    config = tomllib.loads((task_dir / "task.toml").read_text())
    listed = config.get("environment", {}).get("gpu_types")
    if grader:
        listed = config.get("verifier", {}).get("environment", {}).get("gpu_types") or listed
    return [name.rstrip("!") for name in listed or []]


def without_artifact(text: str, path: str) -> str:
    """A task.toml's text with the entry for `path`, a string or a one-line table, taken out of its artifact list."""
    start = re.search(r"^artifacts\s*=", text, re.M).end()
    quoted = f'"{re.escape(path)}"'
    entry = rf"(\{{[^{{}}]*{quoted}[^{{}}]*\}}|{quoted})\s*,?"
    return text[:start] + re.sub(entry, "", text[start:], count=1)


def for_provider(
    task_dir: Path,
    env: str,
    gpu_type: str | None,
    copies: Path,
    solution: str | None = None,
    grader_only: bool = False,
    absent: Sequence[str] = (),
) -> tuple[Path, str | None, list[str]]:
    """The folder to run on this provider, the GPU type it asks for, and what was adapted.

    A GPU task runs on one type: the given one, or the task's only one. The agent's machine and the grader's both ask
    the provider for that type in the provider's spelling, and on Modal no machine asks for more than 64 CPUs.
    `solution` names another solution folder of the task (solution_frontier) that the oracle agent runs in place of
    solution/. With `grader_only` no agent runs, so the type is one the grader's machine may have. `absent` names
    declared artifacts that were not delivered, so that this grading does without them. The task folder itself is never
    edited: when the run has to differ from it, it uses a copy under `copies`.
    """
    listed = gpu_types(task_dir, grader=grader_only)
    if listed and gpu_type is None:
        if len(listed) > 1:
            raise SystemExit(f"{task_dir.name} runs on {' or '.join(listed)}: choose one with --gpu-type")
        gpu_type = listed[0]
    if gpu_type and gpu_type not in listed:
        refused = "is not graded on" if grader_only else "has no bars for"
        raise SystemExit(f"{task_dir.name} {refused} {gpu_type}; its GPU types: {', '.join(listed) or 'none'}")
    notes: list[str] = []
    text = (task_dir / "task.toml").read_text()
    adapted = text
    if gpu_type:
        spelled = GPU_SPELLING.get(env, {}).get(gpu_type, gpu_type)
        adapted = re.sub(r"^(gpu_types\s*=\s*)\[[^\]]*\]", lambda m: f'{m.group(1)}["{spelled}"]', adapted, flags=re.M)
        if adapted != text:
            notes.append(f"every machine asks {env} for {spelled}")
    if env == "modal":

        def cap(match: re.Match) -> str:
            if int(match.group(2)) > MODAL_MAX_CPUS:
                notes.append(f"{match.group(2)} CPUs lowered to {MODAL_MAX_CPUS}, the most a Modal sandbox has")
                return f"{match.group(1)}{MODAL_MAX_CPUS}"
            return match.group(0)

        adapted = re.sub(r"^(cpus\s*=\s*)(\d+)", cap, adapted, flags=re.M)
    for path in absent:
        adapted = without_artifact(adapted, path)
        notes.append(f"{path} was not delivered; the task does not require it, so this grading does without it")
    other = bool(solution) and solution != "solution"
    if other:
        if not (task_dir / solution / "solve.sh").is_file():
            raise SystemExit(f"{task_dir.name} has no {solution}/solve.sh")
        notes.append(f"the oracle agent runs {solution}/ in place of solution/")
    if adapted == text and not other:
        return task_dir, gpu_type, notes
    dest = copies / task_dir.name
    if dest.exists():
        shutil.rmtree(dest)
    skip = shutil.ignore_patterns("__pycache__", "solution_frontier")

    def left_out(folder: str, names: list[str]) -> set[str]:
        out = set(skip(folder, names))
        if other and Path(folder) == task_dir:
            out.add("solution")
        return out

    shutil.copytree(task_dir, dest, symlinks=True, ignore=left_out)
    if other:
        shutil.copytree(
            task_dir / solution, dest / "solution", symlinks=True, ignore=shutil.ignore_patterns("__pycache__")
        )
    (dest / "task.toml").write_text(adapted)
    return dest, gpu_type, notes


def command(
    task_dir: Path,
    env: str,
    agent: str,
    jobs_dir: Path,
    *,
    model: str | None = None,
    effort: str | None = None,
    job_name: str | None = None,
    verify: bool = True,
    artifacts: Sequence[str] = (),
    direct_handoff: bool = False,
    handoff: Mapping[str, object] | None = None,
    holder_region: str | None = None,
    init_env: Sequence[str] = (),
    extra: Sequence[str] = (),
) -> list[str]:
    """The `harbor run` command for one trial of one task folder.

    `direct_handoff`: on Daytona, a large declared artifact goes from the agent's sandbox to the grader's through a
    holder sandbox, not through this machine.
    `handoff`: on Daytona, more options of that hand-over (daytona_handoff.py), as a chain stage needs them.
    `holder_region`: on Daytona, the region for the holder and for a sandbox that asks for no GPU.
    `init_env`: on Daytona, names of this machine's environment variables that the task's setup step gets (the
    address of a hosted input, for example); the agent's commands do not get them."""
    direct_handoff = direct_handoff and env == "daytona"
    cmd = [
        "harbor",
        "run",
        "--path",
        str(task_dir),
        "--env",
        DAYTONA_HANDOFF if env == "daytona" else env,
        "--agent",
        agent,
        "--jobs-dir",
        str(jobs_dir),
        "--n-concurrent",
        "1",
        "--yes",
    ]
    if model:
        cmd += ["--model", model]
    if effort:
        cmd += ["--effort", effort]
    if job_name:
        cmd += ["--job-name", job_name]
    if not verify:
        cmd.append("--disable-verification")
    for path in artifacts:
        cmd += ["--artifact", path]
    if env == "daytona":
        cmd += ["--ek", "labels=" + json.dumps(daytona_labels(), separators=(",", ":"))]
        if init_env:
            cmd += ["--ek", "init_env=" + ",".join(init_env)]
    if direct_handoff:
        cmd += ["--ek", "direct_handoff=true"]
        for name, value in (handoff or {}).items():
            cmd += ["--ek", f"{name}={value}"]
    if env == "daytona" and holder_region:
        cmd += ["--ek", f"holder_target={holder_region}"]
    return [*cmd, *extra]


def daytona_region(env: str, gpu_type: str | None, region: str | None) -> dict[str, str]:
    """The environment variable that sends a GPU task's sandboxes to a Daytona region, such as a dedicated pool.

    Only for a GPU task: a sandbox without GPUs stays in the account's default region."""
    return {"DAYTONA_TARGET": region} if env == "daytona" and gpu_type and region else {}


def run(cmd: Sequence[str], variables: dict[str, str] | None = None) -> int:
    """Print the command and run it, with extra environment variables if given."""
    prefix = "".join(f"{name}={value} " for name, value in (variables or {}).items())
    print(f"$ {prefix}{shlex.join(cmd)}", flush=True)
    env = {**os.environ, **(variables or {})}
    process = subprocess.Popen(list(cmd), env=env)
    try:
        return process.wait()
    except KeyboardInterrupt:  # Ctrl-C reached Harbor too, which now deletes its sandboxes: give it the time
        print("waiting for Harbor to delete its sandboxes; Ctrl-C again to leave it", flush=True)
        return process.wait()


def trial_dirs(jobs_dir: Path) -> list[Path]:
    """The trial folders under a jobs folder (<jobs>/<job>/<trial>/), oldest first."""
    trials = [path.parent for path in jobs_dir.glob("*/*/result.json") if (path.parent / "config.json").is_file()]
    return sorted(trials, key=lambda path: (path.stat().st_mtime, path.name))
