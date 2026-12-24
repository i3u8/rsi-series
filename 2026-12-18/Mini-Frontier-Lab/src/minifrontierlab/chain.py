# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# This source code is licensed under the MIT license found in the
# LICENSE file in the root directory of this source tree.

"""Run Harbor tasks as a chain: each stage starts from what the stage before it left.

A chain is a folder with a chain.toml:

    name = "smoke-chain"

    [[stage]]
    name = "first"
    task = "tasks/step"         # any Harbor task folder: a path in the chain's folder, or a task of this repository

    [[stage]]
    name = "second"
    task = "tasks/step"

    [final]                     # optional: a task graded on the last stage's hand-off
    task = "tasks/final"
    agent = "oracle"            # the agent that the final task always runs with; by default `nop`

Each stage is one `harbor run` in its own sandbox, and the stages run in the order of the file. A stage leaves its
hand-off in /app/loop/out; Harbor collects that folder, and the image of the next stage is built with the hand-off
unpacked in /app/loop/in. Only the final task is graded.
On Daytona a hand-off of 500 MB or more does not come to this machine. It waits in a small holder sandbox, only a marker
is kept here, and the next stage downloads it from the holder when it starts (daytona_handoff.py). A holder is deleted
once the next stage is done; that of the last stage, the trained model, stays for HOLDER_TTL_MIN, and `mfl chain fetch`
downloads the hand-off from it. A hand-off of that size that is on this machine, such as one given to
`mfl chain seed`, goes to a holder too, for as long as the stage that starts from it runs.
A run folder keeps every stage's job folder and hand-off, and `mfl chain run` with the same run folder goes on with
the stages that are not done. `mfl chain seed` starts a run folder from a hand-off that already exists, such as a
checkpoint of an earlier run: that stage and the stages before it then count as done.
"""

from __future__ import annotations

import json
import shutil
import sys
import tarfile
import time
import tomllib
from collections.abc import Sequence
from pathlib import Path
from types import ModuleType

from minifrontierlab import harbor
from minifrontierlab.catalog import find_task
from minifrontierlab.paths import CHAINS

HANDOFF_OUT = "/app/loop/out"
HANDOFF_IN = "/app/loop/in"
HOLDER_TTL_MIN = 3 * 24 * 60  # a stage takes up to 12 h, and a chain may be gone on with a day later
DIRECT_MIN_MB = 500  # on Daytona, the size from which a hand-off goes through a holder
STAGE_KEYS = {"name", "task", "agent"}
DOCKERFILE_LINES = f"""
# Added by `mfl chain`: the hand-off of the stage before this one.
COPY handoff.tar /tmp/handoff.tar
RUN mkdir -p {HANDOFF_IN} && tar -xf /tmp/handoff.tar -C {HANDOFF_IN} && rm /tmp/handoff.tar
"""


def load(ref: str) -> tuple[Path, dict]:
    """A chain's folder and its chain.toml, from a path or the name of a chain in chains/."""
    folder = Path(ref) if (Path(ref) / "chain.toml").is_file() else CHAINS / ref
    if not (folder / "chain.toml").is_file():
        raise SystemExit(f"no chain.toml in {ref} or in chains/{ref}")
    return folder.resolve(), tomllib.loads((folder / "chain.toml").read_text())


def stages(chain: dict) -> list[dict]:
    """The chain's stages in order, each with the name of the stage before it (`after`). [final] is the last one, and
    the only one that is graded (`grade`)."""
    listed = [(stage, False) for stage in chain.get("stage", [])]
    if "final" in chain:
        listed.append(({"name": "final", "agent": "nop", **chain["final"]}, True))
    out: list[dict] = []
    for stage, final in listed:
        unknown = sorted(set(stage) - STAGE_KEYS)
        if unknown:
            raise SystemExit(
                f"stage {stage.get('name')}: a stage has no key {', '.join(unknown)}. Its keys are name, task and "
                "agent, and the stages run in the order of the file"
            )
        if stage["name"] in [one["name"] for one in out]:
            raise SystemExit(f"two stages are named {stage['name']}")
        out.append({**stage, "after": out[-1]["name"] if out else None, "grade": final})
    return out


def task_folder(chain_dir: Path, ref: str) -> Path:
    return chain_dir / ref if (chain_dir / ref / "task.toml").is_file() else find_task(ref)


def _daytona() -> ModuleType:
    """The hand-over between Daytona sandboxes, loaded when a chain runs: the Daytona packages take a second."""
    from minifrontierlab import daytona_handoff

    return daytona_handoff


def in_holder(handoff: Path) -> dict | None:
    """The marker in a stage's hand-off folder, if the hand-off itself waits in a holder sandbox on Daytona."""
    return _daytona().read_marker(handoff / _daytona().MARKER)


def to_send(handoff: Path, launch: dict) -> bool:
    """Whether a hand-off is on this machine and goes to the next stage through a holder, for its size."""
    if launch["env"] != "daytona" or in_holder(handoff):
        return False
    given = [word.partition("=")[2] for word in launch["extra"] if word.startswith("direct_min_mb=")]
    size = sum(path.stat().st_size for path in handoff.rglob("*") if path.is_file() and not path.is_symlink())
    return size >= int((given or [DIRECT_MIN_MB])[-1]) * 2**20


def _owned_by_root(member: tarfile.TarInfo) -> tarfile.TarInfo:
    member.uid = member.gid = 0
    member.uname = member.gname = "root"
    return member


def prepare(task_dir: Path, dest: Path, handoff: Path | None) -> Path:
    """A copy of a task folder whose image holds a hand-off in /app/loop/in. The task is not edited.

    A hand-off that waits in a holder adds nothing to the image: the stage's sandbox gets it when it starts."""
    if dest.exists():
        shutil.rmtree(dest)
    shutil.copytree(task_dir, dest, symlinks=True, ignore=shutil.ignore_patterns("__pycache__", "solution_frontier"))
    if handoff is not None and in_holder(handoff) is None:
        dockerfile = dest / "environment" / "Dockerfile"
        if not dockerfile.is_file():
            raise SystemExit(f"{task_dir}: a task in a chain needs an environment/Dockerfile")
        with tarfile.open(dest / "environment" / "handoff.tar", "w") as archive:
            archive.add(handoff, arcname=".", filter=_owned_by_root)
        dockerfile.write_text(dockerfile.read_text().rstrip("\n") + "\n" + DOCKERFILE_LINES)
    return dest


def declares_handoff(task_dir: Path) -> bool:
    """Whether the task's own artifact list names the hand-off folder; Harbor then collects it without being asked."""
    entries = tomllib.loads((task_dir / "task.toml").read_text()).get("artifacts", [])
    return HANDOFF_OUT in [entry if isinstance(entry, str) else entry.get("source") for entry in entries]


def collected_handoff(jobs_dir: Path) -> Path | None:
    """The folder where Harbor put the stage's hand-off folder, if the stage left a file in it.

    It may hold only the marker of a hand-off that waits in a holder. Empty folders are no hand-off: some stages' images
    have them in the hand-off folder from the start."""
    for trial in reversed(harbor.trial_dirs(jobs_dir)):
        try:
            entries = json.loads((trial / "artifacts" / "manifest.json").read_text())
        except (OSError, ValueError):
            continue
        for entry in entries:
            folder = trial / str(entry.get("destination"))
            if entry.get("source") == HANDOFF_OUT and entry.get("status") == "ok" and folder.is_dir():
                if any(not path.is_dir() for path in folder.rglob("*")):
                    return folder
    return None


def last_result(jobs_dir: Path) -> dict:
    """Harbor's result of the stage's last trial; empty if there is none."""
    trials = harbor.trial_dirs(jobs_dir)
    return json.loads((trials[-1] / "result.json").read_text()) if trials else {}


def with_steps(result: dict) -> list[dict]:
    """A trial's result and those of its steps: in a task with [[steps]], each step has its own agent run."""
    return [result, *(result.get("step_results") or [])]


def rewards(jobs_dir: Path) -> dict | None:
    """What the grader reported for the stage's last trial, if it was graded."""
    return (last_result(jobs_dir).get("verifier_result") or {}).get("rewards")


def not_started(jobs_dir: Path) -> str | None:
    """Why the stage's agent never started, or None if it did.

    A stage that failed before that, for want of its input for example, is not done, and the hand-off it starts from is
    still needed."""
    result = last_result(jobs_dir)
    if any(part.get("agent_execution") for part in with_steps(result)):
        return None
    reason = (result.get("exception_info") or {}).get("exception_message") or "Harbor gives no reason"
    return " ".join(reason.split())[:800]


def cut_short(jobs_dir: Path) -> bool:
    """Whether the stage's last trial ended with an error that is not the agent's own, such as a fault of the model's
    API: an error after which Harbor counts no reward. Such a stage may well be run again."""
    errors = [part.get("exception_info") or {} for part in with_steps(last_result(jobs_dir))]
    return any((error.get("policy") or {}).get("has_valid_reward") is False for error in errors)


def unreachable(stage: dict, todo: list[dict], run_dir: Path, env: str) -> str | None:
    """Why a stage cannot get the hand-off it starts from, or None if it can. Asked before a machine starts.

    When its holder is gone, the stage before has to run again, and so has each one before that whose own input is gone
    too, which is the usual case: a holder is deleted once its hand-off has served."""
    after = {one["name"]: one["after"] for one in todo}
    again: list[str] = []
    name = stage["after"]
    while name is not None and (marker := in_holder(run_dir / "stages" / name / "handoff")) is not None:
        if env != "daytona":
            return f"the hand-off of stage {name} is in a Daytona sandbox: use --env daytona"
        if not _daytona().holder_gone(marker):
            break
        again.insert(0, name)
        name = after[name]
    if not again:
        return None
    which = f"stages {', '.join(again[:-1])} and {again[-1]}" if again[1:] else f"stage {again[0]}"
    return (
        f"the Daytona sandbox with the hand-off of stage {stage['after']} no longer exists: run {which} again (write "
        f'"again" in place of "done" in {run_dir / "state.json"}, then repeat this command)'
    )


def clear(folder: Path) -> None:
    """Remove a stage's folder, and first the holders of its last try: the one with its hand-off, and the one with the
    input that this machine sent.

    When `mfl` was stopped while that try was graded, only Harbor's own folder has the marker of the hand-off."""
    marker = _daytona().MARKER
    paths = [folder / "handoff" / marker, folder / "input" / marker]
    paths += folder.glob(f"jobs/*/*/artifacts{HANDOFF_OUT}/{marker}")
    earlier = {found["holder"]: found for found in map(_daytona().read_marker, paths) if found}
    for found in earlier.values():
        _daytona().delete_holder(found)
    if folder.exists():
        shutil.rmtree(folder)


def run_stage(stage: dict, chain_dir: Path, run_dir: Path, needed: bool, launch: dict) -> tuple:
    """Run one stage in <run_dir>/stages/<name>/. Returns its state and, if it was graded, what the grader reported.

    `needed`: another stage comes after this one, so it has to leave a hand-off. `launch`: env, agent, model, effort,
    gpu_type, region, holder_region, extra."""
    folder = run_dir / "stages" / stage["name"]
    handoff = run_dir / "stages" / stage["after"] / "handoff" if stage["after"] else None
    clear(folder)
    folder.mkdir(parents=True)
    source = task_folder(chain_dir, stage["task"])
    send = handoff is not None and to_send(handoff, launch)
    task_dir = prepare(source, folder / "task" / source.name, None if send else handoff)
    task_dir, gpu, notes = harbor.for_provider(task_dir, launch["env"], launch["gpu_type"], folder / "provider")
    for note in notes:
        print(f"stage {stage['name']}: {note}", flush=True)
    if send:
        cmd = [sys.executable, "-m", "minifrontierlab.daytona_handoff", str(handoff), str(folder / "input")]
        cmd += ["--region", launch["holder_region"]] if launch.get("holder_region") else []
        if harbor.run(cmd) != 0:
            return f"not started, the hand-off of stage {stage['after']} did not reach Daytona", None
        handoff = folder / "input"  # with the marker
    over = {"handoff_out": HANDOFF_OUT, "keep_holder": "true", "holder_ttl_min": HOLDER_TTL_MIN}
    if handoff and in_holder(handoff):
        over |= {"handoff_marker": (handoff / _daytona().MARKER).resolve(), "handoff_into": HANDOFF_IN}
    own_agent = "agent" in stage
    cmd = harbor.command(
        task_dir,
        launch["env"],
        stage.get("agent", launch["agent"]),
        folder / "jobs",
        model=None if own_agent else launch["model"],
        effort=None if own_agent else launch["effort"],
        verify=stage["grade"],
        artifacts=[] if declares_handoff(task_dir) else [HANDOFF_OUT],
        direct_handoff=True,
        handoff=over,
        holder_region=launch.get("holder_region"),
        extra=launch["extra"],
    )
    variables = harbor.daytona_region(launch["env"], gpu, launch["region"])
    try:
        harbor.run(cmd, variables)
    finally:
        if send:
            _daytona().delete_holder(in_holder(handoff))
    collected = collected_handoff(folder / "jobs")
    if collected is not None:
        if launch["env"] != "daytona":  # only our Daytona environment writes markers: this one is the agent's
            (collected / _daytona().MARKER).unlink(missing_ok=True)
        shutil.copytree(collected, folder / "handoff", symlinks=True)
    graded = rewards(folder / "jobs") if stage["grade"] else None
    reason = not_started(folder / "jobs")
    if reason is not None:
        return f"not started, {reason}", graded
    if needed and collected is None:
        return "no hand-off", graded
    if stage["grade"] and graded is None:
        return "not graded", graded
    return "done", graded


def run_chain(
    ref: str,
    run_dir: Path,
    env: str,
    agent: str,
    model: str | None = None,
    effort: str | None = None,
    gpu_type: str | None = None,
    extra: Sequence[str] = (),
    region: str | None = None,
    holder_region: str | None = None,
) -> int:
    """Run the stages that are not done yet, in order, each once the stage before it is done. 0 when all are done."""
    chain_dir, chain = load(ref)
    todo = stages(chain)
    launch = {
        "env": env,
        "agent": agent,
        "model": model,
        "effort": effort,
        "gpu_type": gpu_type,
        "region": region,
        "holder_region": holder_region,
        "extra": extra,
    }
    run_dir.mkdir(parents=True, exist_ok=True)
    state_path = run_dir / "state.json"
    state = json.loads(state_path.read_text()) if state_path.is_file() else {}
    state = {"chain": chain.get("name", chain_dir.name), "stages": {}, "rewards": {}, **state}
    following = {stage["after"]: stage["name"] for stage in todo if stage["after"]}

    def used_up(name: str) -> bool:
        """Whether a stage's hand-off has served: the stage after it is done and was not cut short. What [final]
        evaluates, the trained model, and the last stage's hand-off are results, and stay."""
        after = following.get(name)
        if after is None or after == "final":
            return False
        return state["stages"].get(after) == "done" and not cut_short(run_dir / "stages" / after / "jobs")

    def drop_served(name: str) -> None:
        marker = in_holder(run_dir / "stages" / name / "handoff")
        if marker is not None and used_up(name) and not _daytona().holder_gone(marker):
            if _daytona().delete_holder(marker):
                print(f"stage {name}: its hand-off has served, and the sandbox that held it is deleted", flush=True)

    def finish(stage: dict, result: tuple) -> None:
        state["stages"][stage["name"]], graded = result
        state["rewards"].pop(stage["name"], None)
        if graded is not None:
            state["rewards"][stage["name"]] = graded
        state_path.write_text(json.dumps(state, indent=1) + "\n")
        print(f"stage {stage['name']}: {result[0]}" + (f", {graded}" if graded is not None else ""), flush=True)
        if stage["after"]:
            drop_served(stage["after"])

    for stage in todo:
        if state["stages"].get(stage["name"]) == "done":
            print(f"stage {stage['name']}: done before, kept")
    for stage in todo:
        name, after = stage["name"], stage["after"]
        if state["stages"].get(name) == "done":
            continue
        if after is not None and state["stages"].get(after) != "done":
            finish(stage, (f"not run, stage {after} is not done", None))
            continue
        reason = unreachable(stage, todo, run_dir, env)
        if reason is not None:
            finish(stage, (f"not run, {reason}", None))
            continue
        print(f"stage {name}: starting {stage['task']}", flush=True)
        state["stages"][name] = "running"
        state_path.write_text(json.dumps(state, indent=1) + "\n")
        finish(stage, run_stage(stage, chain_dir, run_dir, name in following, launch))
    for stage in todo:
        drop_served(stage["name"])  # also one whose deletion failed, or that an earlier run did not come to
        marker = in_holder(run_dir / "stages" / stage["name"] / "handoff")
        if marker is not None and not used_up(stage["name"]) and not _daytona().holder_gone(marker):
            until = time.strftime("%b %d %Y, %H:%M %Z", time.localtime(marker["until"]))
            print(
                f"stage {stage['name']}: its hand-off ({marker['bytes'] / 1e9:.1f} GB) is in Daytona sandbox "
                f"{marker['holder']} until {until}; `mfl chain fetch {run_dir} {stage['name']} <folder>` downloads it"
            )
    return 0 if all(state["stages"].get(stage["name"]) == "done" for stage in todo) else 1


def seed(ref: str, run_dir: Path, handoffs: dict[str, Path]) -> str:
    """Start a run folder from hand-offs that already exist.

    Each named stage gets the given folder as its hand-off, and it and every stage before it count as done, so
    `mfl chain run` with this run folder goes on with the stages after them."""
    chain_dir, chain = load(ref)
    by_name = {stage["name"]: stage for stage in stages(chain)}
    for name, source in handoffs.items():
        if name not in by_name or name == "final":
            raise SystemExit(f"{name} is not a stage of this chain that leaves a hand-off")
        if not source.is_dir() or not any(source.iterdir()):
            raise SystemExit(f"{source} is not a folder with a hand-off in it")
        if in_holder(source):  # that run deletes the holder, or this one would
            raise SystemExit(f"{source} has only a marker, the hand-off is on Daytona: get it with `mfl chain fetch`")
    run_dir.mkdir(parents=True, exist_ok=True)
    state_path = run_dir / "state.json"
    state = json.loads(state_path.read_text()) if state_path.is_file() else {}
    state = {"chain": chain.get("name", chain_dir.name), "stages": {}, "rewards": {}, **state}
    for name, source in handoffs.items():
        folder = run_dir / "stages" / name
        clear(folder)
        shutil.copytree(source, folder / "handoff", symlinks=True)
        stage = by_name[name]
        while stage is not None:
            state["stages"][stage["name"]] = "done"
            state["rewards"].pop(stage["name"], None)
            stage = by_name.get(stage["after"])
    state_path.write_text(json.dumps(state, indent=1) + "\n")
    return status(run_dir)


def fetch(run_dir: Path, name: str, folder: Path) -> str:
    """Put a stage's hand-off into a folder on this machine, from its holder sandbox or from the run folder."""
    handoff = run_dir / "stages" / name / "handoff"
    if not handoff.is_dir():
        raise SystemExit(f"{run_dir} holds no hand-off of a stage {name}")
    if folder.exists() and (not folder.is_dir() or any(folder.iterdir())):
        raise SystemExit(f"{folder} exists and is not an empty folder")
    marker = in_holder(handoff)
    if marker is None:
        shutil.copytree(handoff, folder, symlinks=True, dirs_exist_ok=True)
    elif _daytona().holder_gone(marker):
        raise SystemExit(f"the Daytona sandbox with the hand-off of stage {name} no longer exists")
    else:
        _daytona().download(marker, folder)
    return f"the hand-off of stage {name} is in {folder}"


def status(run_dir: Path) -> str:
    state_path = run_dir / "state.json"
    if not state_path.is_file():
        return f"{run_dir} holds no chain run"
    state = json.loads(state_path.read_text())
    lines = [f"chain {state.get('chain')}"]
    for name, value in state.get("stages", {}).items():
        graded = state.get("rewards", {}).get(name)
        lines.append(f"  stage {name}: {value}" + (f", {graded}" if graded is not None else ""))
    return "\n".join(lines)
