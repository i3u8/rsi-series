# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# This source code is licensed under the MIT license found in the
# LICENSE file in the root directory of this source tree.

"""Grade what finished trials delivered again: only the task's grader runs, each time on a fresh machine.

Harbor does the work. A job config with `source_jobs` makes a new job whose trials start from the files that the first
run collected and go straight to the grader; the first run's folders are only read. This module finds the trials and
the task folder that grades them, writes that config, and stops early when a large delivery is no longer there.
"""

from __future__ import annotations

import json
import tomllib
from pathlib import Path

from daytona import Daytona
from daytona.common.errors import DaytonaError, DaytonaNotFoundError
from harbor.trial.regrade import check_task_regradable

from minifrontierlab.catalog import find_task
from minifrontierlab.daytona_handoff import read_marker
from minifrontierlab.paths import TASKS


def trial_result(folder: Path) -> dict:
    """A trial's result.json; empty for any folder that is not a finished trial's, such as a job folder."""
    try:
        result = json.loads((folder / "result.json").read_text())
    except (OSError, ValueError):
        return {}
    return result if "task_name" in result else {}


def finished_trials(folder: Path) -> list[Path]:
    """The trial, if the folder is a trial's; else every finished trial of the job folder."""
    folder = folder.expanduser().resolve()
    candidates = [folder, *sorted(folder.iterdir())] if folder.is_dir() else []
    trials = [path for path in candidates if trial_result(path)]
    if not trials:
        raise SystemExit(f"{folder} is neither a finished trial's folder nor a job folder with a finished trial")
    return trials


def grading_task(trials: list[Path]) -> Path:
    """The task folder whose grader runs: this repository's task with the recorded folder's name, else that folder.

    The recorded folder is often a copy that `mfl run` made under its jobs folder and that may be gone."""
    results = [trial_result(trial) for trial in trials]
    recorded = [Path(result["config"]["task"].get("path") or result["task_name"]) for result in results]
    names = sorted({path.name for path in recorded})
    if len(names) > 1:
        raise SystemExit(f"these trials are of several tasks ({', '.join(names)}): name one trial's folder")
    task = TASKS / names[0]
    if not (task / "task.toml").is_file():
        task = find_task(str(recorded[0]))
    reason = check_task_regradable(task)
    if reason:
        raise SystemExit(
            f"{task.name} cannot be graded again: its grader runs in the agent's own sandbox, which no longer exists. "
            f"Harbor's words: {reason}"
        )
    return task


def not_delivered(trials: list[Path], task: Path) -> list[str]:
    """The artifacts that the task declares without requiring them, and that no trial delivered.

    The first grading goes on without such a file, but Harbor grades no trial again that lacks a declared one."""
    failed, collected = set(), set()
    for trial in trials:
        manifest = trial / "artifacts" / "manifest.json"
        for entry in json.loads(manifest.read_text()) if manifest.is_file() else []:
            (failed if entry["status"] == "failed" else collected).add(entry["source"])
    declared = tomllib.loads((task / "task.toml").read_text()).get("artifacts", [])
    entries = [{"source": entry} if isinstance(entry, str) else entry for entry in declared]
    optional = [entry["source"] for entry in entries if not entry.get("required")]
    return [path for path in optional if path in failed - collected]


def check_large_deliveries(trials: list[Path], env: str, ask: bool = True) -> None:
    """Stop if a delivery that waits in a holder sandbox (daytona_handoff.py) cannot reach the grader.

    With `ask`, Daytona is asked whether each holder still runs: that takes a second, and the grader's machine may
    take an hour to get."""
    files = [path for trial in trials for path in (trial / "artifacts").rglob("*")]
    waiting = {marker["holder"]: marker["path"] for path in files if (marker := read_marker(path))}
    if waiting and env != "daytona":
        raise SystemExit(f"{', '.join(waiting.values())} waits in a sandbox on Daytona: use --env daytona")
    for holder, path in waiting.items() if ask else ():
        try:
            state = Daytona().get(holder, request_timeout=60).state.value
        except DaytonaNotFoundError:
            state = "gone"
        except DaytonaError as error:
            print(f"note: Daytona did not say whether the holder sandbox {holder} still runs ({error}); going on")
            continue
        if state != "started":
            raise SystemExit(
                f"{path} cannot be graded again, because the holder sandbox that kept it ({holder}) is {state}: run "
                "the task again with `-- --ek keep_holder=true`, and grade again within 24 hours after its agent ended"
            )


def write_config(trials: list[Path], folder: Path) -> Path:
    """Write Harbor's job config for grading these trials again, and return its path.

    Harbor takes a whole job folder as the source, so it gets a folder with links to just these trials."""
    source = folder.resolve() / "source"
    source.mkdir(parents=True)
    for trial in trials:
        (source / trial.name).symlink_to(trial)
    config = folder / "regrade.json"
    source_job = {"action": "regrade", "type": "local", "path": str(source)}
    config.write_text(json.dumps({"source_jobs": [source_job]}, indent=1) + "\n")
    return config


def ungraded(job: Path) -> list[str]:
    """Why trials of the new job have no grade, in Harbor's words; the score table names only the kind of error."""
    results = [trial_result(path) for path in sorted(job.glob("*"))]
    errors = [result.get("exception_info") for result in results if not result.get("verifier_result")]
    return [error["exception_message"] for error in errors if error]
