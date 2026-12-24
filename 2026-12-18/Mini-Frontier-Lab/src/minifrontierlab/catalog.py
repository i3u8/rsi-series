# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# This source code is licensed under the MIT license found in the
# LICENSE file in the root directory of this source tree.

"""The benchmark's task list (tasks/catalog.toml) and the task folders in tasks/."""

from __future__ import annotations

import tomllib
from pathlib import Path

from minifrontierlab.paths import TASKS


def catalog() -> list[dict]:
    """The benchmark's tasks, in the order of tasks/catalog.toml."""
    return tomllib.loads((TASKS / "catalog.toml").read_text())["task"]


def find_task(ref: str) -> Path:
    """A task folder from its name, its number ("4" or "#4") or a path to a folder that holds a task.toml."""
    path = Path(ref).expanduser()
    if (path / "task.toml").is_file():
        return path.resolve()
    name = next((row["name"] for row in catalog() if str(row["number"]) == ref.removeprefix("#")), ref)
    if (TASKS / name / "task.toml").is_file():
        return TASKS / name
    raise SystemExit(f"no task folder for {ref!r}; `mfl tasks` lists the tasks")
