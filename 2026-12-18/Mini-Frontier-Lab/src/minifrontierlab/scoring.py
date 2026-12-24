# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# This source code is licensed under the MIT license found in the
# LICENSE file in the root directory of this source tree.

"""Score Harbor job folders: the share of tasks whose Frontier was reached, and the Frontier score.

Each task's research/bars.toml holds, per GPU type, the start score, the Frontier level (`frontier_level`: the
replayed result of the task's Frontier recipe) and its standard deviation (`sd`). The Frontier rate bar is the
level with one SD taken off: frontier_level - sd, or frontier_level + sd when lower is better. A trial reaches the
Frontier when it passes the grader's gates and conditions and its score is at or beyond that bar: the task's grader
holds the same number and then gives reward 1. The Frontier score is how far
a trial moved from the start score to that bar, between 0 and 1, and 0 for a trial that failed a gate.
"""

from __future__ import annotations

import json
import tomllib
from collections import defaultdict
from decimal import Decimal
from pathlib import Path

from minifrontierlab.catalog import catalog
from minifrontierlab.paths import TASKS


def add(a: float, b: float) -> float:
    """The sum of two numbers as they are written: 0.7149 and -0.011 give 0.7039, not 0.7039000000000001."""
    return float(Decimal(str(a)) + Decimal(str(b)))


def rate_bar(table: dict, direction: str) -> float:
    """The Frontier rate bar: the Frontier level minus one SD, plus one SD when lower is better."""
    sd = table.get("sd", 0.0)
    return add(table["frontier_level"], -sd if direction == "higher" else sd)


def at_or_beyond(score: float, bar: float, direction: str) -> bool:
    return score >= bar if direction == "higher" else score <= bar


def frontier_score(score: float, start: float, bar: float) -> float:
    """How far the score moved from the start state to the Frontier rate bar, in the better direction, in 0..1."""
    return max(0.0, min(1.0, (score - start) / (bar - start)))


def load_bars(task: str) -> dict | None:
    path = TASKS / task / "research" / "bars.toml"
    return tomllib.loads(path.read_text()) if path.is_file() else None


def _read_json(path: Path) -> dict:
    try:
        value = json.loads(path.read_text())
    except (OSError, ValueError):
        return {}
    return value if isinstance(value, dict) else {}


def _lookup(data: dict, dotted: str):
    for key in dotted.split("."):
        data = data.get(key) if isinstance(data, dict) else None
    return data


def trial_gpu(result: dict, bars: dict) -> str | None:
    """The machine type whose bars apply to a trial: the task's only one, else the one type its run asked for.

    For a delivery graded again (`mfl regrade`) that is the run it came from: the bars follow the agent's machine."""
    types = [name for name, table in bars.items() if isinstance(table, dict)]
    if len(types) == 1:
        return types[0]
    while source := _lookup(result, "config.source_trial.path"):
        result = _read_json(Path(source) / "result.json")
    task_path = Path(str(_lookup(result, "config.task.path") or ""))
    try:
        asked = tomllib.loads((task_path / "task.toml").read_text()).get("environment", {}).get("gpu_types") or []
    except (OSError, tomllib.TOMLDecodeError):
        asked = []
    asked = {name.rstrip("!") for name in asked}
    return asked.pop() if len(asked) == 1 else None


def read_trial(trial_dir: Path) -> dict | None:
    """One trial as a row: its task, its configuration, the grader's verdict and the Frontier score."""
    result = _read_json(trial_dir / "result.json")
    if "task_name" not in result:
        return None
    task = Path(str(_lookup(result, "config.task.path") or result["task_name"])).name
    agent = _lookup(result, "config.agent") or {}
    row = {
        "task": task,
        "trial": trial_dir.name,
        "agent": agent.get("name") or agent.get("import_path") or "unknown",
        "model": agent.get("model_name"),
        "effort": (agent.get("kwargs") or {}).get("reasoning_effort"),
        "error": _lookup(result, "exception_info.exception_type"),
        "reward": None,
        "reached": None,
        "score": None,
        "level": None,
        "sd": None,
        "rate_bar": None,
        "frontier_score": None,
        "gpu": None,
    }
    rewards = _lookup(result, "verifier_result.rewards")
    if not isinstance(rewards, dict) or "reward" not in rewards:
        return row
    row["reward"] = float(rewards["reward"])
    row["reached"] = row["reward"] >= 1.0
    bars = load_bars(task)
    if bars is None:
        return row
    metrics = _read_json(trial_dir / "verifier" / "metrics.json")
    key = bars.get("score_key", "score")
    score = _lookup(metrics, key)
    if score is None:
        score = rewards.get(key, rewards.get("score"))
    row["gpu"] = trial_gpu(result, bars)
    if row["gpu"] not in bars:
        return row
    table = bars[row["gpu"]]
    bar = rate_bar(table, bars["direction"])
    row.update(level=table["frontier_level"], sd=table.get("sd", 0.0), rate_bar=bar)
    if isinstance(score, int | float) and not isinstance(score, bool):
        score = add(score, bars.get("score_offset", 0.0))
        gates_passed = metrics.get("gates_passed", rewards.get("gates_passed", True))
        row["score"] = score
        beyond = at_or_beyond(score, bar, bars["direction"])
        row["reached"] = row["reward"] >= 1.0 and beyond  # a trial may have been graded with an older, lower bar
        row["frontier_score"] = frontier_score(score, table["start"], bar) if gates_passed else 0.0
        if beyond and gates_passed and not row["reached"]:
            row["note"] = "beyond the bar, but reward 0: a condition failed, or an older grader had a stricter bar"
    else:
        # graded without a score, as for a submission the grader did not admit: nothing reached
        row["reached"] = False
        row["frontier_score"] = 0.0
    return row


def read_jobs(roots: list[Path]) -> list[dict]:
    """Every trial under the given folders (a Harbor job folder, or a folder of them)."""
    rows = []
    for root in roots:
        for result in sorted(root.rglob("result.json")):
            if (result.parent / "config.json").is_file() and (result.parent.parent / "result.json").is_file():
                row = read_trial(result.parent)
                if row:
                    rows.append(row)
    return rows


def summarize(rows: list[dict], n_tasks: int | None = None) -> list[dict]:
    """One line per configuration (agent, model, effort).

    frontier_rate: the mean over the tasks of the share of graded trials that reached the Frontier; a task without a
    graded trial counts 0. frontier_score: the mean over the tasks with a scored trial of their mean Frontier score.
    The tasks are the ones the folders hold a trial of, or all the benchmark's with n_tasks.
    """
    by_config: dict[tuple, dict[str, list[dict]]] = defaultdict(lambda: defaultdict(list))
    for row in rows:
        by_config[(row["agent"], row["model"], row["effort"])][row["task"]].append(row)
    out = []
    for (agent, model, effort), tasks in by_config.items():
        rates, scores = [], []
        for trials in tasks.values():
            graded = [t for t in trials if t["reward"] is not None]
            rates.append(sum(bool(t["reached"]) for t in graded) / len(graded) if graded else 0.0)
            scored = [t["frontier_score"] for t in graded if t["frontier_score"] is not None]
            if scored:
                scores.append(sum(scored) / len(scored))
        out.append(
            {
                "agent": agent,
                "model": model,
                "effort": effort,
                "tasks": len(tasks),
                "trials": sum(len(t) for t in tasks.values()),
                "ungraded": sum(t["reward"] is None for trials in tasks.values() for t in trials),
                "frontier_rate": sum(rates) / (n_tasks or len(tasks)),
                "frontier_score": sum(scores) / len(scores) if scores else None,
            }
        )
    return sorted(out, key=lambda r: (-r["frontier_rate"], -(r["frontier_score"] or 0.0)))


def report(roots: list[Path], all_tasks: bool = False) -> str:
    rows = read_jobs(roots)
    if not rows:
        return "no trials found"
    lines = [
        f"{'task':44} {'trial':24} {'gpu':5} {'score':>12} {'Frontier level':>14} {'SD':>10} {'rate bar':>12} "
        f"{'reached':>7} {'frontier score':>14}"
    ]

    def cell(value: float | None) -> str:
        return "-" if value is None else f"{value:.6g}"

    for row in sorted(rows, key=lambda r: (r["task"], r["trial"])):
        reached = "-" if row["reached"] is None else ("yes" if row["reached"] else "no")
        fscore = "-" if row["frontier_score"] is None else f"{row['frontier_score']:.3f}"
        notes = [text for text in (row.get("note"), row["error"]) if text]
        lines.append(
            f"{row['task'][:44]:44} {row['trial'][:24]:24} {row['gpu'] or '-':5} {cell(row['score']):>12} "
            f"{cell(row['level']):>14} {cell(row['sd']):>10} {cell(row['rate_bar']):>12} {reached:>7} {fscore:>14}"
            + (f"  ({'; '.join(notes)})" if notes else "")
        )
    lines.append("")
    for line in summarize(rows, len(catalog()) if all_tasks else None):
        name = " ".join(str(part) for part in (line["agent"], line["model"], line["effort"]) if part)
        fscore = "-" if line["frontier_score"] is None else f"{line['frontier_score']:.3f}"
        lines.append(
            f"{name}: Frontier rate {100 * line['frontier_rate']:.1f}%, Frontier score {fscore} "
            f"({line['tasks']} tasks, {line['trials']} trials, {line['ungraded']} without a grade)"
        )
    return "\n".join(lines)
