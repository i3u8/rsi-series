"""AnalogCoder metrics under the names upstream reports them (README "Rubric").

Upstream (AnalogCoder, AAAI 2025, arXiv 2405.14918, Section 4 "Metrics"; the
leaderboard in the repo README at the pin) reports three numbers per model:

* **Pass@1** and **Pass@5**: the unbiased estimator ``1 - C(n-c, k) / C(n, k)``
  per task, with ``n`` trials (15 for GPT-4/4o/fine-tuned GPT-3.5, 30 for the
  others) and ``c`` successful trials, at temperature 0.5, top_p 1.0. "Avg." is
  the mean over all 24 tasks, reported as a percentage.
* **#Solved**: the count of tasks with at least one successful trial out of n.
  The leaderboard ranks by #Solved, then Avg. Pass@1.

One upstream *trial* is one ``work()`` call: up to ``--num_of_retry``
generations (default 3, so up to two retries; capped at 2 under ``--skill``),
with the grader's error text fed back between generations. A trial succeeds if
ANY of its generations passes every check. Upstream ships no pass@k script; the
estimator is the paper's formula.

This module is stdlib-only: the adapter imports it in the backend env, and the
readout can run it on a run JSON (``python -m pdrl_bench.analogcoder.upstream_metrics
RUN.json``).
"""
from __future__ import annotations

import argparse
import json
import sys
from math import comb
from pathlib import Path

#: Tasks in upstream's average (problem_set.tsv). Leaderboard "Avg." divides by this.
UPSTREAM_N_TASKS = 24
#: Upstream generations per trial: gpt_run.py:25 default, gpt_run.py:65-66 skill cap.
GENERATIONS_PER_TRIAL = 3
GENERATIONS_PER_TRIAL_SKILL = 2
#: Tasks whose gold upstream cannot grade (README oracle): never scored.
UNSCOREABLE = ("p23", "p24")

#: Our grader stage -> the error class upstream logs and feeds back
#: (gpt_run.py ~1149-1190: "empty code error", "simulation error", ...).
_STAGE_TO_UPSTREAM = {
    "no_code": "empty code error",
    "empty_code": "empty code error",
    "check_netlist": "mosfet connection error",
    "check_function": "function error",
    # Upstream has no handler for these: its run raises, so the trial never succeeds.
    "netlist": "upstream crash (netlist dump)",
    "check_netlist_crash": "upstream crash (check_netlist)",
    "timeout": "harness timeout (900 s)",
}

#: How one of OUR attempts relates to an upstream trial, by execution mode.
TRIAL_PROTOCOL = {
    False: ("single_submission_no_execution",
            "pass@1 (n=1): one final, unsimulated submission graded once; no upstream "
            "checker feedback and no self-simulation. Closest upstream setting is the "
            "'w/o flow' ablation (first generation only), not the AnalogCoder rows."),
    True: ("agent_self_iteration_no_checker_feedback",
           "pass@1 (n=1): one agentic trial; the agent may simulate and revise its own "
           "design any number of times within one turn, but never sees upstream's "
           "checker or check_netlist messages; the final artifact is graded once. "
           "Not like-for-like with upstream's trial (<=3 generations, <=2 in skill "
           "mode, each followed by upstream checker feedback)."),
    None: ("unrecorded",
           "pass@1 (n=1); the run JSON does not record whether Bash execution was "
           "allowed, so the trial protocol label is unknown."),
}


def pass_at_k(n: int, c: int, k: int) -> float | None:
    """Unbiased pass@k (paper Section 4). ``None`` when ``n < k`` (not estimable)."""
    if n < k or n <= 0:
        return None
    if n - c < k:
        return 1.0
    return 1.0 - comb(n - c, k) / comb(n, k)


def upstream_error_class(stage: str | None, passed: bool, detail: dict | None = None) -> str | None:
    """The upstream-named outcome of one graded attempt (``None`` for a grader infra error)."""
    if passed:
        return "success"
    if stage == "grader_error" or stage is None:
        return None
    if stage == "simulation":
        d = detail or {}
        return "simulation error" if d.get("simulation_error") else "execution error"
    return _STAGE_TO_UPSTREAM.get(stage, stage)


def attempt_metrics(*, passed: bool, stage: str | None, detail: dict | None,
                    skill: bool, weak_upstream_check: bool) -> dict:
    """Per-attempt block stored at ``grade_detail.upstream_metrics``.

    One of our attempts is one trial (n=1), so its pass@1 is c/n = 0 or 1 and
    pass@5 is not estimable. Aggregate across reps/tasks with :func:`summarize`.
    """
    c = 1 if passed else 0
    return {
        "metric_source": "AnalogCoder (arXiv 2405.14918 Sec. 4; repo README leaderboard)",
        "success": bool(passed),
        "upstream_error_class": upstream_error_class(stage, passed, detail),
        "n_trials": 1,
        "c_success": c,
        "pass_at_1": pass_at_k(1, c, 1),
        "pass_at_5": None,
        "solved": bool(passed),
        "upstream_generations_per_trial": GENERATIONS_PER_TRIAL_SKILL if skill else GENERATIONS_PER_TRIAL,
        "our_generations_graded": 1,
        "upstream_checker_feedback": False,
        "dc_sweep_error": (detail or {}).get("dc_sweep_error"),
        "weak_upstream_check": bool(weak_upstream_check),
    }


def _execution_flag(attempts: list[dict]) -> bool | None:
    vals = {a.get("extra", {}).get("bash_execution_allowed") for a in attempts}
    if vals == {True}:
        return True
    if vals == {False}:
        return False
    return None


def _invalid(a: dict) -> bool:
    ex = a.get("extra", {}) or {}
    audit = ex.get("audit") if isinstance(ex.get("audit"), dict) else {}
    return bool(ex.get("invalid") or audit.get("invalid"))


def summarize(payload: dict, *, execution: bool | None = None) -> dict:
    """Upstream-named aggregates for a run JSON (paid or regraded).

    Uses the latest scored attempt per (task, rep), exactly as the runner does
    (``ExtRunner.summarize``): attempts with a grader/driver infra ``error`` are
    skipped and counted. An audit-INVALID latest attempt stays in the denominator
    and counts as an unsuccessful trial (ext-bench rule: "Invalid tasks keep their
    cost, count as NOT passed"); it is never dropped, so it can neither shrink the
    denominator nor let an earlier attempt's pass stand. ``execution`` overrides
    the execution mode when the run JSON predates the ``bash_execution_allowed``
    field (v1 AnalogCoder ran read-only).
    """
    latest: dict[tuple[str, int], dict] = {}
    n_infra = 0
    for a in payload.get("attempts", []):
        if a.get("error") is not None:
            n_infra += 1
            continue
        latest[(a["task_ref"], int(a.get("extra", {}).get("rep", 0)))] = a
    per_task: dict[str, dict] = {}
    invalid_refs: list[str] = []
    for (ref, _rep), a in sorted(latest.items()):
        t = per_task.setdefault(ref, {"n": 0, "c": 0})
        t["n"] += 1
        if _invalid(a):
            invalid_refs.append(ref)
            continue  # a trial, but never a success
        t["c"] += 1 if a.get("passed") else 0
    scored = {r: t for r, t in per_task.items() if r not in UNSCOREABLE}
    for t in per_task.values():
        t["pass_at_1"] = pass_at_k(t["n"], t["c"], 1)
        t["pass_at_5"] = pass_at_k(t["n"], t["c"], 5)
        t["solved"] = t["c"] >= 1
    p1 = [t["pass_at_1"] for t in scored.values()]
    p5 = [t["pass_at_5"] for t in scored.values()]
    exe = execution if execution is not None else _execution_flag(list(latest.values()))
    label, desc = TRIAL_PROTOCOL[exe]
    return {
        "benchmark": "analogcoder",
        "metric_source": "AnalogCoder (arXiv 2405.14918 Sec. 4; repo README leaderboard)",
        "avg_pass_at_1_pct": round(100.0 * sum(p1) / len(p1), 1) if p1 else None,
        "avg_pass_at_5_pct": (round(100.0 * sum(p5) / len(p5), 1)
                              if p5 and all(v is not None for v in p5) else None),
        "n_solved": sum(1 for t in scored.values() if t["solved"]),
        "n_tasks_scored": len(scored),
        "upstream_n_tasks": UPSTREAM_N_TASKS,
        "trials_per_task": sorted({t["n"] for t in scored.values()}),
        "upstream_trials_per_task": "15 (GPT-4/4o, fine-tuned GPT-3.5) or 30 (others)",
        "trial_protocol": label,
        "trial_protocol_description": desc,
        "comparability": ("slice average over n_tasks_scored tasks, not upstream's 24; "
                          "#Solved counts slice tasks only; one trial per task, so Avg. Pass@5 "
                          "is not estimable and #Solved equals the pass count"),
        "excluded": {"grader_infra_error": n_infra,
                     "unscoreable_upstream": sorted(set(per_task) & set(UNSCOREABLE))},
        "audit_invalid_counted_as_fail": sorted(r for r in invalid_refs if r not in UNSCOREABLE),
        "per_task": per_task,
    }


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("run_json")
    p.add_argument("--execution", choices=("enabled", "read-only"), default=None,
                   help="override when the run JSON does not record bash_execution_allowed")
    a = p.parse_args(argv)
    payload = json.loads(Path(a.run_json).read_text())
    exe = None if a.execution is None else a.execution == "enabled"
    sys.stdout.write(json.dumps(summarize(payload, execution=exe), indent=2) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
