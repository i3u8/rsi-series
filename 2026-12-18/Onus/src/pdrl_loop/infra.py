"""Infra failures are not task failures.

A run whose outcome says nothing about the harness (the grader crashed, the driver left no
workspace copy, the CLI or the cage failed before any model call, or the runner itself marked
the record ``infra_error: true``) is an INFRA ERROR. The loop retries such a run up to
``infra_retries`` times (default :data:`INFRA_RETRIES`), each retry a fresh run under the cost
guard. A slot whose last attempt is still an infra error is EXCLUDED from every paired
comparison: the whole pair (task, rep) is dropped from BOTH arms, counted and listed
(``n_excluded_infra`` / ``excluded_infra`` in ab_report.json and the results).

Model-side failures stay failures: a timeout or a budget ceiling hit after model calls, and a
wrong answer (``passed=False`` with no grader error), are what the harness is judged on.
``Grade.error`` is, by the ext-bench contract (benchmarks/ext_common/adapter.py), a grader
INFRASTRUCTURE failure only; a task the model got wrong has ``error=None``.
"""

from __future__ import annotations

INFRA_RETRIES = 2
NO_WORKSPACE = "no workspace copy"


def infra_reason(rec: dict) -> str | None:
    """Why ``rec`` is an infra error, or None when its pass/fail is the harness's own."""
    if rec.get("infra_error") is True:
        return str(rec.get("infra_reason") or "infra_error flag set by the runner")
    ge = rec.get("grade_error")
    if ge:
        return (
            "no_workspace_copy" if ge == NO_WORKSPACE else f"grader_error: {ge}"[:300]
        )
    if rec.get("no_model_call") and (rec.get("error") or rec.get("timed_out")):
        return f"no_model_call: {rec.get('error') or 'timed out before start'}"[:300]
    return None


def slot_key(rec: dict) -> tuple:
    return (rec.get("stage"), rec.get("arm"), rec.get("task"), int(rec.get("rep") or 0))


def effective(runs: list[dict]) -> list[dict]:
    """One record per (stage, arm, task, rep): the last infra retry attempt (records written
    before retries existed have attempt 0). Order of first appearance is kept."""
    best: dict[tuple, dict] = {}
    for r in runs:
        k = slot_key(r)
        if k not in best or int(r.get("attempt") or 0) >= int(
            best[k].get("attempt") or 0
        ):
            best[k] = r
    return list(best.values())


def is_infra(rec: dict) -> bool:
    return infra_reason(rec) is not None


def pair_runs(
    recs: list[dict], arm_a: str, arm_b: str
) -> tuple[dict[str, tuple[list[int], list[int]]], list[dict]]:
    """Paired pass lists per task, aligned by rep: index i of A and of B is the same rep.

    A (task, rep) whose A or B run is an infra error (after retries) or missing is dropped from
    BOTH arms and listed in the second return value."""
    by: dict[tuple, dict] = {}
    for r in effective(recs):
        if r.get("arm") in (arm_a, arm_b):
            by.setdefault((r["task"], int(r.get("rep") or 0)), {})[r["arm"]] = r
    pairs: dict[str, tuple[list[int], list[int]]] = {}
    excluded: list[dict] = []
    for task, rep in sorted(by, key=lambda k: (str(k[0]), k[1])):
        slot = by[(task, rep)]
        a, b = slot.get(arm_a), slot.get(arm_b)
        why = {
            arm: infra_reason(r)
            for arm, r in ((arm_a, a), (arm_b, b))
            if r is not None and infra_reason(r)
        }
        if why or a is None or b is None:
            # a pair missing one arm (a run not made yet) is not an infra exclusion
            if why:
                excluded.append(
                    {
                        "task": task,
                        "rep": rep,
                        "reasons": why,
                        "run_ids": [x.get("run_id") for x in (a, b) if x is not None],
                    }
                )
            continue
        pa, pb = pairs.setdefault(task, ([], []))
        pa.append(int(bool(a["passed"])))
        pb.append(int(bool(b["passed"])))
    return pairs, excluded
