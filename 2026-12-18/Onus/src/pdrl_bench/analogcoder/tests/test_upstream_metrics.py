"""AnalogCoder upstream-named metrics ($0, stdlib only, no clone needed).

Discriminating checks: the pass@k estimator matches the paper's formula on
hand-computed values (breaks if it degrades to c/n for k>1 or ignores n<k),
the stage -> upstream error-class mapping, and the run-level summary (Avg.
Pass@1 over scored tasks, #Solved, exclusions, protocol label by execution mode).
"""
from __future__ import annotations

from math import comb

import pytest

from pdrl_bench.analogcoder.upstream_metrics import (
    attempt_metrics,
    pass_at_k,
    summarize,
    upstream_error_class,
)


def test_pass_at_k_matches_paper_estimator():
    assert pass_at_k(1, 1, 1) == 1.0 and pass_at_k(1, 0, 1) == 0.0
    assert pass_at_k(15, 3, 1) == pytest.approx(3 / 15)
    assert pass_at_k(15, 3, 5) == pytest.approx(1 - comb(12, 5) / comb(15, 5))
    assert pass_at_k(15, 11, 5) == 1.0          # fewer than k failures
    assert pass_at_k(1, 1, 5) is None           # n < k: not estimable
    assert pass_at_k(0, 0, 1) is None


@pytest.mark.parametrize("stage,passed,detail,want", [
    ("check_function", True, {}, "success"),
    ("complex_checker", True, {}, "success"),
    ("check_function", False, {}, "function error"),
    ("check_netlist", False, {}, "mosfet connection error"),
    ("simulation", False, {"simulation_error": 1}, "simulation error"),
    ("simulation", False, {"execution_error": 1, "simulation_error": 0}, "execution error"),
    ("no_code", False, {}, "empty code error"),
    ("empty_code", False, {}, "empty code error"),
    ("check_netlist_crash", False, {}, "upstream crash (check_netlist)"),
    ("grader_error", False, {}, None),
])
def test_upstream_error_class(stage, passed, detail, want):
    assert upstream_error_class(stage, passed, detail) == want


def test_attempt_metrics_is_one_trial():
    m = attempt_metrics(passed=True, stage="complex_checker", detail={}, skill=True,
                        weak_upstream_check=False)
    assert m["n_trials"] == 1 and m["pass_at_1"] == 1.0 and m["pass_at_5"] is None
    assert m["upstream_generations_per_trial"] == 2 and m["upstream_checker_feedback"] is False
    m = attempt_metrics(passed=False, stage="check_netlist", detail={}, skill=False,
                        weak_upstream_check=False)
    assert m["upstream_generations_per_trial"] == 3 and m["solved"] is False


def _att(ref, passed, rep=0, error=None, **extra):
    return {"task_ref": ref, "passed": passed, "error": error, "extra": {"rep": rep, **extra}}


def test_summarize_avg_pass_at_1_and_solved():
    payload = {"attempts": [
        _att("p1", True), _att("p5", False), _att("p9", True, rep=0), _att("p9", False, rep=1),
        _att("p12", False, error="grader: boom"),            # infra error: excluded
        _att("p15", True, invalid=True),                      # audit INVALID: a failed trial
        _att("p23", True),                                    # upstream-unscoreable
    ]}
    s = summarize(payload)
    assert s["n_tasks_scored"] == 4                           # p1, p5, p9, p15
    assert s["avg_pass_at_1_pct"] == pytest.approx(round(100 * (1 + 0 + 0.5 + 0) / 4, 1))
    assert s["n_solved"] == 2                                 # p1, p9 (one of two reps)
    assert s["avg_pass_at_5_pct"] is None
    assert s["excluded"] == {"grader_infra_error": 1, "unscoreable_upstream": ["p23"]}
    assert s["audit_invalid_counted_as_fail"] == ["p15"]
    assert s["trial_protocol"] == "unrecorded"


def test_summarize_latest_attempt_per_rep_wins_and_protocol_label():
    payload = {"attempts": [_att("p1", False, bash_execution_allowed=True),
                            _att("p1", True, bash_execution_allowed=True)]}
    s = summarize(payload)
    assert s["per_task"]["p1"] == {"n": 1, "c": 1, "pass_at_1": 1.0, "pass_at_5": None,
                                   "solved": True}
    assert s["trial_protocol"] == "agent_self_iteration_no_checker_feedback"
    assert summarize(payload, execution=False)["trial_protocol"] == "single_submission_no_execution"


def test_invalid_latest_attempt_overrides_earlier_pass():
    # A pass followed by an audit-INVALID re-attempt of the same (task, rep) must not stand.
    payload = {"attempts": [_att("p1", True), _att("p1", False, invalid=True)]}
    s = summarize(payload)
    assert s["per_task"]["p1"]["c"] == 0 and s["per_task"]["p1"]["n"] == 1
    assert s["avg_pass_at_1_pct"] == 0.0 and s["n_solved"] == 0


def test_audit_invalid_nested_flag_counts_as_fail_and_stays_in_denominator():
    payload = {"attempts": [_att("p1", True), _att("p5", True, audit={"invalid": True})]}
    s = summarize(payload)
    assert s["n_tasks_scored"] == 2
    assert s["avg_pass_at_1_pct"] == 50.0 and s["n_solved"] == 1
    assert s["audit_invalid_counted_as_fail"] == ["p5"]
