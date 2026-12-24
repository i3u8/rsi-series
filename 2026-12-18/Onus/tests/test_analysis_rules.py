"""Every acceptance rule the paper's Table XIV reports (naive, CI only, CI + controls, adapted
RRSI, propose / dispose) and the change-level suite reading, on small hand-checkable data."""

from __future__ import annotations

import json

import pytest

from pdrl_analysis import __main__ as cli
from pdrl_analysis import false_win_study, rrsi_accept, rrsi_delta, suite_cluster_reading
from pdrl_analysis.suites import sign_flip_over_changes

RULES = ("naive", "ci_only", "ci_controls", "rrsi", "pd")


def _power(data, exp="e", **kw):
    kw = {"n_sim": 20, "n_boot": 200, "ks": (1,), "power_n_boot": 2000, **kw}
    return false_win_study(data, power_on=[exp], **kw)["power"]


# ---- adapted RRSI noise tolerance ------------------------------------------------------
def test_rrsi_tolerance_by_hand():
    # base reps all equal: every half-split differs by 0, so the tolerance is 0
    assert rrsi_delta({"f": ([0, 0, 0, 0], [1, 1, 1, 1])}, seed=1) == 0.0
    # one case with base reps [0, 1]: each split is +1 or -1, the 1st percentile is -1
    assert rrsi_delta({"f": ([0, 1], [1, 1])}, seed=1) == 1.0
    # accept is strict: a gain equal to the tolerance is not accepted
    assert rrsi_accept({"f": ([0, 0], [1, 1])}, 0.5) and not rrsi_accept({"f": ([0, 1], [1, 1])}, 0.5)
    assert not rrsi_accept({"f": ([0, 0], [1, 1])}, 1.0)


# ---- power: every rule on real data ----------------------------------------------------
def test_controls_veto_ci_controls_and_pd_but_not_ci_only_or_rrsi():
    clear = {f"f{i}": {"role": "finding", "base": [0] * 5, "branch": [1] * 5} for i in range(4)}
    data = {"e": {**clear, "c": {"role": "control", "base": [1] * 5, "branch": [0] * 5}}}
    pw = _power(data)
    got = {r: pw[f"{r}_accepts_real_data"] for r in RULES}
    assert got == {"naive": 1, "ci_only": 1, "ci_controls": 0, "rrsi": 1, "pd": 0}
    # the same gain with a steady control: every rule accepts
    data["e"]["c"] = {"role": "control", "base": [1] * 5, "branch": [1] * 5}
    pw = _power(data)
    assert all(pw[f"{r}_accepts_real_data"] == 1 for r in RULES)
    for r in ("ci_only", "ci_controls", "rrsi"):
        lo, hi = pw[f"{r}_wilson95"]
        assert lo <= 1.0 <= hi and 0.0 <= pw[f"replicate_{r}_accept_rate_mean"] <= 1.0


def test_rrsi_accepts_where_the_interval_does_not():
    # one gain case, base never passes (tolerance 0), branch passes 1 rep of 4: gain 0.25 > 0,
    # but a bootstrap of [1, 0, 0, 0] is all zeros with probability (3/4)^4, so the 2.5th
    # percentile is 0 and the interval does not clear 0
    data = {"e": {"f": {"role": "finding", "base": [0, 0, 0, 0], "branch": [1, 0, 0, 0]}}}
    res = false_win_study(data, n_sim=20, n_boot=200, ks=(1,), power_on=["e"], power_n_boot=2000)
    assert res["rrsi"]["noise_tolerance_by_experiment"] == {"e": 0.0}
    pw = res["power"]
    assert pw["rrsi_accepts_real_data"] == 1 and pw["naive_accepts_real_data"] == 1
    assert pw["ci_only_accepts_real_data"] == 0 and pw["ci_controls_accepts_real_data"] == 0
    assert pw["pd_accepts_real_data"] == 0


def test_rule_nesting_on_nulls_and_honest_column_labels():
    cases = {
        f"f{i}": {"role": "finding", "base": [0, 1, 0, 1, 1, 0], "branch": [1] * 6} for i in range(3)
    }
    cases["c"] = {"role": "control", "base": [1, 1, 1, 1, 0, 1], "branch": [1] * 6}
    res = false_win_study({f"e{j}": cases for j in range(3)}, n_sim=40, n_boot=200, ks=(1, 4), seed=3)
    for b in res["best_of_k"].values():
        # pd <= ci_controls <= ci_only <= naive, and RRSI never exceeds naive
        assert b["pd_false_win_rate"] <= b["ci_controls_false_win_rate"] <= b["ci_only_false_win_rate"]
        assert b["ci_only_false_win_rate"] <= b["naive_keep_best_false_win_rate"]
        assert b["rrsi_false_win_rate"] <= b["naive_keep_best_false_win_rate"]
    assert "controls ignored" in res["best_of_k_columns"]["ci_only"]
    sh = res["split_half"]
    assert "no controls" in sh["columns"]["pd"] and 0.0 <= sh["rrsi_accept_rate"] <= 1.0
    assert res["rrsi"]["n_null_splits"] == 2000 and res["rrsi"]["percentile"] == 0.01


# ---- change-level suite reading --------------------------------------------------------
def test_sign_flip_p_floor_is_one_over_two_to_the_n():
    import random

    for n in (1, 3, 5, 6):
        r = sign_flip_over_changes([1.0] * n, rng=random.Random(0))
        assert r["method"] == "exact" and r["p_gain"] == r["p_floor"] == 1 / 2**n
    # a zero-mean suite: half of the flips (and ties) reach the observed mean
    assert sign_flip_over_changes([1.0, -1.0], rng=random.Random(0))["p_gain"] == 0.75


def test_suite_reading_by_hand_and_the_floor_blocks_small_suites():
    recs = [{"suite": "five", "change_id": f"c{i}", "gain": 0.3} for i in range(5)]
    recs += [{"suite": "six", "change_id": f"c{i}", "gain": 0.3} for i in range(6)]
    out = suite_cluster_reading(recs, n_boot=500)
    five, six = out["five"], out["six"]
    assert five["mean_gain"] == pytest.approx(0.3) and five["ci95_over_changes"] == pytest.approx([0.3, 0.3])
    assert five["p_gain"] == 1 / 32 and not five["holds"] and not five["can_reach_alpha"]
    assert six["p_gain"] == 1 / 64 and six["holds"] and six["can_reach_alpha"]


def test_suite_reading_counts_each_change_once():
    recs = [
        {"suite": "s", "change_id": "a", "gain": -1.0},  # round 1 of change a
        {"suite": "s", "change_id": "a", "gain": 3.0},  # round 2 (last) of change a
        {"suite": "s", "change_id": "b", "gain": 1.0},
        {"suite": "s", "change_id": "x", "gain": None},  # no gain case: skipped
    ]
    last = suite_cluster_reading(recs, n_boot=200)["s"]
    assert (last["n_changes"], last["n_experiments"], last["mean_gain"]) == (2, 3, 2.0)
    assert last["experiments_per_change"] == 1.5 and last["p_gain"] == 0.25
    mean = suite_cluster_reading(recs, n_boot=200, per_change="mean")["s"]
    assert mean["mean_gain"] == 1.0
    assert suite_cluster_reading(recs, n_boot=200) == suite_cluster_reading(recs, n_boot=200)  # seeded
    with pytest.raises(ValueError):
        suite_cluster_reading(recs, per_change="first")
    with pytest.raises(ValueError):
        suite_cluster_reading([{"suite": "s", "gain": 1.0}])


def test_suite_reading_monte_carlo_keeps_a_floor():
    recs = [{"suite": "s", "change_id": f"c{i}", "gain": 1.0} for i in range(20)]
    r = suite_cluster_reading(recs, n_boot=100, exact_max=16, n_perm=500)["s"]
    assert r["perm_method"] == "monte_carlo" and r["p_gain"] == pytest.approx(1 / 501)
    assert r["p_gain"] >= r["p_floor"]


def test_suites_cli(tmp_path, capsys):
    p = tmp_path / "gains.csv"
    p.write_text("suite,experiment_id,change_id,gain\ns,e1,a,0.5\ns,e2,b,0.25\ns,e3,c,\n")
    assert cli.main(["suites", "--gains", str(p), "--n-boot", "200"]) == 0
    r = json.loads(capsys.readouterr().out)["s"]
    assert r["n_changes"] == 2 and r["p_gain"] == 0.25 and r["mean_gain"] == 0.375
    p.write_text("suite,change_id,gain\ns,a,oops\n")
    assert cli.main(["suites", "--gains", str(p)]) == 2
