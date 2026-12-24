"""The field-study analysis tooling (src/pdrl_analysis): the pairs schema, the paired reading,
the accept rule with controls, the false-win simulator and the shipped synthetic example."""

from __future__ import annotations

import json

import pytest

from pdrl_analysis import __main__ as cli
from pdrl_analysis import accept, analyse, false_win_study, load_pairs, paired_reading, synthetic
from pdrl_loop import stats

HEAD = "experiment_id,case_id,case_role,rep,base_score,branch_score\n"


def _csv(tmp_path, body, head=HEAD):
    p = tmp_path / "pairs.csv"
    p.write_text(head + body)
    return p


# ---- the shipped example ---------------------------------------------------------------
def test_shipped_synthetic_example_regenerates():
    assert synthetic.check() == []


def test_synthetic_example_reads_as_documented():
    res = analyse(load_pairs(synthetic.PAIRS), n_boot=synthetic.N_BOOT)
    got = {e: (r["gain"]["reading"], r["accept"]) for e, r in res["experiments"].items()}
    assert got == {
        "syn-01-clear-gain": ("proven gain", True),
        "syn-02-no-change": ("not proven", False),
        "syn-03-gain-control-drops": ("proven gain", False),
        "syn-04-small-gain": ("not proven", False),
        "syn-05-loss": ("proven loss", False),
        "syn-06-judge-scores-no-roles": ("proven gain", True),
    }
    assert res["experiments"]["syn-03-gain-control-drops"]["controls"]["moved_down"] == ["c1"]
    assert res["experiments"]["syn-06-judge-scores-no-roles"]["gain_basis"].startswith("all non-control")
    assert res["accepted"] == ["syn-01-clear-gain", "syn-06-judge-scores-no-roles"]


def test_synthetic_example_is_small_and_made_up():
    rows = synthetic.PAIRS.read_text().splitlines()
    assert rows[0] + "\n" == HEAD and len(rows) < 200
    assert all(r.startswith("syn-") for r in rows[1:])


# ---- loader ----------------------------------------------------------------------------
def test_loader_pairs_by_rep_and_drops_incomplete_pairs(tmp_path):
    p = _csv(tmp_path, "e,c,finding,2,0,1\ne,c,finding,1,1,0.5\ne,c,finding,3,,1\ne,d,control,1,1,\n")
    data = load_pairs(p)
    assert data == {"e": {"c": {"role": "finding", "base": [1.0, 0.0], "branch": [0.5, 1.0]}}}


@pytest.mark.parametrize(
    "body, head, msg",
    [
        ("e,c,finding,1,0\n", "experiment_id,case_id,case_role,rep,base_score\n", "missing column"),
        ("e,c,gain,1,0,1\n", HEAD, "case_role"),
        ("e,c,finding,1,0,1.5\n", HEAD, "outside"),
        ("e,c,finding,1,nan,1\n", HEAD, "outside"),
        ("e,c,finding,1,0,1\ne,c,finding,1,1,1\n", HEAD, "twice"),
        ("e,c,finding,1,0,1\ne,c,control,2,1,1\n", HEAD, "two roles"),
        ("e,c,finding,x,0,1\n", HEAD, "invalid literal"),
        (",c,finding,1,0,1\n", HEAD, "empty"),
    ],
)
def test_loader_refuses_bad_rows(tmp_path, body, head, msg):
    with pytest.raises(ValueError, match=msg):
        load_pairs(_csv(tmp_path, body, head))


def test_extra_columns_are_ignored(tmp_path):
    p = _csv(tmp_path, "e,c,other,1,0,1,9.5\n", HEAD.strip() + ",base_cost_usd\n")
    assert load_pairs(p)["e"]["c"]["branch"] == [1.0]


# ---- statistics are the loop's ---------------------------------------------------------
def test_reading_is_the_loops_paired_final():
    pairs = {"a": ([0, 0, 1], [1, 1, 1]), "b": ([0, 1, 0], [1, 1, 0]), "c": ([0, 0, 0], [1, 0, 1])}
    r = paired_reading(pairs, n_boot=500, seed=3)
    f = stats.paired_final(pairs, n_boot=500, seed=3)
    assert (r["delta"], r["ci95"], r["p_gain"], r["reading"]) == (
        f["delta"], f["delta_ci"], f["permutation"]["p_gain"], f["reading"])  # fmt: skip
    assert r["delta"] == pytest.approx((2 / 3 + 1 / 3 + 2 / 3) / 3)
    assert paired_reading({}) is None


def test_sign_flip_on_scores_and_unchanged_on_pass_bits():
    # three pairs, each +0.5: only the all-plus sign vector reaches the observed mean
    p = stats.sign_flip_test({"c": ([0.25, 0.0, 0.5], [0.75, 0.5, 1.0])}, seed=1)
    assert p["n_differing"] == 3 and p["p_gain"] == 1 / 8 and p["p_loss"] == 1.0
    assert p["statistic"] == pytest.approx(0.5)
    bits = {"a": ([0, 1, 0, 0], [1, 1, 1, 0]), "b": ([1, 0], [0, 1])}
    as_float = {t: ([float(x) for x in a], [float(x) for x in b]) for t, (a, b) in bits.items()}
    as_bool = {t: ([bool(x) for x in a], [bool(x) for x in b]) for t, (a, b) in bits.items()}
    want = stats.sign_flip_test(bits, seed=5)
    assert stats.sign_flip_test(as_float, seed=5) == want
    assert stats.sign_flip_test(as_bool, seed=5) == want
    # a difference below float noise is no difference
    assert stats.sign_flip_test({"c": ([0.1 + 0.2], [0.3])}, seed=1)["n_differing"] == 0


def test_accept_rule_needs_gain_and_steady_controls():
    gain = {f"f{i}": ([0] * 5, [1] * 5) for i in range(4)}
    held = {"c": ([1, 1, 1, 1, 1], [1, 1, 1, 1, 0])}  # -0.2: on the margin, holds
    moved = {"c": ([1, 1, 1, 1, 1], [1, 1, 1, 0, 0])}  # -0.4: moved
    ok = accept(gain, held, n_boot=500)
    assert ok["accept"] and ok["ci_ok"] and ok["permutation_ok"] and ok["controls_ok"]
    no = accept(gain, moved, n_boot=500)
    assert not no["accept"] and no["ci_ok"] and no["controls_moved_down"] == ["c"]
    assert no["control_deltas"]["c"] == pytest.approx(-0.4)
    assert accept(gain, {}, n_boot=500)["accept"]  # no control: nothing to hold
    flat = {f"f{i}": ([0, 1, 0, 1], [1, 0, 1, 0]) for i in range(3)}
    assert not accept(flat, held, n_boot=500)["accept"]
    with pytest.raises(ValueError, match="both gain and control"):
        accept(gain, {"f0": ([1], [1])})


# ---- false-win simulator ---------------------------------------------------------------
def _null_data(n_exp=4):
    cases = {
        f"f{i}": {"role": "finding", "base": [0, 1, 0, 1, 1, 0], "branch": [1, 1, 1, 1, 1, 1]}
        for i in range(3)
    }
    cases["c"] = {"role": "control", "base": [1, 1, 1, 1, 0, 1], "branch": [1, 1, 1, 1, 1, 1]}
    return {f"e{j}": cases for j in range(n_exp)}


def test_false_win_naive_grows_with_k_and_propose_dispose_stays_low():
    kw = dict(n_sim=60, n_boot=200, ks=(1, 4, 8), seed=11)
    res = false_win_study(_null_data(), **kw)
    assert res == false_win_study(_null_data(), **kw)  # seeded
    b = res["best_of_k"]
    naive = [b[k]["naive_keep_best_false_win_rate"] for k in ("1", "4", "8")]
    pd = [b[k]["pd_false_win_rate"] for k in ("1", "4", "8")]
    assert naive[0] < naive[1] <= naive[2] and naive[2] > 0.8 and 0.2 < naive[0] < 0.6
    assert all(p <= n and p <= c for p, n, c in zip(
        pd, naive, [b[k]["ci_only_false_win_rate"] for k in ("1", "4", "8")]))  # fmt: skip
    assert pd[0] < 0.05 and pd[2] < 0.25
    sh = res["split_half"]
    assert sh["comparisons"] == 4 * 20 and sh["pd_accept_rate"] <= sh["ci_only_accept_rate"]
    assert sh["pd_accept_wilson95"][0] <= sh["pd_accept_rate"] <= sh["pd_accept_wilson95"][1]
    assert res["controls"]["control_case_comparisons"] == 4 and "power" not in res


def test_false_win_power_and_edges():
    res = false_win_study(_null_data(2), n_sim=20, n_boot=100, ks=(1,), power_on=["e0"])
    assert res["power"]["n_experiments"] == 1 and res["power"]["naive_accepts_real_data"] == 1
    one_rep = {"e": {"f": {"role": "finding", "base": [1], "branch": [0]}}}
    assert "note" in false_win_study(one_rep) and false_win_study(one_rep)["n_experiments"] == 0
    with pytest.raises(ValueError):
        false_win_study(_null_data(1), ks=())


def test_wilson_interval_brackets_the_rate():
    from pdrl_analysis.false_win import _wilson

    lo, hi = _wilson(3, 10)
    assert lo == pytest.approx(0.1078, abs=1e-3) and hi == pytest.approx(0.6032, abs=1e-3)
    assert _wilson(0, 0) == [None, None]


# ---- command line ----------------------------------------------------------------------
def test_cli(tmp_path, capsys):
    out = tmp_path / "a.json"
    assert cli.main(["analyse", "--pairs", str(synthetic.PAIRS), "--n-boot", "300", "--out", str(out)]) == 0
    assert json.loads(out.read_text())["n_experiments"] == 6
    capsys.readouterr()
    assert cli.main(["false-win", "--pairs", str(synthetic.PAIRS), "--n-sim", "5", "--n-boot", "100",
                     "--ks", "1,2", "--power-on", "syn-01-clear-gain"]) == 0  # fmt: skip
    fw = json.loads(capsys.readouterr().out)
    assert sorted(fw["best_of_k"]) == ["1", "2"] and fw["power"]["n_experiments"] == 1
    assert cli.main(["example", "--check"]) == 0
    assert cli.main(["analyse", "--pairs", str(tmp_path / "missing.csv")]) == 2


# ---- review fixes: reported simulation counts, --n-boot 0, --power-on bootstrap count ----------
def test_each_part_reports_the_counts_it_really_ran():
    res = false_win_study(_null_data(2), n_sim=40, n_boot=200, ks=(1,), power_on=["e0"], power_n_boot=300)
    assert res["n_sim_per_experiment"] == 40 and res["n_boot"] == 200  # best_of_k's own
    sh = res["split_half"]
    assert sh["n_sim_per_experiment"] == 20 and sh["comparisons"] == 2 * sh["n_sim_per_experiment"]
    assert sh["n_boot"] == 100
    pw = res["power"]
    assert (pw["n_sim_per_experiment"], pw["n_boot_replicates"], pw["n_boot_real_data"]) == (50, 100, 300)
    with pytest.raises(ValueError):
        false_win_study(_null_data(1), power_n_boot=0)


def test_analysis_readme_states_the_example_counts():
    text = " ".join((synthetic.HERE.parent / "README.md").read_text().split())
    fw = json.loads(synthetic.EXPECTED.read_text())["false_win"]
    assert f"{fw['n_sim_per_experiment']} simulations per experiment for best-of-k" in text
    assert f"{fw['split_half']['n_sim_per_experiment']} split-half draws per experiment" in text
    assert f"{fw['power']['n_sim_per_experiment']} replicates per experiment for power" in text


def test_cli_refuses_a_zero_count_instead_of_falling_back(capsys):
    for argv in (["analyse", "--n-boot", "0"], ["false-win", "--n-boot", "0"], ["false-win", "--n-sim", "0"]):
        assert cli.main([*argv, "--pairs", str(synthetic.PAIRS)]) == 2, argv
        assert "must be >= 1" in capsys.readouterr().err


def test_power_on_accepted_uses_one_bootstrap_count(monkeypatch, capsys):
    seen = {}
    real_analyse, real_study = cli.analyse, cli.false_win_study

    def spy_analyse(data, **kw):
        seen["select"] = kw["n_boot"]
        return real_analyse(data, **kw)

    def spy_study(data, **kw):
        seen["power"] = kw["power_n_boot"]
        return real_study(data, **kw)

    monkeypatch.setattr(cli, "analyse", spy_analyse)
    monkeypatch.setattr(cli, "false_win_study", spy_study)
    assert cli.main(["false-win", "--pairs", str(synthetic.PAIRS), "--n-sim", "5", "--n-boot", "150",
                     "--ks", "1", "--power-on", "accepted"]) == 0  # fmt: skip
    assert seen == {"select": 150, "power": 150}
    assert json.loads(capsys.readouterr().out)["power"]["n_boot_real_data"] == 150
