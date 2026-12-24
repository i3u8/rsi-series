"""$0 checks of the fail-first case synthesis of the full method (``full_method.fail_first``).

In sganalog-16-cf0103e every A/B check set was 4 variants of the finding that H0 passed 3/3
each, so the gain was 0 by construction, and the real failing task was never A/B'd. These
tests pin: only variants the incumbent SOMETIMES fails are kept; under min_keep survivors the
finding is the recorded outcome "no harness-fixable failure found" (no fixer, no A/B); the
searched task the incumbent failed joins the A/B check set (in-sample, flagged); the screen
is counted in the dry run's plan. No dataset, no model, no network."""

from __future__ import annotations

import json
import re

import pytest
from test_full_method import BY_TASK, FM, MARK, _FullStub

from pdrl_loop.full_loop import fail_first_cfg, functional_counts, screen_keep
from pdrl_loop.loop import Loop
from pdrl_loop.tests.selftest_v2 import _cfg

FF_FM = {**json.loads(json.dumps(FM)), "fail_first": {"n_variants": 12, "k_screen": 3, "min_keep": 2}}


class _FFStub(_FullStub):
    """Incumbent (no fixer mark) on variant vN: v1, v2 pass on odd reps only (sometimes fail);
    ``ceiling`` variants always pass; the rest always fail. With the mark every variant passes."""

    def __init__(self, sometimes=(1, 2), ceiling=(5, 6), all_ceiling=False):
        super().__init__()
        self.sometimes, self.ceiling, self.all_ceiling = set(sometimes), set(ceiling), all_ceiling

    def runner(self, *, fake, out, guard, cfg):
        base = super().runner(fake=fake, out=out, guard=guard, cfg=cfg)
        stub = self

        class R:
            parallel_safe = True

            def run(self, ref, harness, *, stage, arm, rep):
                rec = base.run(ref, harness, stage=stage, arm=arm, rep=rep)
                if ref.startswith("syn_") and MARK not in harness.render():
                    n = int(re.search(r"v(\d+)$", ref).group(1))
                    ok = (stub.all_ceiling or n in stub.ceiling
                          or (n in stub.sometimes and rep % 2 == 1))
                    rec["passed"], rec["score"] = ok, 1.0 if ok else 0.4
                return rec

        return R()


def _run(tmp_path, ds, fm=None, rounds=1):
    out = tmp_path / "run"
    cfg = _cfg(out, split_mode="functional", search_from_h0_fails=False, k_search=2, k_ab=3, k_final=2,
               rounds=rounds, max_candidates=1, fixer_attempts=3, n_boot=200,
               prior_h0={"by_task": BY_TASK}, full_method=fm or json.loads(json.dumps(FF_FM)),
               profile="functional-v1")
    lp = Loop(ds, cfg)
    return lp, lp.run(), out


def test_screen_keeps_only_variants_the_incumbent_sometimes_fails_and_ab_adds_the_failed_task(tmp_path):
    ds = _FFStub()
    lp, res, out = _run(tmp_path, ds)
    assert res["status"] == "complete", res.get("halted")
    rec = next(r for r in lp.state["staged"].values() if r["variants"])
    kept = sorted(v["ref"][-2:] for v in rec["variants"])
    assert kept == ["v1", "v2"]  # 1/3 each; v5/v6 at the ceiling and the always-fail ones dropped
    ff = rec["fail_first"]
    assert ff["outcome"] == "kept" and ff["k_screen"] == 3 and ff["n_kept"] == 2
    whys = " ".join(d["why"] for d in rec["dropped"])
    assert "ceiling: incumbent passed 3/3" in whys and "always fails" in whys
    assert all(c[1] == "inc" for c in ds.calls if c[0].startswith("screen_"))
    assert len({c[2] for c in ds.calls if c[0].startswith("screen_")}) == ff["n_screened"] > 4
    # dropped variants are unregistered; the kept ones stay registered
    assert {v["ref"] for v in rec["variants"]} <= set(ds.variants)
    assert not any(d.get("ref") in ds.variants for d in rec["dropped"])
    # the A/B: kept variants (one cluster) + the searched task H0 failed in mining (own cluster)
    ab = json.loads((out / "ab_report.json").read_text())
    assert "T" in ab["check_tasks"] and ab["clusters"]["T"] == "T"
    assert ab["in_sample_check_tasks"] == ["T"] and "IN-SAMPLE" in ab["in_sample_note"]
    assert ab["decision"]["effective_n"] == 2
    assert any(c[0].startswith("dispose") and c[2] == "T" for c in ds.calls)
    fr = json.loads((out / "final_results.json").read_text())
    assert fr["full_method"]["ab"][0]["in_sample_check_tasks"] == ["T"]
    assert "fail-first screen kept 2 of" in (out / "results.md").read_text()


def test_all_ceiling_variants_are_a_recorded_outcome_not_an_ab(tmp_path):
    """sganalog-16: H0 passed every variant. Now no fixer and no A/B for that cause."""
    ds = _FFStub(all_ceiling=True)
    lp, res, out = _run(tmp_path, ds)
    assert res["status"] == "complete", res.get("halted")
    staged = lp.state["staged"]
    assert staged and all(not r["variants"] for r in staged.values())
    synthesized = [r for r in staged.values() if r.get("fail_first")]
    assert synthesized and all(r["fail_first"]["outcome"] == "no_harness_fixable_failure" for r in synthesized)
    assert all("no harness-fixable failure found for this cause" in r["no_fixture"] for r in synthesized)
    assert not any(c[0].startswith("dispose") for c in ds.calls)
    ab = json.loads((out / "ab_report.json").read_text())  # the core loop's skip record only
    assert ab["decision"]["accept"] is False and "check_tasks" not in ab
    assert not any(c["role"] == "fixer" for c in lp.llm.calls)
    assert not lp.state.get("screening")


def test_under_min_keep_survivors_drops_the_cause(tmp_path):
    lp, res, _out = _run(tmp_path, _FFStub(sometimes=(1,)))
    assert res["status"] == "complete"
    recs = [r for r in lp.state["staged"].values() if r.get("fail_first")]
    assert recs and all(r["fail_first"]["outcome"] == "no_harness_fixable_failure" for r in recs)
    assert any("under min_keep" in d["why"] for r in recs for d in r["dropped"])


def test_fail_first_is_on_by_default_and_validated():
    ff = fail_first_cfg({"full_method": {"task": "T", "staging": {"n_variants": 4}}})
    assert ff == {"n_variants": 12, "k_screen": 3, "min_keep": 2, "max_keep": 4,
                  "keep_always_fail": False, "include_search_fails": True}
    assert fail_first_cfg({"full_method": {"task": "T", "fail_first": {"enabled": False}}}) is None
    assert fail_first_cfg({}) is None
    with pytest.raises(ValueError):
        fail_first_cfg({"full_method": {"fail_first": {"k_screen": 1}}})
    assert screen_keep(1, 3, False)[0] and screen_keep(2, 3, False)[0]
    assert not screen_keep(3, 3, False)[0] and not screen_keep(0, 3, False)[0]
    assert screen_keep(0, 3, True)[0] and not screen_keep(0, 0, True)[0]


def test_cli_refuses_a_bad_fail_first_block(tmp_path, capsys):
    from pdrl_loop import cli

    rc = cli.main(["run", "--adapter", "ext:sganalog", "--full-method",
                   '{"task": "x", "fail_first": {"k_screen": 1}}', "--no-search-from-h0-fails",
                   "--cap-usd", "1", "--dry-run", "--runs-root", str(tmp_path)])
    assert rc == 2 and "fail_first" in capsys.readouterr().err


def test_counts_include_the_screen_and_the_failed_task():
    cfg = {"rounds": 2, "max_candidates": 2, "k_search": 4, "k_ab": 5, "k_final": 5, "fixer_attempts": 2,
           "full_method": {**FF_FM, "staging": {"n_variants": 4, "max_calls": 2}}}
    w = functional_counts(cfg, n_cal=6, n_ctrl_cand=4)["worst"]["agent_runs"]
    assert w["fail-first screen (incumbent on each variant, k_screen)"] == 4 * 12 * 3
    assert w["A/B (variants + controls, both arms)"] == 4 * 2 * (4 + 1 + 3) * 5


def test_dry_run_screens_follow_max_findings():
    fm = {**json.loads(json.dumps(FF_FM)), "staging": {"n_variants": 4, "max_calls": 2, "max_findings": 3}}
    cfg = {"rounds": 2, "max_candidates": 2, "k_search": 4, "k_ab": 5, "k_final": 5, "fixer_attempts": 2,
           "full_method": fm}
    w = functional_counts(cfg, n_cal=6, n_ctrl_cand=4)["worst"]["agent_runs"]
    assert w["fail-first screen (incumbent on each variant, k_screen)"] == 2 * 3 * 12 * 3


def test_min_keep_drop_record_and_in_sample_task_of_the_mining_incumbent(tmp_path):
    lp, _res, _out = _run(tmp_path, _FFStub(sometimes=(1,)))
    recs = [r for r in lp.state["staged"].values() if r.get("fail_first")]
    assert recs and all(not any(x["kept"] for x in r["fail_first"]["per_variant"].values()) for r in recs)
    assert lp.state["search_fail_tasks"] == ["T"]
    lp.state["incumbent"] = "H9"  # an accept mid-round must not drop the task from later A/Bs
    assert lp._search_fail_tasks() == ["T"]
