"""$0 offline checks for the full-run profile (configs/full_analogcoder.json): the final-stage
budget floor (a clean budget stop of the search, then the final and results still run), multi
round / multi candidate search against the current incumbent, protected tasks from the A/B's own
control runs, the stratified split, the float-noise margin of the acceptance rule, and the config
itself. No dataset, no model, no network."""

from __future__ import annotations

import json
import random

import pytest
from test_smoke_v2_fixes import _PaidStub

from pdrl_loop import cli
from pdrl_loop.cost import CapExceeded, CostGuard, FloorReached
from pdrl_loop.llm import FakeLLM
from pdrl_loop.loop import Loop, stratified_split
from pdrl_loop.stats import EPS, control_protected, criteria, decide
from pdrl_loop.tests.selftest_v2 import _cfg
from pdrl_loop.tracking import Tracker
from pdrl_loop.util import read_jsonl

FULL = dict(
    n_search=1,
    n_val=2,
    n_test=2,
    search_from_h0_fails=False,
    k_ab=2,
    k_final=2,
    rounds=3,
    max_candidates=2,
    protected_mode="control",
    protected_min_passes=2,
    tolerance=0.5,
    run_ceiling_usd=0.3,
    final_reserve_run_usd=0.1,  # 2 arms x 2 test x k_final 2 x $0.10 = $0.80 kept back
    est_llm_usd=0.0,
)


# ---- cost guard floor ------------------------------------------------------------------------
def test_floor_refuses_search_reservations_and_clears_for_final(tmp_path):
    g = CostGuard(2.0, tmp_path / "ledger.jsonl")
    g.floor_usd = 0.8
    g.settle(g.reserve("a", 0.9), 0.9)  # 0.9 + 0.3 = 1.2 = cap - floor: allowed
    with pytest.raises(FloorReached) as ei:
        g.reserve("b", 0.31)
    assert isinstance(
        ei.value, CapExceeded
    )  # callers that only know CapExceeded still stop
    g.reserve("free", 0.0)  # a $0 (fake) reservation is never refused by the floor
    g.floor_usd = 0.0  # the final stage
    g.reserve("final", 0.31)
    ev = read_jsonl(tmp_path / "ledger.jsonl")
    assert [e["event"] for e in ev].count("refused_floor") == 1


class _StageCost(_PaidStub):
    """A paid stub whose run cost depends on the stage (A/B runs dearer than the search)."""

    def __init__(self, calls, costs: dict):
        super().__init__(calls)
        self.costs = costs

    def runner(self, *, fake, out, guard, cfg):
        inner = super().runner(fake=fake, out=out, guard=guard, cfg=cfg)
        ds = self

        class R:
            final_run_budget_usd = None

            def run(self, ref, harness, *, stage, arm, rep):
                ds.cost = ds.costs.get(stage, 0.1)
                inner.final_run_budget_usd = self.final_run_budget_usd
                return inner.run(ref, harness, stage=stage, arm=arm, rep=rep)

        return R()


def _budget_run(tmp_path, cap, ds=None, **kw):
    calls: list = []
    out = tmp_path / "run"
    tr = Tracker(out, "stub-1-abcdef0", echo_markers=False)
    ds = ds(calls) if ds else _PaidStub(calls)
    lp = Loop(ds, _cfg(out, cap_usd=cap, **{**FULL, **kw}), tracker=tr)
    return lp, lp.run(), calls, out


def test_budget_stop_mid_ab_still_runs_final_and_results(tmp_path):
    """A/B runs cost more than the search runs the pre-check measured, so the round 1 A/B
    reaches the final-stage reserve part way: the search stops cleanly (the candidate is not
    accepted, the reason is recorded), every search stage is marked done, H-PD stays H0, and
    the final runs in full under the hard cap, then the results stage."""

    def mk(calls):
        return _StageCost(calls, {"h0": 0.05, "dispose": 0.25, "final": 0.1})

    lp, res, calls, out = _budget_run(tmp_path, 1.6, ds=mk)
    assert res["status"] == "complete" and res["halted"] is None
    bs = res["budget_stop"]
    assert bs and bs["stage"] == "dispose" and "final stage" in bs["reason"]
    assert bs["floor_usd"] == pytest.approx(0.8)  # 2 arms x 2 tasks x k 2 x $0.10
    assert 0 < sum(1 for c in calls if c[0] == "dispose") < 8  # cut part way
    ab = json.loads((out / "ab_report.json").read_text())
    assert ab["decision"]["accept"] is False and ab.get("budget_stop") is True
    assert "budget stop mid-A/B" in ab["decision"]["reason"]
    assert lp.state["incumbent"] == lp.state["H0"]
    assert sum(1 for c in calls if c[0] == "final") == 2 * 2 * 2
    assert res["stages_done"] == [
        "split",
        "h0",
        "jury",
        "fix",
        "dispose",
        "final",
        "results",
    ]
    assert res["results"] and res["results"]["budget_stop"]["stage"] == "dispose"
    assert lp.guard.spent <= 1.6 + 1e-9
    led = read_jsonl(out / "ledger.jsonl")
    assert any(e["event"] == "refused_floor" for e in led)
    assert not any(
        e["event"] == "refused" for e in led
    )  # the hard cap itself was never hit
    assert "Search stopped on budget" in (out / "results.md").read_text()
    ev = read_jsonl(out / "events.jsonl")
    assert any(e.get("stage") == "budget" and e.get("phase") == "stop" for e in ev)
    end = [e for e in ev if e.get("stage") == "dispose" and e.get("phase") == "end"]
    assert end and end[-1]["status"] == "budget_stop"


def test_precheck_stops_before_an_unaffordable_step(tmp_path):
    """With the measured run cost the round 2 pre-check sees that search + one A/B does not
    fit above the reserve and stops before paying for any of it (round 1 fits)."""
    lp, res, calls, out = _budget_run(tmp_path, 2.0)
    assert res["status"] == "complete"
    assert "round 2" in res["budget_stop"]["reason"]
    assert sum(1 for c in calls if c[0] == "dispose") == 8  # round 1's A/B finished
    assert not [c for c in calls if c[0].startswith("search_r")]
    assert sum(1 for c in calls if c[0] == "final") == 8
    ev = read_jsonl(out / "events.jsonl")
    pre = [e for e in ev if e.get("phase") == "precheck"]
    assert pre and pre[0]["status"] == "ok" and pre[-1]["status"] == "stop"


def test_no_floor_without_reserve_or_under_zero_cap(tmp_path):
    lp = Loop(
        _PaidStub([]),
        _cfg(tmp_path / "a", cap_usd=5.0, **{**FULL, "final_reserve_run_usd": None}),
    )
    assert lp._final_reserve() == 0.0
    lp = Loop(_PaidStub([]), _cfg(tmp_path / "b", cap_usd=0.0, **FULL))
    assert lp._final_reserve() == 0.0  # fake dry run: nothing to keep back


# ---- multi round / multi candidate ------------------------------------------------------------
class _HarnessAware(_PaidStub):
    """H0 fails the val tasks; any other harness passes everything except the search runs
    (those always fail, so every round's jury has a failure to read)."""

    def __init__(self, calls):
        super().__init__(calls, cost=0.0)

    def runner(self, *, fake, out, guard, cfg):
        inner = super().runner(fake=fake, out=out, guard=guard, cfg=cfg)
        ds = self

        class R:
            final_run_budget_usd = None

            def run(self, ref, harness, *, stage, arm, rep):
                inner.final_run_budget_usd = self.final_run_budget_usd
                rec = inner.run(ref, harness, stage=stage, arm=arm, rep=rep)
                search = stage == "h0" or stage.startswith("search_r")
                rec["passed"] = not search and (
                    harness.name != "H0" or ref not in ds.h0_fails
                )
                return rec

        return R()


def _two_classes(fixer_calls: list):
    def reply(role, prompt):
        if role == "fixer":
            fixer_calls.append(prompt)
            n = len(fixer_calls)
            return json.dumps(
                {
                    "file": f"skills/check-{n}.md",
                    "new_content": f"Check your work before finishing ({n}).\n",
                    "rationale": "r",
                    "unit_test": {"file": "RENDERED", "must_contain": ["Check your"]},
                }
            )
        cats = (
            ["spec-misread"]
            if role == "judge-kimi"
            else ["no-self-verification", "premature-stop"]
        )
        return json.dumps(
            {
                "findings": [
                    {
                        "category": c,
                        "summary": "s",
                        "evidence": "run 1",
                        "general_fix": "g",
                    }
                    for c in cats
                ]
            }
        )

    return reply


def test_rounds_try_each_class_once_against_the_current_incumbent(tmp_path):
    out = tmp_path / "run"
    tr = Tracker(out, "stub-1-abcdef0", echo_markers=False)
    ds = _HarnessAware([])
    lp = Loop(
        ds,
        # k_ab 3: 2 val tasks x 3 reps = 6 differing pairs, so the sign-flip cross-check
        # can reach p < 0.05 (exact 1/64); at k_ab 2 the smallest p is 1/16
        _cfg(
            out,
            cap_usd=10.0,
            **{**FULL, "rounds": 2, "k_ab": 3, "final_reserve_run_usd": None},
        ),
        tracker=tr,
    )
    lp.stage_split()
    ds.h0_fails = set(lp.state["split"]["val"])
    fixer_calls: list = []
    lp.llm = FakeLLM(lp.guard, _two_classes(fixer_calls), tracker=tr)
    res = lp.run()
    assert res["status"] == "complete"
    log = lp.state["rounds_log"]
    r1 = [(c["category"], c.get("accept")) for c in log[0]["cands"]]
    # round 1: one candidate per agreed class, never the same class twice in a round
    assert r1 == [("no-self-verification", True), ("premature-stop", False)]
    # candidate 2 was A/B'd against the CURRENT incumbent (H1, accepted just before)
    ab2 = json.loads((out / "rounds" / "r1c2_ab.json").read_text())
    assert ab2["incumbent"]["name"] == "H1" and ab2["candidate"]["name"] == "H2"
    # control-run protection: the val tasks H1 passed in >= 2 of its 2 control runs
    assert set(ab2["protected"]) == set(lp.state["split"]["val"])
    assert ab2["criteria"]["protected_mode"] == "control"
    # round 2 (incumbent H1): "no-self-verification" was tried on H0 only, so it is tried on
    # H1; "premature-stop" was already tried on H1 (round 1 c2), so it is not tried again
    r2 = log[1]
    assert [c["category"] for c in r2["cands"]] == ["no-self-verification"]
    assert len(fixer_calls) == 3
    assert [a["name"] for a in lp.state["accepted_changes"]] == ["H1"]
    fin = [r for r in read_jsonl(out / "runs.jsonl") if r["stage"] == "final"]
    assert {r["harness"] for r in fin if r["arm"] == "current"} == {"H1"}
    assert [r["round"] for r in res["results"]["rounds"]] == [1, 2]
    markers = (out / "stage_markers.log").read_text()
    assert "dispose.r1c2 ok" in markers and "dispose.r2 ok" in markers


def test_multi_round_resume_repeats_no_run_and_no_model_call(tmp_path):
    """A hard-cap halt inside round 2 (no reserve configured), then a resume with a higher
    cap: finished runs are reused and the round 1 jury and fixer are not called again."""
    from pdrl_loop.fixer import make_fake_fixer
    from pdrl_loop.jury import fake_judge_reply

    llm_calls: list = []
    fixer = make_fake_fixer(None)

    def responder(role, prompt):
        llm_calls.append(role)
        return (
            fixer(role, prompt) if role == "fixer" else fake_judge_reply(role, prompt)
        )

    calls: list = []
    out = tmp_path / "run"
    kw = {**FULL, "rounds": 2, "final_reserve_run_usd": None}
    for cap in (1.1, 5.0):
        tr = Tracker(out, "stub-1-abcdef0", echo_markers=False)
        lp = Loop(_PaidStub(calls), _cfg(out, cap_usd=cap, **kw), tracker=tr)
        lp.llm = FakeLLM(lp.guard, responder, tracker=tr)
        res = lp.run()
        if cap == 1.1:
            assert res["status"] == "halted" and "cost cap" in res["halted"]
            assert not lp.state["rounds_log"][1].get("done")
    assert res["status"] == "complete", res["halted"]
    assert len(calls) == len(set(calls))  # no agent run twice
    assert llm_calls.count("fixer") == 1
    assert llm_calls.count("judge-claude") == 2  # round 1 + round 2, once each
    assert [r["round"] for r in lp.state["rounds_log"] if r["done"]] == [1, 2]


def test_single_round_profile_unchanged(tmp_path):
    """smoke_v2 (rounds 1, one candidate): no rounds log, no rounds.json, same stages."""
    out = tmp_path / "run"
    res = Loop(_PaidStub([], cost=0.0), _cfg(out, cap_usd=10.0)).run()
    assert res["status"] == "complete", res["halted"]
    assert res["rounds"] is None
    assert not (out / "rounds.json").exists()
    assert res["stages_done"] == [
        "split",
        "h0",
        "jury",
        "fix",
        "dispose",
        "final",
        "results",
    ]


# ---- statistics ---------------------------------------------------------------------------------
def test_acceptance_rule_float_margin():
    crit = criteria(
        0.05, 200, 7, 0.2, 0.9, protected_mode="control", protected_min_passes=4, k_ab=5
    )
    # an exact-zero gain must not pass "lower bound > 0" through float noise
    pairs = {f"t{i}": ([1, 1, 0, 1, 0], [1, 1, 0, 1, 0]) for i in range(4)}
    assert not decide(pairs, [], crit)["accept"]
    # a protected task exactly one run of five worse holds at tolerance 0.2 (0.6 - 0.8)
    d = decide({"a": ([1, 1, 1, 1, 0], [1, 1, 1, 0, 0])}, ["a"], crit)
    assert d["protected"]["a"]["holds"]
    assert EPS < 1e-6
    prot = control_protected(
        {"a": ([1, 1, 1, 1, 0], []), "b": ([1, 1, 1, 0, 0], [])}, ["a", "b"], 4
    )
    assert prot["a"]["protected"] and not prot["b"]["protected"]


def test_stratified_split_is_proportional_and_seeded():
    cat = {f"e{i}": "Easy" for i in range(8)} | {f"m{i}": "Medium" for i in range(5)}
    cat |= {f"h{i}": "Hard" for i in range(6)}
    order = sorted(cat)
    v1 = stratified_split(order, 4, 10, cat.get, random.Random(7))
    v2 = stratified_split(order, 4, 10, cat.get, random.Random(7))
    assert v1 == v2
    val, test, rest, rec = v1
    assert (len(val), len(test), len(rest)) == (4, 10, 5)
    assert set(val) | set(test) | set(rest) == set(cat)
    for g, n in rec["strata"].items():  # every stratum is split about in proportion
        assert abs(rec["counts"]["test"][g] - n * 10 / 19) < 1
        assert abs(rec["counts"]["val"][g] - n * 4 / 19) < 1


# ---- the config ---------------------------------------------------------------------------------
def test_full_analogcoder_config_loads_and_sizes_cap():
    p = cli.build_parser()
    a = p.parse_args(["run", "--adapter", "ext:analogcoder", "--cap-usd", "75"])
    valid = set(vars(a)) - {"cmd", "config"}
    cfg = cli.load_config("full_analogcoder", valid, adapter="ext:analogcoder")
    assert (
        cfg["sizes"] == "5/4/10" and cfg["rounds"] == 4 and cfg["max_candidates"] == 2
    )
    assert cfg["k_ab"] == 5 and cfg["k_final"] == 3 and cfg["k_search"] == 1
    assert cfg["protected_mode"] == "control" and cfg["protected_min_passes"] == 4
    assert cfg["run_ceiling_usd"] == 0.75 and cfg["stratify"] and cfg["full_pool"]
    assert cfg["model"] == "claude-opus-5-5" and cfg["effort"] == "high"
    n_s, n_v, n_t = (int(x) for x in cfg["sizes"].split("/"))
    runs_max = (
        cfg["rounds"]
        * (n_s * cfg["k_search"] + cfg["max_candidates"] * 2 * n_v * cfg["k_ab"])
        + 2 * n_t * cfg["k_final"]
    )
    assert runs_max == 400
    assert (
        runs_max * cfg["est_run_usd"] + 2 < 75 <= 80
    )  # worst case at the mean fits the cap
    reserve = 2 * n_t * cfg["k_final"] * cfg["final_reserve_run_usd"]
    assert reserve == pytest.approx(17.4)
