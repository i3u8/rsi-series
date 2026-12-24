"""$0 checks of the full PD-RL method on a benchmark (config ``full_method``, loop.full_loop):
unit tests for each piece, and one fake-model end-to-end run that goes mining -> staging ->
calibration -> controls -> A/B -> accept / reject -> A/A -> sham-harm -> final -> results.
No dataset, no model, no network."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from pdrl_loop import calibration, controls, findings, fullstats, kinds, staging
from pdrl_loop.adapters import save_transcripts
from pdrl_loop.adapters.ext import _fake_stream
from pdrl_loop.cost import CostGuard
from pdrl_loop.fixer import propose
from pdrl_loop.full_loop import FUNCTIONAL_LABEL, functional_counts, functional_split
from pdrl_loop.harness import Harness
from pdrl_loop.leak import LeakTerms
from pdrl_loop.llm import FakeLLM
from pdrl_loop.loop import Loop
from pdrl_loop.tests.selftest_v2 import _cfg
from pdrl_loop.tracking import Tracker
from pdrl_loop.util import read_jsonl

MARK = "re-read the specification"  # the fake fixer's edit (fixer.FAKE_BODY)
SHAM = "Work fast"


# ---- 1. mining: same-issue agreement, outside-high confirm path, seat status ---------------------
def _f(runs, cat, what, root, sev="medium"):
    return {"runs": runs, "severity": sev, "category": cat, "what_happened": what,
            "expected": "x", "root_cause": root, "general_fix": "y"}


def test_same_category_different_issue_is_not_agreement():
    v = {
        "claude": {"findings": [_f([1], "spec-misread", "agent skipped the device table",
                                   "no inventory of devices before writing")]},
        "gpt": {"findings": [_f([2], "spec-misread", "agent misread supply polarity",
                                "voltage rails ignored completely")]},
        "kimi": {"error": "unparseable reply: no JSON", "findings": []},
    }
    ag = findings.agree_findings(v, counted=None, min_overlap=0.1)
    assert ag["confirmed"] == []  # same category, different runs and causes: no finding
    v["gpt"]["findings"] = [_f([1, 3], "spec-misread", "agent skipped devices in the table",
                               "no inventory of devices before writing the answer")]
    ag = findings.agree_findings(v, counted=None, min_overlap=0.1)
    assert len(ag["confirmed"]) == 1 and ag["confirmed"][0]["seats"] == ["claude", "gpt"]
    assert ag["confirmed"][0]["path"] == "two_seats_same_issue"


def test_outside_high_needs_in_house_confirm_and_uncalibrated_seats_do_not_count():
    v = {
        "claude": {"findings": [_f([1], "no-self-verification", "no check of output",
                                   "no self check step")]},
        "gpt": {"findings": [_f([1], "no-self-verification", "did not check output",
                                "no self check step at the end")]},
        "kimi": {"findings": [_f([2], "tool-misuse", "wrote the file twice", "lost track", "high")]},
    }
    ag = findings.agree_findings(v, counted=None, min_overlap=0.1)
    assert len(ag["confirmed"]) == 1 and len(ag["pending_confirm"]) == 1
    assert ag["pending_confirm"][0]["seats"] == ["kimi"]
    # gpt not calibrated: the claude/gpt issue has one counted seat only
    ag2 = findings.agree_findings(v, counted=["claude", "kimi"], min_overlap=0.1)
    assert ag2["confirmed"] == [] and ag2["counted"] == ["claude", "kimi"]


def test_parse_findings_keeps_valid_runs_and_normalises():
    out = findings.parse_findings(json.dumps({"findings": [
        {"runs": [1, 9, "2"], "severity": "HIGH", "category": "nope", "what_happened": "a"}]}), 3)
    assert out[0]["runs"] == [1, 2] and out[0]["severity"] == "high" and out[0]["category"] == "other"
    with pytest.raises(ValueError):
        findings.parse_findings('{"findings": null}', 3)


def test_seat_status_names_reasoning_exhaustion():
    """The 2026-11-11 Kimi seat: 8,000 output tokens, all reasoning, no JSON."""
    kimi = {"error": "unparseable reply: no JSON object in reply", "max_tokens": 8000,
            "tokens": {"output": 8003, "reasoning": 8000}}
    assert findings.seat_status(kimi) == "reasoning_exhausted"
    assert findings.seat_status({"error": None, "findings": []}) == "answered_empty"
    assert findings.seat_status({"error": None, "findings": [1], "retried_empty": True}) == "answered_after_retry"
    assert findings.seat_status({"error": "HTTPError: 500"}) == "error"


# ---- 4. calibration --------------------------------------------------------------------------------
def test_calibration_catch_kept_pass_ci_and_floors():
    labels = [False, False, False, False, True, True, True, True]
    good = {i: ("fail" if not x else "pass") for i, x in enumerate(labels, 1)}
    s = calibration.score(labels, good, {"min_fail": 4, "min_pass": 4})
    assert s["calibrated"] and s["catch_rate"] == 1.0 and s["kept_pass_rate"] == 1.0
    assert s["catch_ci95"][0] < 1.0 and s["n_fail"] == 4
    lazy = {i: "pass" for i in range(1, 9)}  # a judge that passes everything
    s2 = calibration.score(labels, lazy, {"min_fail": 4, "min_pass": 4})
    assert not s2["calibrated"] and "catch rate 0.00" in s2["reason"]
    s3 = calibration.score(labels[:2] + labels[4:], good, {"min_fail": 4})
    assert not s3["calibrated"] and "min 4" in s3["reason"]
    assert calibration.score(labels, None, {})["calibrated"] is False
    assert calibration.hide_outcome("x\nOUTCOME: fail").endswith("OUTCOME: (hidden)")


# ---- 5. controls + MOVED/HELD ---------------------------------------------------------------------
class _Feat:
    def __init__(self, f):
        self.f = f

    def control_features(self, ref):
        return self.f[ref]


def test_nearby_controls_rank_by_family_then_size_and_qualify():
    ds = _Feat({
        "T": {"category": "transcription", "family": "amplifier", "size": 10},
        "A": {"category": "transcription", "family": "amplifier", "size": 7},
        "B": {"category": "transcription", "family": "dac", "size": 10},
        "C": {"category": "transcription", "family": "amplifier", "size": 12},
        "S": {"category": "sizing", "family": "opamp", "size": 10},
    })
    got = [x["task"] for x in controls.nearby(ds, ["T"], ["A", "B", "C", "S"], n=5)]
    assert got == ["C", "A", "B"]  # same family by size, then other family; other category out
    rec = lambda p, s=1.0: {"passed": p, "score": s}  # noqa: E731
    q = controls.qualify({"A": [rec(1), rec(1), rec(1)], "C": [rec(1), rec(0), rec(1)],
                          "B": [rec(1), rec(1)]}, k_base=3, max_sd=0.1, kind_of=lambda t: "pass_fail")
    assert q["A"]["qualified"] and not q["C"]["qualified"] and not q["B"]["qualified"]
    assert q["A"]["expert_status"] == "pending"


def test_control_verdict_binary_and_scored():
    held = fullstats.control_verdict("pass_fail", [1, 1, 0], [1, 1, 0])
    moved = fullstats.control_verdict("pass_fail", [1, 1, 1], [1, 0, 1])
    assert held["verdict"] == "HELD" and moved["verdict"] == "MOVED" and moved["moved_reps"] == [1]
    # a 0 -> 1 change is not harm under the binary rule
    assert fullstats.control_verdict("pass_fail", [0, 1], [1, 1])["verdict"] == "HELD"
    sc = fullstats.control_verdict("scored", [1, 1, 1], [1, 1, 1], a_scores=[0.9, 0.91, 0.9],
                                   b_scores=[0.6, 0.62, 0.61], base_sd=0.01)
    assert sc["verdict"] == "MOVED"
    assert fullstats.control_verdict("pass_fail", [], [])["verdict"] == "MOVED"  # unmeasured


# ---- clustered statistics ---------------------------------------------------------------------------
def test_clusters_are_never_independent_samples():
    pairs = {f"v{i}": ([0, 0, 0], [1, 1, 1]) for i in range(6)}
    one = fullstats.clustered_bootstrap_lb(pairs, {f"v{i}": "F1" for i in range(6)},
                                           alpha=0.05, n_boot=300, seed=1)
    assert one["effective_n"] == 1 and one["n_tasks"] == 6
    p_one = fullstats.clustered_sign_flip(pairs, {f"v{i}": "F1" for i in range(6)}, seed=1)
    p_ind = fullstats.clustered_sign_flip(pairs, None, seed=1)
    assert p_one["n_clusters"] == 1 and p_ind["n_clusters"] == 6
    # identity: no clusters = the core rule's sign-flip test, byte for byte
    from pdrl_loop.stats import sign_flip_test

    mixed = {"a": ([0, 1, 0], [1, 1, 0]), "b": ([1, 1], [0, 1])}
    assert fullstats.clustered_sign_flip(mixed, None, seed=3)["p_gain"] == sign_flip_test(mixed, seed=3)["p_gain"]
    # weighting: a cluster of 5 identical variants counts as much as one other task
    w = {**{f"v{i}": ([0], [1]) for i in range(5)}, "x": ([1], [0])}
    cl = {f"v{i}": "F" for i in range(5)}
    assert fullstats.clustered_bootstrap_lb(w, cl, alpha=0.05, n_boot=50, seed=0)["point"] == pytest.approx(0.0)


def test_decide_full_needs_controls_and_gain():
    crit = fullstats.full_criteria(0.05, 300, 1, controls={})
    pairs = {**{f"v{i}": ([0, 0, 0], [1, 1, 1]) for i in range(4)},
             "c1": ([1, 1, 1], [1, 1, 1])}
    cl = {f"v{i}": ("F1" if i < 2 else "F2") for i in range(4)}
    d = fullstats.decide_full(pairs, check_tasks=[f"v{i}" for i in range(4)], clusters=cl,
                              controls=["c1"], control_kinds={}, control_scores={},
                              control_base_sd={}, crit=crit)
    assert d["accept"] and d["effective_n"] == 2
    pairs["c1"] = ([1, 1, 1], [1, 0, 1])
    d2 = fullstats.decide_full(pairs, check_tasks=[f"v{i}" for i in range(4)], clusters=cl,
                               controls=["c1"], control_kinds={}, control_scores={},
                               control_base_sd={}, crit=crit)
    assert not d2["accept"] and d2["moved"] == ["c1"]
    d3 = fullstats.decide_full(pairs, check_tasks=["v0"], clusters=cl, controls=[],
                               control_kinds={}, control_scores={}, control_base_sd={}, crit=crit)
    assert not d3["accept"] and d3["controls_present"] is False


# ---- 3. failing-then-passing ------------------------------------------------------------------------
def test_fixer_rejects_a_test_that_passes_on_the_incumbent(tmp_path):
    h0 = Harness.create(tmp_path / "harness" / "H0", system_prompt=f"base. {MARK}.\n", name="H0",
                        start_harness={})
    reply = json.dumps({"file": "skills/s.md", "new_content": f"Always {MARK} first.\n",
                        "rationale": "r", "unit_test": {"file": "RENDERED", "must_contain": [MARK]}})
    llm = FakeLLM(CostGuard(0.0, tmp_path / "l.jsonl", fake=True), lambda role, p: reply)
    finding = {"category": "no-self-verification", "summary": "x"}
    off = propose(llm, h0, finding, LeakTerms(), tmp_path, attempts=2, cand_name="H1")
    assert off["candidate"] and off["discriminating"] is False  # recorded only (core rule)
    on = propose(llm, h0, finding, LeakTerms(), tmp_path, attempts=2, cand_name="H2",
                 require_discriminating=True)
    assert on["candidate"] is None
    assert all("failing-then-passing" in a["rejected"] for a in on["attempts"])


# ---- 8. metrics by kind -----------------------------------------------------------------------------
def test_sganalog_kinds_are_reported_apart():
    recs = [
        {"task": "vlm1", "arm": "A", "stage": "final", "rep": 0, "passed": True, "score": 1.0},
        {"task": "vlm1", "arm": "A", "stage": "final", "rep": 1, "passed": False, "score": 0.8},
        {"task": "sz1", "arm": "A", "stage": "final", "rep": 0, "passed": False, "score": 0.85},
    ]
    cat = {"vlm1": "transcription", "sz1": "sizing"}.get
    b = kinds.by_kind(recs, cat, dataset="ext:sganalog")
    assert b["transcription"]["exact_iso_rate"] == 0.5
    assert b["transcription"]["mean_structural_f1"] == pytest.approx(0.9)
    assert b["sizing"]["score_100"] == 85.0 and b["sizing"]["adapter_convention_pass_rate"] == 0.0
    lines = kinds.md({"A": b, "B": b}, ("A", "B"))
    assert any("score /100" in ln for ln in lines) and any("exact iso" in ln for ln in lines)


# ---- 2. staging -------------------------------------------------------------------------------------
class _SynDS:
    name = "ext:stub"

    def __init__(self):
        self.reg = {}

    def variant_family(self, ref):
        return {"family": "amplifier", "n_devices": 8}

    def variant_spec_help(self, ref):
        return "{...}"

    def materialize_variant(self, src, spec, root, vid):
        if spec.get("seed") == 3:
            return {"ok": False, "why": "render: pins without a label"}
        self.reg[f"syn_{vid}"] = spec
        return {"ok": True, "ref": f"syn_{vid}", "vid": vid}

    def oracle_check(self, ref, root):
        return {"task": ref, "passed": not ref.endswith("v4"), "error": None if not ref.endswith("v4") else "x"}

    def variant_distinct(self, src, ref):
        return {"distinct": True}

    def unregister_variant(self, ref):
        self.reg.pop(ref, None)


def test_staging_drops_variants_whose_reference_fails_and_tops_up(tmp_path):
    ds = _SynDS()
    llm = FakeLLM(CostGuard(0.0, tmp_path / "l.jsonl", fake=True), staging.fake_reply)
    f = {"finding_id": "abc", "category": "spec-misread", "what_happened": "w", "expected": "e",
         "root_cause": "r"}
    rec = staging.synthesize(llm, ds, f, "T", tmp_path / "staged", n=3, max_calls=2)
    assert [v["ref"] for v in rec["variants"]] == ["syn_abcv1", "syn_abcv2"]
    assert {d["vid"] for d in rec["dropped"]} == {"abcv3", "abcv4"}  # bad render; failing reference
    assert len(rec["calls"]) == 2 and "syn_abcv4" not in ds.reg
    case = staging.staged_case("ext:stub", f, "T", ["r1"], {"tier": "small"})
    assert case["expert_status"] == "pending" and case["synthetic"] is True
    assert case["provenance"]["seed_id"] == "abc"


# ---- stopping rule -----------------------------------------------------------------------------------
def test_stop_rule_two_rounds_without_new_high():
    lp = Loop.__new__(Loop)
    lp.cfg = {"full_method": {"stopping": {"rule": "two_rounds_no_new_high"}}}
    lp.state = {"new_high": {"r1": 2, "r2": 0, "r3": 0}}
    assert not lp._stop_rule_hit(2) and not lp._stop_rule_hit(3) and lp._stop_rule_hit(4)


def test_pinned_configs_never_enable_the_full_method():
    root = Path(__file__).resolve().parents[1] / "src" / "pdrl_loop" / "configs"
    for p in root.glob("*.json"):
        d = json.loads(p.read_text())
        if p.name.startswith("functional_"):
            continue
        assert "full_method" not in d, p.name
        assert d.get("split_mode") != "functional", p.name


# ---- end to end, fake model ---------------------------------------------------------------------------
BY_TASK = {"T": {"n": 2, "passes": 1}, **{f"C{i}": {"n": 2, "passes": 2} for i in range(1, 6)},
           **{f"K{i}": {"n": 2, "passes": 2 if i > 3 else 0} for i in range(1, 7)}}
FEATS = {"T": ("transcription", "amplifier", 10), "C1": ("transcription", "amplifier", 9),
         "C2": ("transcription", "amplifier", 7), "C3": ("transcription", "amplifier", 12),
         "C4": ("transcription", "dac", 10), "C5": ("sizing", "opamp", 10)}


class _FullStub:
    kind = "ext"
    name = "ext:stubfm"
    default_exclude: list = []

    def __init__(self):
        self.variants: dict[str, dict] = {}
        self.calls: list = []

    def all_ids(self):
        return sorted(BY_TASK)

    def category(self, ref):
        if ref.startswith("syn_"):
            return "transcription"
        return FEATS.get(ref, ("transcription",))[0]

    def control_features(self, ref):
        c, f, s = FEATS.get(ref, ("transcription", None, 0))
        return {"category": c, "family": f, "size": s}

    def leak_terms(self):
        t = LeakTerms()
        t.ids.update(["T"])
        return t

    def license(self):
        return "test"

    def base_system_prompt(self):
        return "BASE PROMPT", {"source": "stub"}

    def oracle_pool(self, *, seed, need, exclude, work, oracle_run=None, pool=None, fake=False):
        return self.all_ids(), {"source": "stub"}

    # staging
    def variant_family(self, ref):
        return {"family": "amplifier", "n_devices": 10}

    def variant_spec_help(self, ref):
        return "{...}"

    def materialize_variant(self, src, spec, root, vid):
        if spec.get("seed") == 3:
            return {"ok": False, "why": "render failed"}
        rec = {"ref": f"syn_{vid}", "vid": vid, "source_task": src}
        self.variants[rec["ref"]] = rec
        return {"ok": True, **rec}

    def register_variant(self, rec):
        self.variants[rec["ref"]] = rec

    def unregister_variant(self, ref):
        self.variants.pop(ref, None)

    def oracle_check(self, ref, root):
        return {"task": ref, "passed": not ref.endswith("v4"), "error": None}

    def variant_distinct(self, src, ref):
        return {"distinct": True}

    def runner(self, *, fake, out, guard, cfg):
        ds = self

        class R:
            parallel_safe = True

            def run(self, ref, harness, *, stage, arm, rep):
                text = harness.render()
                if ref.startswith("syn_"):
                    assert ref in ds.variants  # a registered variant only
                    ok = MARK in text
                elif ref.startswith("K"):
                    ok = BY_TASK[ref]["passes"] > 0
                elif ref.startswith("C"):
                    ok = SHAM not in text
                else:  # the task: fails once per search, passes in the final with the change
                    ok = (MARK in text) if stage == "final" else rep % 2 == 1
                ds.calls.append((stage, arm, ref, rep))
                answer = "Done: the netlist is written." if ok else "I could not finish."
                rec = {"stage": stage, "arm": arm, "harness": harness.name, "harness_sha": harness.sha,
                       "task": ref, "rep": rep, "passed": ok, "score": 1.0 if ok else 0.4,
                       "grade_error": None, "cost_usd": 0.0, "cost_metered": True, "tokens": {},
                       "wall_s": 0.0, "route": "fake", "model": "fake", "effort": None, "error": None,
                       "grade_detail": {}}
                return save_transcripts(out, rec, _fake_stream(["netlist.spice"], answer))

        return R()


FM = {
    "task": "T",
    "jury_mode": "findings",
    "same_issue_min_overlap": 0.1,
    "confirm_max": 2,
    "require_failing_then_passing": True,
    "calibration": {"enabled": True, "tasks": [f"K{i}" for i in range(1, 7)], "k": 1, "batch": 4,
                    "catch_floor": 0.6, "kept_pass_floor": 0.6, "min_fail": 3, "min_pass": 3},
    "staging": {"enabled": True, "n_variants": 3, "max_calls": 2},
    "controls": {"n": 3, "n_candidates": 4, "k_base": 3, "max_sd": 0.10},
    "null_checks": {"aa": 1, "sham": 1, "max_check_tasks": 2},
    "stopping": {"rule": "two_rounds_no_new_high"},
    "fail_first": {"enabled": False},  # the pre-fail-first pipeline (tests/test_fail_first.py)
}


def _run(tmp_path, **kw):
    out = tmp_path / "run"
    ds = _FullStub()
    cfg = _cfg(out, split_mode="functional", search_from_h0_fails=False, k_search=2, k_ab=3,
               k_final=2, rounds=2, max_candidates=2, fixer_attempts=3, n_boot=300,
               prior_h0={"by_task": BY_TASK}, full_method=json.loads(json.dumps(FM)),
               profile="functional-v1", **kw)
    tr = Tracker(out, "stubfm-1-abcdef0", echo_markers=False)
    lp = Loop(ds, cfg, tracker=tr)
    return lp, lp.run(), ds, out


def test_full_method_end_to_end_fake(tmp_path):
    lp, res, ds, out = _run(tmp_path)
    assert res["status"] == "complete", res.get("halted")
    st = lp.state
    # split: one task searched + finaled; nearby controls (same family by size, never sizing)
    sp = json.loads((out / "split.json").read_text())
    assert sp["split"]["search"] == ["T"] and sp["split"]["test"] == ["T"]
    assert [x["task"] for x in sp["control_candidates"]] == ["C1", "C3", "C2", "C4"]
    # controls: qualified on 3 base runs each, expert approval pending
    assert st["controls"] == ["C1", "C3", "C2"]
    assert sum(1 for c in ds.calls if c[0] == "ctrlq") == 4 * 3
    # calibration: grader labels, every seat counted (all fake seats are right)
    cal = json.loads((out / "calibration.json").read_text())
    assert cal["counted"] == ["claude", "gpt", "kimi"] and cal["labels_source"] == "benchmark grader"
    assert cal["seats"]["claude"]["catch_rate"] == 1.0 and cal["seats"]["claude"]["n_fail"] == 3
    # mining: 2-of-3 same issue + kimi's outside high confirmed in-house; per-seat health kept
    j1 = json.loads((out / "jury.json").read_text())
    paths = sorted(f["path"] for f in j1["agreement"]["confirmed"])
    assert paths == ["outside_high_confirmed_in_house", "two_seats_same_issue"]
    assert j1["confirm_calls"][0]["confirmed"] is True
    assert set(j1["seat_health"]) == {"claude", "gpt", "kimi"}
    assert all(s["status"] == "answered" for s in j1["seat_health"].values())
    # staging: every confirmed finding staged; a bad render and a failing reference dropped
    staged = st["staged"]
    assert len(staged) == 2
    for rec in staged.values():
        assert len(rec["variants"]) == 2 and {d["vid"][-2:] for d in rec["dropped"]} == {"v3", "v4"}
        assert rec["case"]["expert_status"] == "pending"
    # round 1 cand 1: accepted on its variants (clustered: effective n 1) with every control HELD
    ab1 = json.loads((out / "ab_report.json").read_text())
    assert ab1["decision"]["accept"] is True
    assert ab1["decision"]["effective_n"] == 1 and set(ab1["clusters"].values()) == {ab1["finding_id"]}
    assert all(v["verdict"] == "HELD" for v in ab1["decision"]["controls"].values())
    assert ab1["decision"]["verifiable"]["failing_then_passing"] is True
    assert set(ab1["check_tasks"]) == set(ab1["clusters"]) and all(t.startswith("syn_") for t in ab1["check_tasks"])
    assert "T" not in {c[2] for c in ds.calls if c[0].startswith("dispose")}  # the final task never A/B'd
    # round 1 cand 2: its only tests would pass on the new incumbent -> no candidate
    r1 = st["rounds_log"][0]
    assert len(r1["cands"]) == 2 and r1["cands"][1]["accept"] is False
    assert r1["cands"][1]["reason"] == "fixer produced no candidate"
    f2 = json.loads(Path(r1["cands"][1]["fix"]).read_text())
    assert any("failing-then-passing" in str(a.get("rejected")) for a in f2["attempts"])
    # stopping record: round 1 found 2 new high findings, round 2 none
    assert st["new_high"]["r1"] == 2 and st["new_high"]["r2"] == 0
    # A/A: no false accept, no control moved; sham-harm: rejected with controls MOVED
    nc = st["null_checks"]["summary"]
    assert nc["aa_runs"] == 1 and nc["aa_false_accepts"] == 0 and nc["aa_with_control_moved"] == 0
    assert nc["sham_runs"] == 1 and nc["sham_detected"] == 1 and nc["sham_accepted"] == 0
    sham = json.loads((out / "null_checks" / "sham_1.json").read_text())
    assert sorted(sham["decision"]["moved"]) == ["C1", "C2", "C3"]
    # final + results: labelled functional, full-method report, per-kind metrics
    fr = json.loads((out / "final_results.json").read_text())
    assert fr["label"] == FUNCTIONAL_LABEL and fr["in_sample"] is True
    assert fr["final"]["hpd"]["pass_rate"] == 1.0 and fr["final"]["h0"]["pass_rate"] == 0.0
    assert fr["full_method"]["expert_status"].startswith("pending")
    assert fr["final_by_kind"]["current"]["transcription"]["pass_rate"] == 1.0
    md = (out / "results.md").read_text()
    assert "Full method (functional check)" in md and "Judge calibration" in md
    # every variant run was a registered variant; no variant was shown to the fixer
    fix1 = (out / "fix.json").read_text()
    assert "syn_" not in fix1
    assert all("syn_" not in json.dumps(x) for x in read_jsonl(out / "calls.jsonl") if x.get("role") == "fixer")


def test_full_method_resume_reregisters_variants(tmp_path):
    lp, res, ds, out = _run(tmp_path)
    ds2 = _FullStub()
    lp2 = Loop(ds2, lp.cfg, tracker=None)
    assert set(ds2.variants) == {v["ref"] for r in lp.state["staged"].values() for v in r["variants"]}
    assert lp2.state["done"] == lp.state["done"]


def test_staging_is_bounded_per_jury(tmp_path):
    """Two confirmed findings, max_findings 1: only the first is synthesized (the round
    pre-check's synthesis allowance is a real bound)."""
    fm = json.loads(json.dumps(FM))
    fm["staging"]["max_findings"] = 1
    out = tmp_path / "run"
    cfg = _cfg(out, split_mode="functional", search_from_h0_fails=False, k_search=2, k_ab=3, k_final=2,
               rounds=1, max_candidates=2, fixer_attempts=3, n_boot=200, prior_h0={"by_task": BY_TASK},
               full_method=fm)
    lp = Loop(_FullStub(), cfg)
    assert lp.run()["status"] == "complete"
    st = lp.state["staged"]
    assert len(st) == 2 and sum(1 for r in st.values() if r["variants"]) == 1
    assert any("not synthesized" in str(r["no_fixture"]) for r in st.values())
    assert sum(1 for c in lp.llm.calls if c["role"].startswith("synth-")) == 2  # one finding, <= 2 calls


def test_uncalibrated_seats_leave_no_finding(tmp_path):
    fm = json.loads(json.dumps(FM))
    fm["calibration"]["catch_floor"] = 1.01  # no seat can pass: nothing counts
    out = tmp_path / "run"
    cfg = _cfg(out, split_mode="functional", search_from_h0_fails=False, k_search=2, k_ab=3,
               k_final=2, rounds=1, max_candidates=1, fixer_attempts=3, n_boot=200,
               prior_h0={"by_task": BY_TASK}, full_method=fm)
    lp = Loop(_FullStub(), cfg)
    res = lp.run()
    assert res["status"] == "complete"
    j = json.loads((out / "jury.json").read_text())
    assert j["skipped"] == "jury_uncalibrated" and j["counted_seats"] == []
    assert lp.state.get("candidate") is None


def test_functional_split_and_counts_are_shared_with_the_dry_run():
    ds = _FullStub()
    sp = functional_split(ds, ds.all_ids(), "T", BY_TASK, [f"K{i}" for i in range(1, 7)], 4)
    assert sp["split"]["search"] == ["T"] and [x["task"] for x in sp["control_candidates"]][:3] == ["C1", "C3", "C2"]
    with pytest.raises(ValueError):
        functional_split(ds, ["C1"], "T", BY_TASK, [], 3)
    cfg = {"rounds": 2, "max_candidates": 2, "k_search": 4, "k_ab": 3, "k_final": 5, "fixer_attempts": 2,
           "full_method": FM}
    c = functional_counts(cfg, n_cal=6, n_ctrl_cand=4)
    w = c["worst"]["agent_runs"]
    assert w["A/B (variants + controls, both arms)"] == 4 * 2 * (3 + 3) * 3
    assert w["control qualification (H0, k_base)"] == 12 and w["final (H0 vs H-PD on the task)"] == 10


# ---- config, CLI and the $0 plan of the functional run ----------------------------------------------
REPO = Path(__file__).resolve().parents[1]


def test_functional_split_refuses_control_candidates_other_than_the_registered_ones():
    ds = _FullStub()
    cal = [f"K{i}" for i in range(1, 7)]
    got = [x["task"] for x in functional_split(ds, ds.all_ids(), "T", BY_TASK, cal, 3)["control_candidates"]]
    assert functional_split(ds, ds.all_ids(), "T", BY_TASK, cal, 3, got)["control_candidates"]
    with pytest.raises(ValueError, match="not the registered"):
        functional_split(ds, ds.all_ids(), "T", BY_TASK, cal, 3, list(reversed(got)))


def test_functional_split_refuses_a_registered_calibration_task_it_cannot_run():
    ds = _FullStub()
    cal = [f"K{i}" for i in range(1, 7)]
    with pytest.raises(ValueError, match="not oracle-valid"):
        functional_split(ds, [t for t in ds.all_ids() if t != "K3"], "T", BY_TASK, cal, 3)
    with pytest.raises(ValueError, match="also a registered calibration task"):
        functional_split(ds, ds.all_ids(), "T", BY_TASK, cal + ["T"], 3)


def test_plan_without_features_names_every_calibration_problem(tmp_path, monkeypatch, capsys):
    """No upstream clone: the plan still refuses a bad calibration list and names both causes."""
    import argparse

    from pdrl_loop import plan_full

    monkeypatch.setenv("EXT_BENCH_ROOT", str(tmp_path / "nothing"))
    cfg = {"rounds": 2, "max_candidates": 2, "k_search": 4, "k_ab": 3, "k_final": 5, "cap_usd": 500,
           "prior_h0": {"by_task": {}},
           "full_method": {"task": "vlm040", "calibration": {"tasks": ["vlm040", "nope1"]}}}
    with pytest.raises(plan_full.PlanRefused) as ei:
        plan_full.functional_plan(argparse.Namespace(adapter="ext:sganalog"), cfg, None, ["vlm040"],
                                  {"source": "test"}, lo=0.1, hi=0.2, call=0.5)
    assert "not oracle-valid here: ['nope1']" in str(ei.value) and "includes the functional task" in str(ei.value)


def test_functional_plan_refuses_when_the_drawn_controls_are_not_the_registered_ones(tmp_path, monkeypatch):
    import argparse

    from pdrl_loop import plan_full

    ds = _FullStub()
    cfg = {"rounds": 2, "max_candidates": 2, "k_search": 4, "k_ab": 3, "k_final": 5, "fixer_attempts": 2,
           "cap_usd": 500, "prior_h0": {"by_task": BY_TASK},
           "full_method": {**FM, "task": "T", "controls": {**(FM.get("controls") or {}), "n_candidates": 3,
                                                           "expect_candidates": ["X1", "X2", "X3"]}}}
    a = argparse.Namespace(adapter="ext:stub")
    with pytest.raises(plan_full.PlanRefused, match="not the registered"):
        plan_full.functional_plan(a, cfg, ds, ds.all_ids(), {"source": "test"}, lo=0.1, hi=0.2, call=0.5)


def test_cli_refuses_a_functional_split_without_the_full_method(tmp_path, capsys):
    from pdrl_loop import cli

    rc = cli.main(["run", "--adapter", "ext:sganalog", "--split-mode", "functional", "--cap-usd", "1",
                   "--dry-run", "--runs-root", str(tmp_path)])
    assert rc == 2 and "needs --full-method" in capsys.readouterr().err
    rc = cli.main(["run", "--adapter", "tb", "--full-method", '{"task": "x"}', "--no-search-from-h0-fails",
                   "--cap-usd", "1",
                   "--dry-run", "--runs-root", str(tmp_path)])
    assert rc == 2 and "ext:<benchmark>" in capsys.readouterr().err


def test_core_jury_file_records_seat_health(tmp_path):
    from pdrl_loop.tests.selftest_v2 import _StubDS

    out = tmp_path / "run"
    lp = Loop(_StubDS(fail_tasks=[f"t{i}" for i in range(1, 9)]), _cfg(out))
    lp.run()
    j = json.loads((out / "jury.json").read_text())
    assert set(j["seat_health"]) == {"claude", "gpt", "kimi"}
    assert lp.fm is None  # no full_method: the core loop, unchanged


def test_guard_refusals_in_full_method_calls_stop_cleanly():
    from pdrl_loop.cost import FloorReached, OverspendStop
    from pdrl_loop.loop import BudgetStop, Halt

    lp = Loop.__new__(Loop)
    with pytest.raises(BudgetStop):
        lp._guard_raise("staging x", FloorReached("reserve"))
    with pytest.raises(Halt):
        lp._guard_raise("staging x", OverspendStop("over"))
    lp._guard_raise("staging x", ValueError("not a guard refusal"))  # left to the caller


def test_cli_refuses_a_non_findings_jury_in_the_full_method(tmp_path, capsys):
    from pdrl_loop import cli

    rc = cli.main(["run", "--adapter", "ext:sganalog", "--full-method", '{"task": "x", "jury_mode": "category"}',
                   "--no-search-from-h0-fails", "--cap-usd", "1", "--dry-run", "--runs-root", str(tmp_path)])
    assert rc == 2 and "only 'findings'" in capsys.readouterr().err


def test_synth_guard_refusal_is_a_budget_stop_not_a_crash(tmp_path):
    from pdrl_loop.cost import FloorReached

    class _FloorDS(_FullStub):
        def materialize_variant(self, *a, **k):
            raise AssertionError("never reached")

    lp, _res, _ds, out = None, None, None, tmp_path / "run"
    cfg = _cfg(out, split_mode="functional", search_from_h0_fails=False, k_search=2, k_ab=3, k_final=2,
               rounds=1, max_candidates=1, fixer_attempts=3, n_boot=200, prior_h0={"by_task": BY_TASK},
               full_method=json.loads(json.dumps(FM)))
    lp = Loop(_FloorDS(), cfg)
    real = lp.llm.call

    def call(role, *a, **k):
        if role.startswith("synth-"):
            raise FloorReached("final-stage reserve")
        return real(role, *a, **k)

    lp.llm.call = call
    res = lp.run()
    assert res["status"] == "complete" and res.get("budget_stop", {}).get("stage") == "jury"


def test_cli_refuses_full_method_with_an_h0_screened_search(tmp_path, capsys):
    from pdrl_loop import cli

    rc = cli.main(["run", "--adapter", "ext:sganalog", "--full-method", '{"task": "x"}',
                   "--search-from-h0-fails", "--cap-usd", "1", "--dry-run", "--runs-root", str(tmp_path)])
    assert rc == 2 and "search_from_h0_fails" in capsys.readouterr().err


def test_core_sganalog_results_gain_no_per_kind_block(tmp_path):
    """Without full_method an SGAnalog run's results are what they were (the pinned record)."""
    from pdrl_loop.tests.selftest_v2 import _StubDS

    class _Sg(_StubDS):
        name = "ext:sganalog"

    out = tmp_path / "run"
    Loop(_Sg(fail_tasks=["t1"]), _cfg(out)).run()
    fr = json.loads((out / "final_results.json").read_text())
    assert "final_by_kind" not in fr and "full_method" not in fr
    assert "Full method" not in (out / "results.md").read_text()
