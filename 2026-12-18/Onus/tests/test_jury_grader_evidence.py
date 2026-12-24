"""$0 checks of the jury's grader evidence (pdrl_loop.evidence, full method default on): the
SGAnalog diagnosis, the evidence in calibration / mining / confirm prompts, cause-agreement
calibration, the finding scrub, and the functional config + prereg amendment. No model, no
network. Motivation: run sganalog-15-3faf476, where every seat failed calibration on transcripts
alone because a wrong connection is invisible there."""

from __future__ import annotations

import json
from pathlib import Path

import pytest
from test_full_method import BY_TASK, FM, _FullStub

from pdrl_loop import calibration, evidence, findings
from pdrl_loop.loop import Loop
from pdrl_loop.tests.selftest_v2 import _cfg

REPO = Path(__file__).resolve().parents[1]


# an inverter driving a second inverter; the answer wires the second gate to the input instead
# ---- 1. SGAnalog diagnosis -------------------------------------------------------------------------
def test_generic_evidence_and_default_on():
    assert evidence.generic({}) is None and evidence.generic(None) is None
    g = evidence.generic({"stage": "simulation", "execution_error_info": "x" * 3000, "upstream_metrics": {"a": 1}})
    assert "stage: simulation" in g and "last 1500 chars" in g and "upstream_metrics" not in g
    assert evidence.enabled({"full_method": {"task": "T"}}) is True
    assert evidence.enabled({"full_method": {"task": "T", "jury": {"grader_evidence": False}}}) is False
    assert evidence.enabled({}) is False  # the core loop (pinned configs) never changes

    class Boom:
        def grader_evidence(self, d):
            raise RuntimeError("x")

    assert "could not be rendered" in evidence.for_run(Boom(), {"grade_detail": {}})
    assert evidence.for_run(object(), {"grade_detail": {}, "grade_error": None}) == evidence.NONE


# ---- 2. prompts --------------------------------------------------------------------------------------
def test_calibration_prompt_carries_evidence_after_the_leak_check():
    views = ["[assistant] wrote it\nOUTCOME: fail", "[assistant] done\nOUTCOME: pass"]
    ev = ["Devices: reference 4, answer 5. GRADER-ONLY-SNIPPET-XYZ", "isomorphic: yes"]
    p = calibration.build_prompt(views, ["GRADER-ONLY-SNIPPET-XYZ"], ev)
    assert p.count(evidence.HEADER) == 2 and "GRADER-ONLY-SNIPPET-XYZ" in p
    assert "OUTCOME: (hidden)" in p and "OUTCOME: fail" not in p and '"cause"' in p
    # a grader snippet inside a TRANSCRIPT still fails closed
    with pytest.raises(RuntimeError, match="survived stripping"):
        calibration.build_prompt(["leak GRADER-ONLY-SNIPPET-XYZ"], ["GRADER-ONLY-SNIPPET-XYZ"], ["e"])
    with pytest.raises(ValueError):
        calibration.build_prompt(views, [], ["only one"])
    assert evidence.HEADER not in calibration.build_prompt(views, [])  # evidence off: as before


def test_mining_and_confirm_prompts_carry_evidence():
    views = [("fail", "[assistant] a"), ("pass", "[assistant] b"), ("fail", "[assistant] c")]
    ev = ["EVID-ONE wrong gate", "EVID-TWO fine", "EVID-THREE missing device"]
    p = findings.build_prompt("H", views, [], ev)
    assert all(e in p for e in ev) and "WHY" in p and "never copy the grader evidence" in p
    assert evidence.HEADER not in findings.build_prompt("H", views, [])
    cp = findings.confirm_prompt({"runs": [3], "category": "spec-misread"}, views, [], ev)
    assert "EVID-THREE" in cp and "EVID-ONE" not in cp and "=== run 3 (fail)" in cp


# ---- 3. cause-agreement calibration --------------------------------------------------------------------
LABELS = [False, False, False, False, True, True, True, True]


def test_cause_agreement_scores_and_floor():
    a = {1: "no-self-verification", 2: "spec-misread", 3: "no-self-verification", 4: "tool-misuse"}
    b = {1: "no-self-verification", 2: "spec-misread", 3: "premature-stop", 4: "other"}
    c = {1: "no-self-verification", 2: "spec-misread", 3: "no-self-verification", 4: "other"}
    s = calibration.score_causes(LABELS, {"claude": a, "gpt": b, "kimi": c}, {})
    assert s["claude"]["cause_agreement"] == 0.75 and s["claude"]["cause_ok"]
    assert s["gpt"]["cause_agreement"] == 0.5 and not s["gpt"]["cause_ok"]
    assert "cause agreement 0.50 < floor 0.6" in s["gpt"]["cause_reason"]
    assert s["kimi"]["cause_agreement"] == 0.75  # "other" never agrees, even with "other"
    assert 0 <= s["claude"]["cause_chance"] < 0.75 and s["claude"]["cause_kappa"] > 0
    # a seat that did not answer, and a lone seat with nobody to agree with
    s2 = calibration.score_causes(LABELS, {"claude": a, "gpt": None, "kimi": None}, {})
    assert s2["gpt"]["cause_ok"] is False and "no other answering seat" in s2["claude"]["cause_reason"]


def test_constant_labellers_agree_but_chance_level_is_reported():
    same = {i: "no-self-verification" for i in range(1, 5)}
    s = calibration.score_causes(LABELS, {"claude": same, "gpt": dict(same), "kimi": None}, {})
    assert s["claude"]["cause_agreement"] == 1.0 and s["claude"]["cause_chance"] == 1.0
    assert s["claude"]["cause_kappa"] is None  # chance-corrected value undefined: visible in the record


def test_calibrated_needs_evidence_reading_and_cause_agreement():
    out_ok = calibration.score(LABELS, {i: ("fail" if i <= 4 else "pass") for i in range(1, 9)}, {})
    out_bad = calibration.score(LABELS, {i: "pass" for i in range(1, 9)}, {})
    good = {"cause_ok": True, "cause_reason": None, "cause_agreement": 1.0}
    bad = {"cause_ok": False, "cause_reason": "cause agreement 0.25 < floor 0.6", "cause_agreement": 0.25}
    assert calibration.combine(out_ok, good)["calibrated"] is True
    assert calibration.combine(out_ok, bad)["calibrated"] is False
    r = calibration.combine(out_bad, good)
    assert r["calibrated"] is False and "catch rate" in r["reason"]
    assert calibration.combine(out_ok, None) == out_ok  # evidence off: the old rule


def test_parse_reply_reads_causes():
    v, c = calibration.parse_reply(json.dumps({"verdicts": [
        {"run": 1, "verdict": "fail", "cause": "spec-misread"},
        {"run": 2, "verdict": "fail", "cause": "made-up-class"},
        {"run": 3, "verdict": "pass", "cause": None},
        {"run": 4, "verdict": "pass", "cause": "spec-misread"}]}))  # a cause on a pass is dropped
    assert v == {1: "fail", 2: "fail", 3: "pass", 4: "pass"} and c == {1: "spec-misread", 2: "other"}
    assert calibration.parse_verdicts('{"verdicts": [{"run": 1, "verdict": "pass"}]}') == {1: "pass"}


# ---- 4. scrub ---------------------------------------------------------------------------------------
def test_findings_that_quote_the_evidence_are_scrubbed():
    ev = ["Reference connections no answer net reproduces:\n"
          "  - 1x net with [2x nfet_01v8 d/s, 1x pfet_01v8 gate]; closest answer net mid lacks [1x pfet_01v8 gate]"]
    verdicts = {"gpt": {"findings": [{"what_happened": "It wired [2x nfet_01v8 d/s, 1x pfet_01v8 gate] wrong.",
                                      "root_cause": "no check", "general_fix": "re-check every gate",
                                      "expected": "x"}]}}
    n = evidence.scrub_findings(verdicts, evidence.terms(ev))
    f = verdicts["gpt"]["findings"][0]
    assert n == 1 and "nfet_01v8 d/s" not in f["what_happened"] and evidence.SCRUB_MARK in f["what_happened"]
    assert f["general_fix"] == "re-check every gate"


# ---- 5. end to end (fake models) ----------------------------------------------------------------------
class _EvStub(_FullStub):
    def grader_evidence(self, detail):
        return "EVIDENCE-MARK: connection list differs"


def _run(tmp_path, fm):
    out = tmp_path / "run"
    cfg = _cfg(out, split_mode="functional", search_from_h0_fails=False, k_search=2, k_ab=3, k_final=2,
               rounds=1, max_candidates=1, fixer_attempts=3, n_boot=200, prior_h0={"by_task": BY_TASK},
               full_method=fm, profile="functional-v1")
    lp = Loop(_EvStub(), cfg)
    return lp, lp.run(), out


def test_full_method_jury_reads_grader_evidence_in_calibration_and_mining(tmp_path):
    lp, res, out = _run(tmp_path, json.loads(json.dumps(FM)))
    assert res["status"] == "complete", res.get("halted")
    cal = json.loads((out / "calibration.json").read_text())
    assert cal["grader_evidence"] is True and cal["floors"]["cause_floor"] == 0.6
    assert cal["counted"] == ["claude", "gpt", "kimi"]
    assert cal["seats"]["claude"]["cause_agreement"] == 1.0 and "rule_with_evidence" in cal
    cp = (out / "jury" / "calibration_prompt_batch0.txt").read_text()
    assert "EVIDENCE-MARK" in cp and evidence.HEADER in cp
    mp = (out / "jury" / "prompt.txt").read_text()
    assert "EVIDENCE-MARK" in mp and evidence.HEADER in mp
    j = json.loads((out / "jury.json").read_text())
    assert j["grader_evidence"] is True and j["evidence_lines_scrubbed"] == 0
    md = (out / "results.md").read_text()
    assert "cause agreement" in md and "evidence-reading check" in md
    # the evidence never reaches the fixer or the variant synthesis
    assert all("EVIDENCE-MARK" not in json.dumps(c) for c in lp.llm.calls
               if c["role"].startswith(("fixer", "synth-")))


def test_grader_evidence_off_keeps_the_transcript_only_jury(tmp_path):
    fm = json.loads(json.dumps(FM))
    fm["jury"] = {"grader_evidence": False}
    _, res, out = _run(tmp_path, fm)
    assert res["status"] == "complete"
    assert "EVIDENCE-MARK" not in (out / "jury" / "prompt.txt").read_text()
    cal = json.loads((out / "calibration.json").read_text())
    assert cal["grader_evidence"] is False and "cause_agreement" not in cal["seats"]["claude"]


# ---- 6. the functional config and its pre-registration amendment ------------------------------------
# ---- 7. review round 1 (Kimi) -------------------------------------------------------------------
def test_a_seat_earns_no_cause_agreement_on_a_failure_it_called_pass():
    reply = json.dumps({"verdicts": [{"run": i, "verdict": "pass", "cause": "spec-misread"} for i in range(1, 9)]})
    _, lazy = calibration.parse_reply(reply)
    other = {i: "spec-misread" for i in range(1, 5)}
    s = calibration.score_causes(LABELS, {"claude": lazy, "gpt": other}, {})
    assert s["claude"]["cause_agreed"] == 0 and not s["claude"]["cause_ok"]


def test_paraphrased_terminal_counts_are_scrubbed():
    verdicts = {"kimi": {"findings": [{"what_happened": "The answer net mid lacks 1x pfet_01v8 gate and "
                                                        "has 2 x nfet_01v8 d/s too many.",
                                       "root_cause": "skipped a per-net check", "expected": "", "general_fix": ""}]}}
    n = evidence.scrub_findings(verdicts, [])
    w = verdicts["kimi"]["findings"][0]["what_happened"]
    assert n == 2 and "pfet_01v8 gate" not in w and "nfet_01v8 d/s" not in w and "mid lacks" in w


def test_scrub_mark_never_makes_two_findings_the_same_issue():
    ev = ["Reference connections no answer net reproduces: [2x nfet_01v8 d/s, 1x pfet_01v8 gate]"]
    verdicts = {
        "claude": {"findings": [_f1("Copied [2x nfet_01v8 d/s, 1x pfet_01v8 gate] badly.", "tired")]},
        "gpt": {"findings": [_f1("Wrote [2x nfet_01v8 d/s, 1x pfet_01v8 gate] from memory.", "rushed")]},
    }
    evidence.scrub_findings(verdicts, evidence.terms(ev))
    a, b = verdicts["claude"]["findings"][0], verdicts["gpt"]["findings"][0]
    assert evidence.SCRUB_MARK in a["what_happened"] and evidence.SCRUB_MARK in b["what_happened"]
    assert findings.overlap(a, b) == 0.0
    ag = findings.agree_findings(verdicts, counted=None, min_overlap=0.1)
    assert ag["confirmed"] == []


def _f1(what, root):
    return {"runs": [1], "severity": "high", "category": "spec-misread", "what_happened": what,
            "expected": "", "root_cause": root, "general_fix": ""}


def test_quoting_judges_never_reach_synthesis_or_the_fixer(tmp_path, monkeypatch):
    real = findings.fake_reply

    def quoting(role, prompt):
        d = json.loads(real(role, prompt))
        for f in d["findings"]:
            f["what_happened"] += " EVIDENCE-MARK: connection list differs; it lacks 1x pfet_01v8 gate."
        return json.dumps(d)

    monkeypatch.setattr(findings, "fake_reply", quoting)
    lp, res, out = _run(tmp_path, json.loads(json.dumps(FM)))
    assert res["status"] == "complete", res.get("halted")
    j = json.loads((out / "jury.json").read_text())
    assert j["evidence_lines_scrubbed"] >= 6  # 3 seats x (evidence line + terminal count)
    for c in lp.llm.calls:
        if c["role"].startswith(("fixer", "synth-")):
            blob = json.dumps(c)
            assert "EVIDENCE-MARK" not in blob and "pfet_01v8 gate" not in blob
    assert any(c["role"].startswith("synth-") for c in lp.llm.calls)


def test_resume_refuses_a_calibration_recorded_under_another_protocol(tmp_path):
    from pdrl_loop.loop import Halt

    fm = json.loads(json.dumps(FM))
    fm["jury"] = {"grader_evidence": False}
    lp, res, out = _run(tmp_path, fm)
    assert res["status"] == "complete"
    assert "cause_floor" not in json.loads((out / "calibration.json").read_text())["floors"]
    lp.cfg["full_method"]["jury"] = {"grader_evidence": True}  # same run dir, evidence now on
    with pytest.raises(Halt, match="recorded calibration"):
        lp._calibrated_seats()
    lp.cfg["full_method"]["jury"] = {"grader_evidence": False}
    assert lp._calibrated_seats() == ["claude", "gpt", "kimi"]  # same protocol: reused


