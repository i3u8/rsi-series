"""$0 offline checks for the PR #7716 follow-ups: the jury gate (no 2-of-3 agreement -> no fix,
no A/B, H-PD = incumbent), the headroom section summarize writes, the widened CVDP candidate
slice, and the short dataset label for a pinned dataset ref. No dataset, no model, no network."""

from __future__ import annotations

import json

from pdrl_loop.jury import agree
from pdrl_loop.llm import FakeLLM
from pdrl_loop.loop import Loop
from pdrl_loop.results import summarize, summary_md, write_summary
from pdrl_loop.tests.selftest_v2 import _cfg, _StubDS
from pdrl_loop.tracking import Tracker
from pdrl_loop.util import read_jsonl

#: every stub task fails, so the search runs have failures for the jury to read (a search
#: split with no failure skips the jury: test_review_round2.py)
ALL_FAIL = [f"t{i}" for i in range(1, 10)]

PIN = "tb:terminal-bench/terminal-bench-2-1@sha256:" + "7d" * 32


def _judges_disagree(fixer_calls: list):
    """Three judges, three different finding classes: no 2-of-3 agreement."""
    cats = {
        "judge-claude": "spec-misread",
        "judge-gpt": "tool-misuse",
        "judge-kimi": "premature-stop",
    }

    def reply(role, prompt):
        if role == "fixer":
            fixer_calls.append(role)
            return json.dumps(
                {
                    "file": "skills/x.md",
                    "new_content": "Check your work before finishing.\n",
                    "rationale": "r",
                    "unit_test": {"file": "RENDERED", "must_contain": ["Check your"]},
                }
            )
        return json.dumps(
            {
                "findings": [
                    {
                        "category": cats[role],
                        "summary": "s",
                        "evidence": "run 1",
                        "general_fix": "g",
                    }
                ]
            }
        )

    return reply


# ---- 1) jury gate ------------------------------------------------------------------------
def test_no_jury_consensus_skips_fix_and_ab(tmp_path):
    out = tmp_path / "run"
    tr = Tracker(out, "stub-1-abcdef0", echo_markers=False)
    lp = Loop(_StubDS(fail_tasks=ALL_FAIL), _cfg(out), tracker=tr)
    fixer_calls: list = []
    lp.llm = FakeLLM(lp.guard, _judges_disagree(fixer_calls), tracker=tr)
    res = lp.run()
    assert res["status"] == "complete"

    jury = json.loads((out / "jury.json").read_text())
    assert (
        jury["agreement"]["top"] is None and not jury["agreement"]["agreed_categories"]
    )
    # no fixer call, no candidate, no A/B run
    assert fixer_calls == []
    fix = json.loads((out / "fix.json").read_text())
    assert fix["skipped"] == "no_consensus" and fix["candidate"] is None
    assert not (out / "harness" / "H1").exists()
    runs = read_jsonl(out / "runs.jsonl")
    assert not [r for r in runs if r["stage"] in ("dispose", "protect")]
    ab = json.loads((out / "ab_report.json").read_text())
    assert ab["decision"]["accept"] is False
    assert "no 2-of-3 jury agreement" in ab["decision"]["reason"]
    # H-PD stays the incumbent (= H0): both final arms ran the same harness
    assert lp.state["incumbent"] == lp.state["H0"] and not lp.state.get("accepted")
    fin = [r for r in runs if r["stage"] == "final"]
    assert fin and len({r["harness_sha"] for r in fin}) == 1
    assert res["results"]["arms"]["H-PD_is_H0"] is True
    # a clear event for the skip
    ev = read_jsonl(out / "events.jsonl")
    skip = [
        e
        for e in ev
        if e.get("stage") == "fix" and e.get("status") == "skipped_no_consensus"
    ]
    assert len(skip) == 1 and skip[0]["reason"]
    ab_ev = [e for e in ev if e.get("stage") == "ab" and e.get("phase") == "end"]
    assert ab_ev and ab_ev[0]["status"] == "skipped"
    assert ab_ev[0]["reason"] == "no consensus"


def test_jury_consensus_still_runs_fix_and_ab(tmp_path):
    """Control: the default fake judges agree 2-of-3, so the fixer runs and the A/B happens."""
    out = tmp_path / "run"
    lp = Loop(_StubDS(fail_tasks=ALL_FAIL), _cfg(out))
    res = lp.run()
    assert res["status"] == "complete"
    assert json.loads((out / "jury.json").read_text())["agreement"]["top"]
    assert json.loads((out / "fix.json").read_text())["candidate"]
    assert [r for r in read_jsonl(out / "runs.jsonl") if r["stage"] == "dispose"]


def test_one_judge_alone_is_not_consensus():
    v = {
        "claude": {"findings": [{"category": "spec-misread"}], "error": None},
        "gpt": {"findings": [], "error": None},
        "kimi": {"findings": [], "error": "HTTPError"},
    }
    assert agree(v)["top"] is None


# ---- 2) + 4) summarize: headroom section, short dataset label ------------------------------
class _PinnedStub(_StubDS):
    name = PIN


def _store(tmp_path):
    store = tmp_path / "store"
    tr = Tracker(store / "stub-1-abcdef0", "stub-1-abcdef0", echo_markers=False)
    Loop(_StubDS(), _cfg(store / "stub-1-abcdef0"), tracker=tr).run()
    tr = Tracker(store / "tbstub-1-abcdef0", "tbstub-1-abcdef0", echo_markers=False)
    Loop(_PinnedStub(), _cfg(store / "tbstub-1-abcdef0"), tracker=tr).run()
    return store


def test_summarize_writes_headroom_section(tmp_path):
    store = _store(tmp_path)
    s = summarize(store, include_fake=True)
    paths = write_summary(s, tmp_path / "out" / "cmp.md")
    md = (tmp_path / "out" / "cmp.md").read_text()
    js = json.loads((tmp_path / "out" / "cmp.json").read_text())
    assert len(paths) == 2
    assert "## Headroom (can this smoke show a gain at all?)" in md
    assert "| dataset | run | H0 on search | H0 on test | H-PD on test | note |" in md
    rows = js["headroom"]["rows"]
    assert {r["run_id"] for r in rows} == {"stub-1-abcdef0", "tbstub-1-abcdef0"}
    r = next(x for x in rows if x["run_id"] == "stub-1-abcdef0")
    # stub: every run passes -> H0 100% on search and test, so no headroom
    assert r["h0_search_n"] >= 1 and r["h0_search_pct"] == 100.0
    assert r["h0_test_pct"] == 100.0 and r["hpd_test_pct"] == 100.0
    assert r["headroom"] == "none" and r["note"].startswith("No headroom")
    assert f"| ext:stub | stub-1-abcdef0 | 100.0% ({r['h0_search_passed']}/" in md


def test_headroom_flags_search_only_and_test_headroom(tmp_path):
    store = tmp_path / "store"
    probe = Loop(_StubDS(), _cfg(tmp_path / "probe"))
    probe.stage_split()
    cand = probe.state["search_candidates"][0]
    test = probe.state["split"]["test"][0]
    # A: H0 fails a search candidate only; B: H0 fails the test task (H-PD = H0 too).
    # Distinct dataset names, so summarize keeps one row each.
    for rid, fails, name in (
        ("a-1-abcdef0", [cand], "ext:stub-a"),
        ("b-1-abcdef0", [test], "ext:stub-b"),
    ):
        ds = _StubDS(fail_tasks=fails)
        ds.name = name
        tr = Tracker(store / rid, rid, echo_markers=False)
        assert Loop(ds, _cfg(store / rid), tracker=tr).run()["status"] == "complete"
    rows = {
        r["run_id"]: r for r in summarize(store, include_fake=True)["headroom"]["rows"]
    }
    assert set(rows) == {"a-1-abcdef0", "b-1-abcdef0"}
    a, b = rows["a-1-abcdef0"], rows["b-1-abcdef0"]
    assert a["headroom"] == "search_only" and a["h0_search_pct"] == 0.0
    assert a["h0_test_pct"] == 100.0 and a["note"].startswith("Headroom on search only")
    assert b["headroom"] == "test" and b["h0_test_pct"] == 0.0
    assert b["note"].startswith("Headroom on test")


def test_pinned_dataset_short_label_and_footnote(tmp_path):
    from pdrl_loop.results import dataset_label

    assert dataset_label(PIN) == ("tb:terminal-bench-2-1", PIN)
    assert dataset_label("ext:cvdp") == ("ext:cvdp", None)
    store = _store(tmp_path)
    s = summarize(store, include_fake=True)
    md = summary_md(s)
    table = md.split("## ")[0]
    rows = [ln for ln in table.splitlines() if ln.startswith("| tb:")]
    assert rows and rows[0].startswith("| tb:terminal-bench-2-1 [^1] (FAKE model) |")
    assert "@sha256" not in "\n".join(rows)
    assert f"[^1]: dataset pin `{PIN}`" in md
    assert "Run ids:" in md and "tb:terminal-bench-2-1 = tbstub-1-abcdef0" in md
    row = next(r for r in s["rows"] if r["run_id"] == "tbstub-1-abcdef0")
    assert row["dataset"] == PIN and row["dataset_pin"] == PIN
    assert row["dataset_label"] == "tb:terminal-bench-2-1"
    hr = next(r for r in s["headroom"]["rows"] if r["run_id"] == "tbstub-1-abcdef0")
    assert hr["dataset_label"] == "tb:terminal-bench-2-1" and hr["dataset_pin"] == PIN
    assert "| tb:terminal-bench-2-1 | tbstub-1-abcdef0 |" in md



