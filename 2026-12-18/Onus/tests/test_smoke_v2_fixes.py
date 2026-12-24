"""$0 offline checks for the smoke v2 follow-up fixes: resume reuses finished runs (never re-runs
or overwrites one), final-stage budget from the expected run cost, cap history and seeded runs in
the manifest, per-adapter config values, thinking tokens per arm, the rebuild-results CLI, the
SGAnalog grading concurrency and reference-cache rule. No dataset, no model, no network."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from pdrl_loop import cli
from pdrl_loop.adapters import save_transcripts
from pdrl_loop.cost import CapExceeded, CostGuard
from pdrl_loop.loop import Loop
from pdrl_loop.results import (
    backfill_thinking,
    run_md,
    unique_runs,
    verify_run,
)
from pdrl_loop.tests.selftest_v2 import _cfg, _StubDS
from pdrl_loop.tracking import Tracker
from pdrl_loop.util import read_jsonl


class _PaidStub(_StubDS):
    """A stub dataset whose runner behaves like a paid one: it reserves through the cost guard
    (cost.run_budget, as the ext and TB runners do), costs $0.10 per run and logs every call."""

    def __init__(self, calls: list, *, cost: float = 0.1, expected: bool = True):
        super().__init__()
        self.calls, self.cost, self.expected = calls, cost, expected

    def runner(self, *, fake, out, guard, cfg):
        ds = self
        h0_seen: list = []

        class R:
            def run(self, ref, harness, *, stage, arm, rep):
                # The search runs fail (the last screened candidate in screen mode, every
                # later-round search run), so each jury has a failure to read; a search with
                # no failure skips the jury and the fixer.
                if stage == "h0" and ref not in h0_seen:
                    h0_seen.append(ref)
                fails = stage.startswith("search_r") or (
                    stage == "h0"
                    and (
                        not cfg.get("search_from_h0_fails")
                        or h0_seen.index(ref) + 1 >= int(cfg.get("n_screen") or 1)
                    )
                )
                exp = getattr(self, "final_run_budget_usd", None)
                budget = guard.run_budget(
                    cfg["run_ceiling_usd"], exp if stage == "final" else None
                )
                res = guard.reserve(f"agent:{stage}:{arm}:{ref}:r{rep}", budget)
                guard.settle(res, ds.cost)
                ds.calls.append((stage, arm, ref, rep))
                rec = {
                    "stage": stage,
                    "arm": arm,
                    "harness": harness.name,
                    "harness_sha": harness.sha,
                    "task": ref,
                    "rep": rep,
                    "passed": not fails,
                    "score": None,
                    "grade_error": None,
                    "cost_usd": ds.cost,
                    "cost_metered": True,
                    "run_budget_usd": round(budget, 6),
                    "tokens": {"input": 1, "output": 2, "thinking": None},
                    "wall_s": 0.0,
                    "route": "fake",
                    "model": "fake",
                    "effort": None,
                    "error": None,
                    "grade_detail": {"log": f"{stage}{arm}{ref}{rep}"},
                }
                return save_transcripts(out, rec, [json.dumps({"type": "result"})])

        r = R()
        if self.expected:
            r.final_run_budget_usd = None
        return r


def _paid_cfg(out: Path, cap: float, **kw):
    return _cfg(out, cap_usd=cap, run_ceiling_usd=0.3, k_final=2, **kw)


# ---- 3) resume ----------------------------------------------------------------------------
def test_resume_reuses_finished_runs_and_keeps_k(tmp_path):
    calls: list = []
    out = tmp_path / "run"
    # 4 h0 screens + 2 A/B runs = $0.60; the final needs 4 runs. Full-ceiling reservations
    # ($0.30) under a $1.05 cap allow 2 of them, then the cap halts the final part way.
    tr = Tracker(out, "stub-1-abcdef0", echo_markers=False)
    r1 = Loop(_PaidStub(calls, expected=False), _paid_cfg(out, 1.05), tracker=tr).run()
    assert r1["status"] == "halted" and "cost cap" in r1["halted"]
    n_final_1 = sum(1 for c in calls if c[0] == "final")
    assert n_final_1 == 2
    first = {r["run_id"]: r for r in read_jsonl(out / "runs.jsonl")}
    grader_before = {
        p.name: p.read_text() for p in (out / "grader").glob("final__*.json")
    }

    tr2 = Tracker(out, "stub-1-abcdef0", echo_markers=False)
    r2 = Loop(_PaidStub(calls, expected=False), _paid_cfg(out, 2.0), tracker=tr2).run()
    assert r2["status"] == "complete"
    # nothing ran twice; the final ran its 2 missing runs only
    assert len(calls) == len(set(calls))
    assert sum(1 for c in calls if c[0] == "final") == 4
    runs = read_jsonl(out / "runs.jsonl")
    assert len(runs) == len({r["run_id"] for r in runs})
    for rid, rec in first.items():  # finished runs are untouched
        assert next(r for r in runs if r["run_id"] == rid) == rec
    for name, text in grader_before.items():
        assert (out / "grader" / name).read_text() == text
    fin = r2["results"]
    assert fin["k"] == [2, 2] or fin["k"] == 2
    ev = read_jsonl(out / "events.jsonl")
    reuse = [e for e in ev if e.get("phase") == "reuse"]
    assert len(reuse) == 2 and all(e["run_id"] == "stub-1-abcdef0" for e in reuse)
    assert {e["agent_run_id"] for e in reuse} <= set(first)
    ok, why, _ = verify_run(out)
    assert not any("repeated" in w or "incomplete" in w for w in why), why


# ---- 4) cost guard ------------------------------------------------------------------------
def test_run_budget_never_shrinks_with_the_cap(tmp_path):
    g = CostGuard(1.0, tmp_path / "ledger.jsonl")
    assert g.run_budget(0.3) == 0.3  # the full ceiling
    g.settle(g.reserve("a", 0.9), 0.9)
    # independent review 2026-11-07: the old rule handed a later run "what is left" (here
    # $0.10) as its ceiling, so the final's later runs (one arm more than the other) got less
    assert g.run_budget(0.3) == 0.3 and g.run_budget(0.3, 0.2) == 0.2
    with pytest.raises(CapExceeded):  # refused, never shrunk
        g.reserve("b", g.run_budget(0.3, 0.2))


def test_final_stage_runs_at_one_fixed_ceiling_or_not_at_all(tmp_path):
    # 6 search runs x $0.10 leave $0.40 under a $1.00 cap for 4 final runs.
    # (a) fixed final ceiling = run ceiling $0.30: 4 x $0.30 = $1.20 > $0.40, so the final is
    #     a budget stop up front: no final run (the old rule ran 2 at $0.30 + 2 at $0.10).
    calls: list = []
    tr = Tracker(tmp_path / "a", "stub-2-abcdef0", echo_markers=False)
    lp = Loop(_PaidStub(calls), _paid_cfg(tmp_path / "a", 1.0), tracker=tr)
    res = lp.run()
    assert res["status"] == "partial" and "final" not in res["stages_done"]
    assert not [r for r in res["runs"] if r["stage"] == "final"]
    assert "fixed $0.3000 ceiling" in lp.state["final_budget_stop"]["reason"]
    # (b) final_reserve_run_usd $0.10 = the fixed final ceiling, kept back from the start:
    #     every final run of BOTH arms gets exactly $0.10
    calls2: list = []
    tr = Tracker(tmp_path / "b", "stub-2-abcdef0", echo_markers=False)
    cfg = _paid_cfg(tmp_path / "b", 1.0, final_reserve_run_usd=0.1)
    lp = Loop(_PaidStub(calls2), cfg, tracker=tr)
    res = lp.run()
    assert res["status"] == "complete", res["halted"]
    assert lp.guard.spent <= 1.0 + 1e-9
    fin = [r for r in res["runs"] if r["stage"] == "final"]
    assert len(fin) == 4 and {r["run_budget_usd"] for r in fin} == {0.1}
    assert {r["arm"] for r in fin} == {"H0", "current"}
    ev = [
        e
        for e in read_jsonl(tmp_path / "b/events.jsonl")
        if e.get("stage") == "final" and e.get("phase") == "budget"
    ]
    assert ev and ev[0]["final_run_budget_usd"] == 0.1 and ev[0]["status"] == "ok"


def test_config_run_ceiling_per_adapter_and_cap_notes():
    p = cli.build_parser()
    a = p.parse_args(
        ["run", "--adapter", "ext:x", "--cap-usd", "1", "--config", "smoke_v2"]
    )
    valid = set(vars(a)) - {"cmd", "config"}
    assert (
        cli.load_config("smoke_v2", valid, adapter="ext:analogcoder")["run_ceiling_usd"]
        == 0.75
    )
    assert cli.per_adapter("k", {"ext": 1, "ext:cvdp": 2}, "ext:cvdp") == 2
    with pytest.raises(SystemExit):
        cli.per_adapter("k", {"ext": 1}, "tb")
    raw = json.loads((cli.CONFIG_DIR / "smoke_v2.json").read_text())
    assert "cap" in raw["_cap_sizing"]["ext:analogcoder"]
    # main() resolves the per-adapter value before parsing the run options
    b = p.parse_args(["run", "--adapter", "tb", "--cap-usd", "1"])
    assert b.run_ceiling_usd == 3.0


def test_cap_history_records_every_change():
    m: dict = {}
    m.update(cli.cap_record(m, event="start", cap=17.0, ceiling=1.75, argv=["a"]))
    m["cap_usd"] = 17.0
    m.update(cli.cap_record(m, event="resume", cap=17.5, ceiling=1.75, argv=["b"]))
    m["cap_usd"] = 17.5
    assert m["cap_usd_original"] == 17.0
    assert [h["cap_usd"] for h in m["cap_history"]] == [17.0, 17.5]
    assert m["cap_history"][1]["cap_changed_from"] == 17.0 and m["cap_changes"] == 1
    assert [x["argv"] for x in m["argv_history"]] == [["a"], ["b"]]
    # a manifest written before cap_history existed keeps its first cap as the original
    old = {"cap_usd": 5.0, "start_utc": "t0"}
    rec = cli.cap_record(old, event="resume", cap=6.3, ceiling=0.75, argv=[])
    assert rec["cap_usd_original"] == 5.0
    assert rec["cap_history"][-1]["cap_changed_from"] == 5.0


def test_seed_from_halted_run_reuses_its_runs(tmp_path):
    calls: list = []
    src = tmp_path / "halted"
    tr = Tracker(src, "stub-5-abcdef0", echo_markers=False)
    tr.update_manifest(cap_usd=1.05, cap_usd_original=1.05)
    Loop(_PaidStub(calls, expected=False), _paid_cfg(src, 1.05), tracker=tr).run()
    n_before = len(calls)
    dst = tmp_path / "seeded"
    seeded = cli.seed_run_dir(src, dst)
    assert seeded["run_id"] == "stub-5-abcdef0" and seeded["cap_usd_original"] == 1.05
    assert seeded["spent_usd"] == pytest.approx(0.8)
    assert not (dst / "manifest.json").exists()
    state = json.loads((dst / "state.json").read_text())
    assert str(src) not in json.dumps(state) and str(dst) in state["H0"]
    tr2 = Tracker(dst, "stub-6-abcdef0", echo_markers=False)
    res = Loop(_PaidStub(calls, expected=False), _paid_cfg(dst, 2.0), tracker=tr2).run()
    assert res["status"] == "complete"
    assert len(calls) - n_before == 2 and len(calls) == len(set(calls))
    with pytest.raises(SystemExit):
        cli.seed_run_dir(src, dst)  # never over an existing run


# ---- 5) thinking tokens + rebuild-results -------------------------------------------------
def _msg_row(rid, mid, thinking):
    return {
        "kind": "agent_msg",
        "run_id_short": rid,
        "message_id": mid,
        "thinking_tokens": thinking,
        "output_tokens": thinking + 1,
        "is_total": False,
    }


def test_backfill_thinking_and_unique_runs(tmp_path):
    calls = tmp_path / "calls.jsonl"
    rows = [_msg_row("r1", "m1", 7), _msg_row("r1", "m1", 7), _msg_row("r1", "m2", 3)]
    calls.write_text("\n".join(json.dumps(r) for r in rows))
    runs = [
        {"run_id": "r1", "tokens": {"thinking": None}},
        {"run_id": "r2", "tokens": {"thinking": 5}},
        {"run_id": "r1", "tokens": {"thinking": None}, "dup": True},
    ]
    out = unique_runs(backfill_thinking(runs, calls))
    assert [r["run_id"] for r in out] == ["r1", "r2"] and "dup" not in out[0]
    assert out[0]["tokens"]["thinking"] == 10 and out[1]["tokens"]["thinking"] == 5
    # a run id written twice (old resume): each record gets its own message group, in order
    run_row = {"kind": "agent_run", "run_id_short": "r1", "is_total": True}
    rows = [_msg_row("r1", "a", 4), run_row, _msg_row("r1", "b", 9), run_row]
    calls.write_text("\n".join(json.dumps(r) for r in rows))
    twice = [{"run_id": "r1", "tokens": {"thinking": None}} for _ in range(2)]
    got = backfill_thinking(twice, calls)
    assert [r["tokens"]["thinking"] for r in got] == [4, 9]
    assert unique_runs(got)[0]["tokens"]["thinking"] == 4


def test_rebuild_results_fills_thinking_without_model_calls(tmp_path, capsys):
    calls: list = []
    out = tmp_path / "run"
    tr = Tracker(out, "stub-3-abcdef0", echo_markers=False)
    Loop(_PaidStub(calls, expected=False), _paid_cfg(out, 5.0), tracker=tr).run()
    n_calls = len(calls)
    # an older run: runs.jsonl without thinking, calls.jsonl with the per-message rows
    runs = read_jsonl(out / "runs.jsonl")
    with open(out / "calls.jsonl", "a") as f:
        for r in runs:
            f.write(json.dumps(_msg_row(r["run_id"], f"m-{r['run_id']}", 11)) + "\n")
    before = {
        p: (out / p).read_bytes() for p in ("runs.jsonl", "calls.jsonl", "ledger.jsonl")
    }
    assert (
        json.loads((out / "final_results.json").read_text())["cost_by_arm"]["H0"][
            "tokens"
        ]["thinking"]
        == 0
    )
    rc = cli.main(["rebuild-results", "--run", str(out)])
    assert rc == 0 and len(calls) == n_calls  # no agent run, no model call
    rec = json.loads(capsys.readouterr().out)
    assert rec["model_calls"] == 0 and rec["thinking_backfilled"] == len(runs)
    fin = json.loads((out / "final_results.json").read_text())
    assert fin["cost_by_arm"]["H0"]["tokens"]["thinking"] == 22  # 2 runs x 11
    assert fin["cost_by_arm"]["H-PD"]["tokens"]["thinking"] == 22
    assert "| 22 |" in (out / "results.md").read_text()
    res = json.loads((out / "results.json").read_text())
    assert res["results"]["cost_by_arm"]["H0"]["tokens"]["thinking"] == 22
    assert res["rebuilds"][-1]["by"] == "pdrl_loop rebuild-results"
    assert json.loads((out / "manifest.json").read_text())["rebuilds"]
    ev = [
        e for e in read_jsonl(out / "events.jsonl") if e["stage"] == "rebuild_results"
    ]
    assert ev and ev[-1]["status"] == "ok"
    for p, b in before.items():  # the raw logs are never rewritten
        assert (out / p).read_bytes() == b
    assert cli.main(["rebuild-results", "--run", str(tmp_path / "nope")]) == 2


def test_results_md_notes_identical_harness_and_thinking():
    res = {
        "dataset": "ext:x",
        "final": {},
        "arms": {"H-PD_is_H0": True},
        "cost_by_arm": {
            "H0": {"n_runs": 1, "cost_usd": 0.1, "tokens": {"thinking": 4}}
        },
        "duplicate_run_ids": ["a"],
        "cost_usd_run_total": 0.1,
    }
    md = run_md(res, "x-1-abcdef0")
    assert "run-to-run noise" in md and "thinking (part of output)" in md
    assert "repeats 1 run id" in md


def test_verify_run_flags_repeated_final_runs(tmp_path):
    calls: list = []
    out = tmp_path / "run"
    tr = Tracker(out, "stub-4-abcdef0", echo_markers=False)
    Loop(_PaidStub(calls, expected=False), _paid_cfg(out, 5.0), tracker=tr).run()
    rows = read_jsonl(out / "runs.jsonl")
    dup = next(r for r in rows if r["stage"] == "final")
    with open(out / "runs.jsonl", "a") as f:  # what the old resume did
        f.write(json.dumps(dup) + "\n")
    ok, why, _ = verify_run(out)
    assert not ok and any("repeated" in w for w in why)


# ---- 2) SGAnalog grading ------------------------------------------------------------------
