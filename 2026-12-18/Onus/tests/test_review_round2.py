"""$0 offline checks for the round-2 independent review of the PD-RL loop (PR #7716):

1. infra failures are not task failures: classified, retried, then the (task, rep) pair is
   dropped from both arms and reported;
2. no jury call when the search runs have no failure; the pre-run headroom guard;
3. a protected split distinct from val, the tolerance as a non-inferiority margin, per-task
   deltas;
4. grader hash and a scoped dirty flag with the uncommitted diff archived;
5. benchmark-specific leak terms (AnalogCoder) and grader output redacted from the jury view;
6. an overspend beyond the reservation stops further launches;
7. the jury needs 2 agreeing of 3 seats and a quorum, with one retry;
8. the paired sign-flip permutation cross-check (A/A test included);
and the budget pre-check counting the per-call reserve. No dataset, no model, no network.
"""

from __future__ import annotations

import json
import random
import shutil
import subprocess
from pathlib import Path

import pytest

from pdrl_loop.adapters import jury_view, save_transcripts
from pdrl_loop.cost import CostGuard, OverspendStop
from pdrl_loop.infra import infra_reason, pair_runs
from pdrl_loop.jury import agree, fake_judge_reply
from pdrl_loop.leak import LeakTerms, add_module, add_text, check
from pdrl_loop.llm import FakeLLM
from pdrl_loop.loop import BudgetStop, Loop
from pdrl_loop.results import run_md, verify_run
from pdrl_loop.stats import criteria, decide, paired_final, sign_flip_test
from pdrl_loop.tests.selftest_v2 import _cfg, _StubDS
from pdrl_loop.tracking import Tracker, grader_hash, grader_record, repo_info
from pdrl_loop.transcript import REDACT_MARK, strip
from pdrl_loop.util import read_jsonl

ALL_FAIL = [f"t{i}" for i in range(1, 10)]


class _Scripted(_StubDS):
    """A stub whose runs can be scripted per slot: ``infra[(stage, arm, task, rep)]`` = how many
    attempts of that slot come back as infra errors (a grader error); ``raise_once`` = slots
    whose first attempt raises a pre-call runner error; ``flag`` = slots marked
    ``infra_error: true`` by the runner itself (the Aida+ runner contract)."""

    def __init__(self, fail_tasks=(), infra=None, raise_once=(), flag=()):
        super().__init__(fail_tasks=fail_tasks)
        self.infra = dict(infra or {})
        self.raise_once = set(raise_once)
        self.flag = set(flag)
        self.seen: dict = {}

    def runner(self, *, fake, out, guard, cfg):
        inner = super().runner(fake=fake, out=out, guard=guard, cfg=cfg)
        ds = self

        class R:
            def run(self, ref, harness, *, stage, arm, rep):
                key = (stage, arm, ref, rep)
                n = ds.seen.get(key, 0)
                ds.seen[key] = n + 1
                if key in ds.raise_once and n == 0:
                    err = RuntimeError("cage probe failed before the CLI started")
                    err.pdrl_no_model_call = True
                    raise err
                rec = inner.run(ref, harness, stage=stage, arm=arm, rep=rep)
                if n < ds.infra.get(key, 0):
                    rec["passed"] = False
                    rec["grade_error"] = "grader: RuntimeError: shim crashed"
                if key in ds.flag:
                    rec["passed"] = False
                    rec["infra_error"] = True
                    rec["infra_reason"] = "aida+ runner: backend unreachable"
                return rec

        return R()


def _probe_split(tmp_path, **kw) -> dict:
    lp = Loop(_StubDS(), _cfg(tmp_path / "probe", **kw))
    lp.stage_split()
    return lp.state["split"]


# ---- 1) infra failures ------------------------------------------------------------------------
def test_infra_reason_classification():
    assert infra_reason({"grade_error": "grader: OSError: x"}).startswith(
        "grader_error"
    )
    assert infra_reason({"grade_error": "no workspace copy"}) == "no_workspace_copy"
    assert infra_reason({"no_model_call": True, "error": "CLI exited 1"})
    assert infra_reason({"infra_error": True, "infra_reason": "aida+"}) == "aida+"
    # model-side failures stay failures
    assert infra_reason({"passed": False}) is None  # wrong answer
    assert (
        infra_reason({"timed_out": True, "no_model_call": False, "error": "t"}) is None
    )
    assert infra_reason({"ceiling_hit": True, "error": "budget"}) is None
    assert infra_reason({"no_model_call": True, "error": None}) is None


def test_pair_runs_drops_the_whole_pair_from_both_arms():
    recs = [
        {"stage": "final", "arm": "H0", "task": "a", "rep": 0, "passed": True},
        {
            "stage": "final",
            "arm": "current",
            "task": "a",
            "rep": 0,
            "passed": False,
            "grade_error": "grader: boom",
            "run_id": "x",
        },
        {"stage": "final", "arm": "H0", "task": "a", "rep": 1, "passed": False},
        {"stage": "final", "arm": "current", "task": "a", "rep": 1, "passed": True},
    ]
    pairs, ex = pair_runs(recs, "H0", "current")
    assert pairs == {"a": ([0], [1])}
    assert len(ex) == 1 and ex[0]["rep"] == 0 and "current" in ex[0]["reasons"]
    # a retry that succeeded supersedes the infra attempt
    recs.append({**recs[1], "passed": True, "grade_error": None, "attempt": 1})
    pairs, ex = pair_runs(recs, "H0", "current")
    assert pairs == {"a": ([1, 0], [1, 1])} and ex == []


def test_infra_run_is_retried_then_excluded_and_reported(tmp_path):
    split = _probe_split(tmp_path, n_test=2, k_final=2)
    t0 = split["test"][0]
    out = tmp_path / "run"
    tr = Tracker(out, "stub-1-abcdef0", echo_markers=False)
    ds = _Scripted(
        fail_tasks=ALL_FAIL,
        infra={
            ("final", "H0", t0, 0): 99,  # never recovers: excluded
            ("final", "H0", t0, 1): 1,  # recovers on the first retry: kept
        },
    )
    res = Loop(ds, _cfg(out, n_test=2, k_final=2), tracker=tr).run()
    assert res["status"] == "complete", res["halted"]
    assert ds.seen[("final", "H0", t0, 0)] == 3  # first attempt + 2 retries
    assert ds.seen[("final", "H0", t0, 1)] == 2
    fin = res["results"]
    assert fin["n_excluded_infra"] == 1
    assert (
        fin["excluded_infra"][0]["task"] == t0 and fin["excluded_infra"][0]["rep"] == 0
    )
    # the whole pair is gone from BOTH arms: t0 keeps one pair (rep 1)
    assert fin["final"]["n_tasks"] == 2
    assert fin["final"]["h0"]["n_runs"] == 3 and fin["final"]["hpd"]["n_runs"] == 3
    assert fin["final_run_errors"] == []  # infra errors are reported separately
    runs = read_jsonl(out / "runs.jsonl")
    slot = [
        r
        for r in runs
        if (r["stage"], r["arm"], r["task"], r["rep"]) == ("final", "H0", t0, 0)
    ]
    assert [r.get("attempt", 0) for r in slot] == [0, 1, 2]
    assert len({r["run_id"] for r in slot}) == 3 and all(r["infra_error"] for r in slot)
    # the infra attempts' transcripts were kept, not overwritten by the retry
    assert (
        slot[0]["transcript_raw"].endswith(".infra0")
        and Path(slot[0]["transcript_raw"]).is_file()
    )
    ev = [
        e for e in read_jsonl(out / "events.jsonl") if e.get("phase") == "infra_retry"
    ]
    assert len(ev) == 3
    assert "Excluded from the final as infra errors" in (out / "results.md").read_text()
    # a resume reuses every attempt and repeats nothing
    n_before = dict(ds.seen)
    Loop(
        ds,
        _cfg(out, n_test=2, k_final=2),
        tracker=Tracker(out, "stub-1-abcdef0", echo_markers=False),
    ).run()
    assert ds.seen == n_before


def test_ab_excludes_infra_pairs_and_honours_the_runner_flag(tmp_path):
    split = _probe_split(tmp_path, k_ab=2)
    v = split["val"][0]
    out = tmp_path / "run"
    ds = _Scripted(fail_tasks=ALL_FAIL, flag=[("dispose", "B", v, 1)])
    res = Loop(ds, _cfg(out, k_ab=2, infra_retries=1)).run()
    assert res["status"] == "complete", res["halted"]
    assert ds.seen[("dispose", "B", v, 1)] == 2  # retried once (infra_retries=1)
    ab = json.loads((out / "ab_report.json").read_text())
    assert ab["n_excluded_infra"] == 1
    assert ab["excluded_infra"][0]["reasons"] == {
        "B": "aida+ runner: backend unreachable"
    }
    assert ab["pairs"][v] == {"A": [0], "B": [0]}  # rep 1 dropped from both arms
    assert res["results"]["ab"]["n_excluded_infra"] == 1


def test_pre_call_runner_error_is_retried(tmp_path):
    split = _probe_split(tmp_path)
    t0 = split["test"][0]
    out = tmp_path / "run"
    ds = _Scripted(fail_tasks=ALL_FAIL, raise_once=[("final", "H0", t0, 0)])
    res = Loop(ds, _cfg(out)).run()
    assert res["status"] == "complete", res["halted"]
    assert ds.seen[("final", "H0", t0, 0)] == 2


# ---- 2) no failures: no jury; headroom guard ---------------------------------------------------
def _counting_llm(lp, tr, calls):
    def responder(role, prompt):
        calls.append(role)
        return fake_judge_reply(role, prompt)

    lp.llm = FakeLLM(lp.guard, responder, tracker=tr)


def test_no_search_failure_skips_the_jury_and_the_fixer(tmp_path):
    out = tmp_path / "run"
    tr = Tracker(out, "stub-1-abcdef0", echo_markers=False)
    lp = Loop(_StubDS(), _cfg(out), tracker=tr)  # every stub run passes
    calls: list = []
    _counting_llm(lp, tr, calls)
    res = lp.run()
    assert res["status"] == "complete"
    assert calls == []  # no judge, no fixer
    jury = json.loads((out / "jury.json").read_text())
    assert jury["skipped"] == "no_failures" and jury["n_failed_runs"] == 0
    fix = json.loads((out / "fix.json").read_text())
    assert fix["skipped"] == "no_failures" and fix["candidate"] is None
    ab = json.loads((out / "ab_report.json").read_text())
    assert (
        ab["skipped"] == "no_failures"
        and "no failed search run" in ab["decision"]["reason"]
    )
    ev = read_jsonl(out / "events.jsonl")
    assert any(
        e.get("status") == "skipped_no_failures" and e.get("stage") == "jury"
        for e in ev
    )
    assert any(
        e.get("status") == "skipped_no_failures" and e.get("stage") == "fix" for e in ev
    )


def test_multi_round_stops_when_the_incumbent_fails_no_search_run(tmp_path):
    out = tmp_path / "run"
    calls: list = []
    lp = Loop(
        _StubDS(),
        _cfg(
            out,
            rounds=3,
            max_candidates=2,
            search_from_h0_fails=False,
            protected_mode="control",
            protected_min_passes=1,
        ),
    )
    _counting_llm(lp, None, calls)
    res = lp.run()
    assert res["status"] == "complete"
    assert calls == []
    assert lp.state["search_stop"]["reason"] == "no_failures"
    assert len(lp.state["rounds_log"]) == 1  # rounds 2 and 3 never ran their search
    assert not [
        r for r in read_jsonl(out / "runs.jsonl") if r["stage"].startswith("search_r")
    ]
    assert res["results"]["search_stop"]["reason"] == "no_failures"


def test_headroom_guard_warns_without_observed_failures(tmp_path, capsys):
    lp = Loop(_StubDS(), _cfg(tmp_path / "a", search_from_h0_fails=False))
    lp.stage_split()
    g = json.loads((tmp_path / "a" / "split.json").read_text())["headroom_guard"]
    assert (
        g["mode"] == "no_screen"
        and "HEADROOM" in g["warning"]
        and "dry run" in g["warning"]
    )
    assert "WARNING HEADROOM" in capsys.readouterr().err
    # observed H0 failures from an earlier run on the search split: no warning
    s = lp.state["split"]["search"]
    lp2 = Loop(
        _StubDS(), _cfg(tmp_path / "b", search_from_h0_fails=False, prefer_search=s)
    )
    lp2.stage_split()
    g2 = json.loads((tmp_path / "b" / "split.json").read_text())["headroom_guard"]
    assert g2["warning"] is None and g2["observed_h0_failures"]["search"]
    # screen mode is the guard itself
    lp3 = Loop(_StubDS(), _cfg(tmp_path / "c"))
    lp3.stage_split()
    g3 = json.loads((tmp_path / "c" / "split.json").read_text())["headroom_guard"]
    assert g3["mode"] == "screen" and g3["warning"] is None


# ---- 3) protected split distinct from val -----------------------------------------------------
def test_control_mode_uses_a_distinct_protected_split(tmp_path):
    out = tmp_path / "run"
    kw = dict(
        protected_mode="control",
        protected_min_passes=1,
        n_protected=1,
        k_ab=2,
        tolerance=0.2,
    )
    lp = Loop(_StubDS(fail_tasks=ALL_FAIL[:4]), _cfg(out, **kw))
    res = lp.run()
    assert res["status"] == "complete", res["halted"]
    split = lp.state["split"]
    prot_split = split["protected"]
    assert prot_split and not set(prot_split) & set(split["val"])
    ab = json.loads((out / "ab_report.json").read_text())
    assert ab["protected_source"] == "protected split (distinct from val)"
    assert set(ab["protected_selection"]) == set(prot_split)
    assert set(ab["ab_tasks"]) == set(split["val"]) | set(prot_split)
    assert "distinct from val" in ab["criteria"]["protected_rule"]
    assert ab["criteria"]["tolerance_is"].startswith("non-inferiority margin")
    assert ab["non_inferiority_margin"] == 0.2
    assert set(ab["protected_deltas"]) == set(ab["protected"])
    md = (out / "results.md").read_text()
    if ab["protected"]:
        assert "non-inferiority margin" in md
    # the gain is still measured on val only
    assert ab["decision"]["bootstrap"]["n_tasks"] == len(split["val"])


def test_results_md_reports_per_protected_task_deltas():
    res = {
        "final": {},
        "cost_usd_run_total": 0.0,
        "ab": {
            "decision": True,
            "protected_deltas": {"p1": -0.2, "p2": 0.0},
            "protected_source": "protected split (distinct from val)",
            "non_inferiority_margin": 0.2,
        },
    }
    md = run_md(res, "x")
    assert "non-inferiority margin" in md and "p1 -0.20" in md and "p2 +0.00" in md


# ---- 4) reproducibility: grader hash, scoped dirty flag, archived diff ---------------------------
def test_grader_hash_tracks_the_grader_files(tmp_path):
    g = tmp_path / "benchmarks" / "bench"
    (g / "tests").mkdir(parents=True)
    (g / "grade.py").write_text("THRESH = 1\n")
    (g / "tests" / "test_x.py").write_text("x\n")
    h1 = grader_hash([g])
    (g / "tests" / "test_x.py").write_text("y\n")  # tests do not count
    assert grader_hash([g]) == h1
    (g / "grade.py").write_text("THRESH = 2\n")
    assert grader_hash([g]) != h1

    class DS:
        def grader_dirs(self):
            return [g]

    rec = grader_record(DS(), "abcdef0")
    assert rec["grader_hash"] == grader_hash([g]) and len(rec["code_hash_full"]) == 7
    assert grader_record(object(), "abcdef0") is None


def test_dirty_code_tree_archives_diff_and_status(tmp_path, monkeypatch):
    if not shutil.which("git"):
        pytest.skip("git not installed")
    monkeypatch.delenv("PDRL_REPO_SHA", raising=False)
    g = [
        "git",
        "-C",
        str(tmp_path),
        "-c",
        "user.email=t@example.invalid",
        "-c",
        "user.name=t",
    ]
    subprocess.run([*g, "init", "-q"], check=True)
    f = tmp_path / "src" / "grade.py"
    f.parent.mkdir()
    f.write_text("A = 1\n")
    subprocess.run([*g, "add", "."], check=True)
    subprocess.run([*g, "commit", "-q", "-m", "a"], check=True)
    f.write_text("A = 2\n")
    run = tmp_path / "run"
    info = repo_info(tmp_path, run_dir=run)
    assert info["dirty"] is True and info["dirty_scope"] == "src"
    assert "+A = 2" in Path(info["diff_path"]).read_text()
    assert "src/grade.py" in Path(info["status_path"]).read_text()
    assert info["diff_sha256"]


def test_fleet_env_dirty_state_is_archived(tmp_path, monkeypatch):
    diff = tmp_path / "repo_diff.patch"
    diff.write_text("+changed\n")
    st = tmp_path / "repo_status.txt"
    st.write_text(" M src/x.py\n")
    monkeypatch.setenv("PDRL_REPO_SHA", "a" * 40)
    monkeypatch.setenv("PDRL_REPO_DIRTY", "1")
    monkeypatch.setenv("PDRL_REPO_DIRTY_REPO", "1")
    monkeypatch.setenv("PDRL_REPO_DIFF", str(diff))
    monkeypatch.setenv("PDRL_REPO_STATUS", str(st))
    info = repo_info(tmp_path, run_dir=tmp_path / "run")
    assert info["dirty"] and info["dirty_repo"]
    assert Path(info["diff_path"]).read_text() == "+changed\n"


# ---- 5) leak terms for AnalogCoder; grader output stripped from the jury view -------------------
CHECKER = """
gain = np.abs(output_voltage / (1e-6))
print(f"Voltage Gain (Av) at 100 Hz: {gain}")
required_gain = 1e-5
if gain > required_gain:
    print("The circuit functions correctly at 100 Hz.\\n")
"""
GOLD = """
class SingleStageAmpCore(SubCircuitFactory):
    NAME = 'SingleStageAmpCore'
"""


def _analog_ds(tmp_path):
    from pdrl_loop.adapters.ext import ExtDataset

    up = tmp_path / "analogcoder"
    (up / "problem_check").mkdir(parents=True)
    (up / "problem_check" / "Amplifier.py").write_text(CHECKER)
    (up / "problem_set.tsv").write_text(
        "Id\tLevel\tCircuit\tInput\tOutput\tType\tSubmodule Name\n"
        "1\tEasy\ta common-source amplifier\tVin\tVout\tAmplifier\tSingleStageAmp\n"
    )

    class Task:
        ref, prompt, category = "p1", "Design an amplifier.", "Easy"
        meta = {"id": 1, "type": "Amplifier"}

    class Ad:
        upstream = up

        def starter_files(self, t):
            return {}

        def grader_files(self, t):
            return {}

        def oracle_files(self, t):
            return {"p1.py": GOLD}

    ds = object.__new__(ExtDataset)
    ds.benchmark, ds.ad, ds._tasks = "analogcoder", Ad(), {"p1": Task()}
    return ds


def test_analogcoder_leak_terms_cover_names_specs_and_grader_text(tmp_path):
    terms = _analog_ds(tmp_path).leak_terms()
    assert {"SingleStageAmp", "SingleStageAmpCore"} <= terms.modules
    assert {"required_gain", "1e-5"} <= terms.specs
    assert "The circuit functions correctly at 100 Hz" in terms.echo
    for diff, kind in (
        ("+Name the subcircuit SingleStageAmp.\n", "module_name"),
        ("+Make sure required_gain is met.\n", "spec_value"),
        ("+The gain must exceed 1e-5 at 100 Hz.\n", "spec_value"),
        ("+Check that the circuit functions correctly at 100 Hz.\n", "grader_output"),
    ):
        r = check(diff, terms)
        assert not r["clean"] and kind in {h["kind"] for h in r["hits"]}, diff
    # general advice stays clean
    assert check("+Simulate the operating point before you finish.\n", terms)["clean"]
    assert terms.size()["spec_values"] == len(terms.specs)


def test_leak_add_text_keeps_generic_numbers_out():
    t = LeakTerms()
    add_text(t, "max_val = 1.0\nthreshold = 100\nlimit_v = 2.5e3\n", is_test=True)
    assert "1.0" not in t.specs and "100" not in t.specs and "2.5e3" in t.specs
    add_module(t, "top")
    assert "top" not in t.modules


def test_tool_output_echoing_grader_text_is_redacted(tmp_path):
    echo = {"Voltage Gain (Av) at 100 Hz", "The circuit functions correctly at 100 Hz"}
    events = [
        {
            "kind": "tool_use",
            "id": "1",
            "tool": "Bash",
            "input": {"command": "python p1.py"},
        },
        {
            "kind": "tool_result",
            "id": "1",
            "text": "Voltage Gain (Av) at 100 Hz: 3.2\nop point ok\nThe circuit functions correctly at 100 Hz.",
        },
    ]
    kept, stats = strip(events, redact_strings=echo)
    lines = kept[1]["text"].splitlines()
    assert lines == [REDACT_MARK, "op point ok", REDACT_MARK]
    assert stats["lines_redacted"] == 2
    # the saved jury view is redacted too, and jury_view re-applies it for older runs
    rec = {"stage": "h0", "arm": "H0", "task": "p1", "rep": 0, "passed": False}
    stream = [
        json.dumps(
            {
                "type": "assistant",
                "message": {
                    "content": [
                        {
                            "type": "tool_use",
                            "id": "1",
                            "name": "Bash",
                            "input": {"command": "python p1.py"},
                        }
                    ]
                },
            }
        ),
        json.dumps(
            {
                "type": "user",
                "message": {
                    "content": [
                        {
                            "type": "tool_result",
                            "tool_use_id": "1",
                            "content": "Voltage Gain (Av) at 100 Hz: 3.2",
                        }
                    ]
                },
            }
        ),
    ]
    save_transcripts(tmp_path, rec, stream)
    assert "Voltage Gain" in jury_view(rec)
    assert "Voltage Gain" not in jury_view(rec, sorted(echo))
    save_transcripts(tmp_path, rec, stream, redact_strings=echo)
    assert "Voltage Gain" not in jury_view(rec)


# ---- 6) overspend stop ------------------------------------------------------------------------
def test_overspend_halts_further_launches_and_survives_resume(tmp_path):
    led = tmp_path / "ledger.jsonl"
    g = CostGuard(10.0, led)
    g.settle(g.reserve("agent:a", 0.5), 0.9)  # the bound did not hold
    with pytest.raises(OverspendStop):
        g.reserve("agent:b", 0.1)
    ev = [e["event"] for e in read_jsonl(led)]
    assert "overspend" in ev and "refused_overspend" in ev
    g2 = CostGuard(10.0, led)  # resume: still stopped
    with pytest.raises(OverspendStop):
        g2.reserve("agent:c", 0.1)
    g3 = CostGuard(10.0, led, clear_overspend=True)  # deliberate, recorded
    g3.reserve("agent:d", 0.1)
    assert "overspend_cleared" in [e["event"] for e in read_jsonl(led)]


def test_loop_halts_on_overspend_with_a_budget_stop_record(tmp_path):
    class Over(_StubDS):
        def runner(self, *, fake, out, guard, cfg):
            inner = super().runner(fake=fake, out=out, guard=guard, cfg=cfg)

            class R:
                def run(self, ref, harness, *, stage, arm, rep):
                    guard.settle(guard.reserve(f"agent:{stage}", 0.1), 0.2)
                    return inner.run(ref, harness, stage=stage, arm=arm, rep=rep)

            return R()

    out = tmp_path / "run"
    lp = Loop(Over(), _cfg(out, cap_usd=5.0))
    res = lp.run()
    assert res["status"] == "halted" and "budget stop" in res["halted"]
    assert lp.state["overspend_stop"]["actual_usd"] == 0.2
    assert (
        len(read_jsonl(out / "runs.jsonl")) == 1
    )  # nothing launched after the overspend
    assert read_jsonl(out / "halts.jsonl")[-1]["error_class"] == "OverspendStop"


# ---- 7) jury: 2 agreeing of 3 seats, quorum, one retry ----------------------------------------
def _flaky_judges(fail: dict, calls: list):
    """``fail[role]`` = how many calls of that judge raise before it answers."""

    def responder(role, prompt):
        calls.append(role)
        if role.startswith("judge-") and fail.get(role, 0) > 0:
            fail[role] -= 1
            raise RuntimeError("HTTP 529 overloaded")
        return fake_judge_reply(role, prompt)

    return responder


def test_jury_without_quorum_is_retried_then_skips_the_round(tmp_path):
    out = tmp_path / "run"
    tr = Tracker(out, "stub-1-abcdef0", echo_markers=False)
    lp = Loop(_StubDS(fail_tasks=ALL_FAIL), _cfg(out), tracker=tr)
    calls: list = []
    lp.llm = FakeLLM(
        lp.guard, _flaky_judges({"judge-gpt": 9, "judge-kimi": 9}, calls), tracker=tr
    )
    res = lp.run()
    assert res["status"] == "complete"
    assert calls.count("judge-gpt") == 2 and calls.count("judge-kimi") == 2  # one retry
    assert calls.count("judge-claude") == 1 and "fixer" not in calls
    jury = json.loads((out / "jury.json").read_text())
    assert jury["skipped"] == "jury_quorum_failed" and jury["retried_seats"] == [
        "gpt",
        "kimi",
    ]
    assert json.loads((out / "fix.json").read_text())["skipped"] == "jury_quorum_failed"
    ev = read_jsonl(out / "events.jsonl")
    assert any(e.get("status") == "jury_quorum_failed" for e in ev)


def test_jury_retry_restores_quorum(tmp_path):
    out = tmp_path / "run"
    lp = Loop(_StubDS(fail_tasks=ALL_FAIL), _cfg(out))
    calls: list = []
    lp.llm = FakeLLM(lp.guard, _flaky_judges({"judge-gpt": 1, "judge-kimi": 1}, calls))
    lp.run()
    jury = json.loads((out / "jury.json").read_text())
    assert jury["skipped"] is None and jury["agreement"]["top"]
    assert jury["verdicts"]["gpt"].get("retried") is True
    assert "fixer" in calls


def test_agreement_counts_seats_not_answering_judges():
    v = {
        "claude": {"findings": [{"category": "spec-misread"}], "error": None},
        "gpt": {"findings": [], "error": "HTTPError"},
        "kimi": {"findings": [], "error": "HTTPError"},
    }
    a = agree(v)
    assert (
        not a["quorum"] and a["top"] is None and a["seats"] == ["claude", "gpt", "kimi"]
    )
    v["gpt"] = {"findings": [{"category": "spec-misread"}], "error": None}
    a = agree(v)
    assert a["quorum"] and a["top"]["judges"] == ["claude", "gpt"]


# ---- 8) permutation cross-check ---------------------------------------------------------------
def test_sign_flip_exact_and_monte_carlo():
    two = {"a": ([0], [1]), "b": ([0], [1])}
    p = sign_flip_test(two, seed=1)
    assert p["method"] == "exact" and p["p_gain"] == pytest.approx(0.25)
    many = {f"t{i}": ([0, 0], [1, 1]) for i in range(10)}  # 20 differing pairs
    p = sign_flip_test(many, seed=1)
    assert p["method"] == "monte_carlo" and p["p_gain"] < 0.001 and p["p_loss"] > 0.99
    assert sign_flip_test(many, seed=1) == p  # seeded: re-derivable


def test_bootstrap_alone_cannot_call_a_proven_gain():
    """Two tasks that both gain: the percentile bootstrap gives a [1, 1] interval, the exact
    sign-flip p is 0.25. The reading and the A/B both need the two to agree."""
    two = {"a": ([0], [1]), "b": ([0], [1])}
    f = paired_final(two, n_boot=500, seed=7)
    assert f["delta_ci"][0] > 0 and f["reading_basis"]["bootstrap"] == "gain"
    assert f["reading_basis"]["permutation"] is None and f["reading"] == "not proven"
    d = decide(two, [], criteria(0.05, 500, 7, 0.2, 0.9))
    assert d["lower_bound_ok"] and not d["permutation_ok"] and not d["accept"]


def test_clear_gain_is_proven_by_both():
    pairs = {f"t{i}": ([0, 0, 0], [1, 1, 1]) for i in range(10)}
    f = paired_final(pairs, n_boot=500, seed=7)
    assert f["reading"] == "proven gain"
    assert (
        paired_final({t: (b, a) for t, (a, b) in pairs.items()}, n_boot=500, seed=7)[
            "reading"
        ]
        == "proven loss"
    )


def test_aa_identical_arms_are_never_called_proven():
    """A/A: both arms are the same harness. Identical outcomes give no evidence at all, and
    independent draws from one pass rate per task are not called proven (40 seeded trials)."""
    same = {f"t{i}": ([1, 0, 1], [1, 0, 1]) for i in range(10)}
    f = paired_final(same, n_boot=500, seed=7)
    assert f["reading"] == "not proven" and f["permutation"]["p_gain"] == 1.0
    assert not decide(same, [], criteria(0.05, 500, 7, 0.2, 0.9))["accept"]
    called = 0
    for seed in range(40):
        rng = random.Random(seed)
        pairs = {}
        for i in range(10):
            p = rng.random()
            pairs[f"t{i}"] = (
                [int(rng.random() < p) for _ in range(3)],
                [int(rng.random() < p) for _ in range(3)],
            )
        called += paired_final(pairs, n_boot=400, seed=seed)["reading"] != "not proven"
    assert called == 0


# ---- budget pre-check counts the per-call reserve ---------------------------------------------
def test_precheck_counts_the_per_call_reserve(tmp_path):
    lp = Loop(
        _StubDS(),
        _cfg(
            tmp_path / "run",
            cap_usd=2.0,
            run_ceiling_usd=0.3,
            est_run_usd=0.1,
            est_llm_usd=0.0,
        ),
    )
    lp.guard.floor_usd = 0.8  # 1.2 left above the reserve
    lp._precheck("fits without the call reserve", 4)  # 4 x 0.1 + 0.2 = 0.6
    lp.runner.call_reserve_usd = lambda: (
        0.7
    )  # one call's worst case on top of the ceiling
    with pytest.raises(BudgetStop):
        lp._precheck("does not fit with it", 4)  # 0.6 + 0.7 = 1.3 > 1.2
    ev = None
    assert lp._call_reserve_usd() == 0.7 and ev is None


def test_verify_run_accepts_an_infra_excluded_pair(tmp_path):
    split = _probe_split(tmp_path, n_test=2, k_final=2)
    t0 = split["test"][0]
    out = tmp_path / "run"
    tr = Tracker(out, "stub-1-abcdef0", echo_markers=False)
    ds = _Scripted(fail_tasks=ALL_FAIL, infra={("final", "current", t0, 1): 99})
    res = Loop(
        ds, _cfg(out, n_test=2, k_final=2, fake_model=False, cap_usd=1.0), tracker=tr
    ).run()
    assert res["status"] == "complete", res["halted"]
    ok, why, _ = verify_run(out)
    assert not any("incomplete" in w for w in why), why
