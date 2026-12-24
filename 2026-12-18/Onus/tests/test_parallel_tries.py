"""$0 offline checks for parallel tries (config ``parallel`` / ``--parallel``): a parallel run
matches the serial run (slot order, run ids, records, runs.jsonl / calls.jsonl order, results),
resume after a partial parallel stage (committed and spooled runs are never paid twice), the
cost guard with N tries in flight (the cap is never exceeded; the final reserve and the final
budget hold one call bound per final try in flight; the dry-run arithmetic matches), the
host-wide grade slot limit and its one-thread grader env, the shared process env of overlapping
runs, and the serial fallback for a runner that is not parallel-safe. No dataset, no model,
no network."""

from __future__ import annotations

import fcntl
import json
import os
import sys
import threading
import time
from pathlib import Path

import pytest

from pdrl_loop.adapters import save_transcripts
from pdrl_loop.adapters.ext import (
    GRADER_THREAD_ENV,
    SHARED_ENV,
    BareExtRunner,
    ExtDataset,
)
from pdrl_loop.cost import CostGuard
from pdrl_loop.loop import BudgetStop, Halt, Loop
from pdrl_loop.plan import cap_needed_usd, final_reserve_usd
from pdrl_loop.tests.selftest_v2 import _cfg, _StubDS
from pdrl_loop.tracking import Tracker
from pdrl_loop.util import hash01, read_jsonl

FULL = dict(
    n_search=1,
    n_val=2,
    n_test=2,
    search_from_h0_fails=False,
    k_search=2,
    k_ab=3,
    k_final=3,
    rounds=2,
    max_candidates=1,
    protected_mode="control",
    protected_min_passes=2,
    tolerance=0.5,
    run_ceiling_usd=0.3,
    est_llm_usd=0.0,
)


class _ParStub(_StubDS):
    """A paid, parallel-safe stub: each run reserves its ceiling (the final's fixed one in the
    final) + one call bound through the guard like the ext runner, sleeps a slot-dependent time
    (so tries finish out of slot order), and settles ``cost`` (default: its full budget, the
    worst case the CLI enforces). Pass / fail is a pure function of the slot."""

    def __init__(self, *, call=0.0, cost=None, fail_slot=None, sleep=0.03, safe=True):
        super().__init__()
        self.call, self.cost, self.fail_slot, self.sleep = call, cost, fail_slot, sleep
        self.safe = safe
        self.calls: list = []
        self.active = 0
        self.peak = 0
        self.max_committed = 0.0
        self._lock = threading.Lock()

    def runner(self, *, fake, out, guard, cfg):
        ds = self

        class R:
            parallel_safe = ds.safe
            final_run_budget_usd = None

            def call_reserve_usd(self):
                return ds.call

            def run(self, ref, harness, *, stage, arm, rep):
                if ds.fail_slot == (stage, arm, ref, rep):
                    raise RuntimeError(f"runner broke on {ref}")
                budget = guard.run_budget(
                    cfg["run_ceiling_usd"],
                    self.final_run_budget_usd if stage == "final" else None,
                    ds.call,
                )
                res = guard.reserve(f"agent:{stage}:{arm}:{ref}:r{rep}", budget + ds.call)
                with ds._lock:
                    ds.active += 1
                    ds.peak = max(ds.peak, ds.active)
                    ds.max_committed = max(ds.max_committed, guard.committed)
                    ds.calls.append((stage, arm, ref, rep))
                try:
                    time.sleep(ds.sleep * hash01("sleep", stage, arm, ref, rep))
                finally:
                    with ds._lock:
                        ds.active -= 1
                cost = budget if ds.cost is None else ds.cost
                guard.settle(res, cost)
                rec = {
                    "stage": stage,
                    "arm": arm,
                    "harness": harness.name,
                    "harness_sha": harness.sha,
                    "task": ref,
                    "rep": rep,
                    "passed": hash01("pass", stage, arm, ref, rep, harness.sha) < 0.5,
                    "score": None,
                    "grade_error": None,
                    "cost_usd": cost,
                    "cost_metered": True,
                    "tokens": {"input": 1, "output": 2, "thinking": None},
                    "wall_s": 0.0,
                    "route": "fake",
                    "model": "fake",
                    "effort": None,
                    "error": None,
                    "grade_detail": {"log": f"{stage}{arm}{ref}{rep}"},
                }
                return save_transcripts(out, rec, [json.dumps({"type": "result"})])

        return R()


def _run(tmp_path, name, ds, **kw):
    out = tmp_path / name
    tr = Tracker(out, "stub-1-abcdef0", echo_markers=False)
    lp = Loop(ds, _cfg(out, **{**FULL, **kw}), tracker=tr)
    return lp, lp.run(), out


KEYS = ("run_id", "stage", "arm", "task", "rep", "passed", "cost_usd", "harness_sha")


def _rows(out: Path) -> list[tuple]:
    return [tuple(r.get(k) for k in KEYS) for r in read_jsonl(out / "runs.jsonl")]


def _ledger_max_committed(path: Path) -> float:
    """Replay the ledger: the largest spent + open reservations at any point."""
    spent, open_, peak = 0.0, {}, 0.0
    for ev in read_jsonl(path):
        if ev["event"] == "reserve":
            open_[ev["rid"]] = ev["max_usd"]
        elif ev["event"] == "settle":
            open_.pop(ev["rid"], None)
            spent += ev["actual_usd"]
        peak = max(peak, spent + sum(open_.values()))
    return peak


# ---- 1) a parallel run is the serial run --------------------------------------------------
def test_parallel_run_matches_the_serial_run(tmp_path):
    ser_ds, par_ds = _ParStub(), _ParStub()
    _, r1, o1 = _run(tmp_path, "serial", ser_ds, cap_usd=50.0, parallel=1)
    lp, r2, o2 = _run(tmp_path, "par", par_ds, cap_usd=50.0, parallel=4)
    assert r1["status"] == r2["status"] == "complete"
    assert ser_ds.peak == 1 and par_ds.peak > 1  # really ran at once
    # same slots, same run ids, same records, in the same order
    assert _rows(o1) == _rows(o2)
    assert len(_rows(o2)) == len({r[0] for r in _rows(o2)})
    # the agent rows of calls.jsonl follow the same order
    agent = [
        [c["run_id_short"] for c in read_jsonl(o / "calls.jsonl") if c["kind"] == "agent_run"]
        for o in (o1, o2)
    ]
    assert agent[0] == agent[1] and agent[0]
    # same results and the same resume state
    f1 = json.loads((o1 / "final_results.json").read_text())["final"]
    f2 = json.loads((o2 / "final_results.json").read_text())["final"]
    assert {k: v for k, v in f1.items() if k != "generated_utc"} == {
        k: v for k, v in f2.items() if k != "generated_utc"
    }
    s1, s2 = (json.loads((o / "state.json").read_text()) for o in (o1, o2))
    assert s1["done"] == s2["done"] and s1.get("accepted") == s2.get("accepted")
    # the spool holds every parallel run once; all of them were committed
    spool = {r["run_id"] for r in read_jsonl(o2 / "runs_unordered.jsonl")}
    assert spool and spool <= {r[0] for r in _rows(o2)}
    man = json.loads((o2 / "manifest.json").read_text())
    assert man["parallel"] == 4 and man["parallel_requested"] == 4
    assert not (o1 / "runs_unordered.jsonl").exists()  # serial: unchanged files


def test_run_set_keeps_ab_slot_order_with_alternating_arms(tmp_path):
    ds = _ParStub()
    out = tmp_path / "run"
    lp = Loop(ds, _cfg(out, **{**FULL, "cap_usd": 50.0, "parallel": 3}))
    lp.stage_split()
    h0 = lp.h("H0")
    tasks = ["t1", "t2"]
    recs = lp._run_set("final", "A", h0, tasks, 3, interleave_with=("B", h0))
    got = [(r["rep"], r["task"], r["arm"]) for r in recs]
    want = []
    for rep in range(3):
        for t in tasks:
            arms = ["A", "B"] if rep % 2 == 0 else ["B", "A"]
            want += [(rep, t, a) for a in arms]
    assert got == want
    assert [(r[4], r[3], r[2]) for r in _rows(out)] == want


# ---- 2) resume after a partial parallel stage --------------------------------------------
def test_error_mid_stage_keeps_finished_runs_and_resume_pays_nothing_twice(tmp_path):
    out = tmp_path / "run"
    probe = Loop(_ParStub(), _cfg(tmp_path / "probe", **{**FULL, "cap_usd": 50.0}))
    probe.stage_split()
    test_task = probe.state["split"]["test"][0]
    bad = ("final", "current", test_task, 1)
    ds = _ParStub(fail_slot=bad)
    tr = Tracker(out, "stub-1-abcdef0", echo_markers=False)
    r1 = Loop(ds, _cfg(out, **{**FULL, "cap_usd": 50.0, "parallel": 4}), tracker=tr).run()
    assert r1["status"] == "halted" and "runner broke" in r1["halted"]
    first = {r[0] for r in _rows(out)}
    paid_1 = list(ds.calls)
    assert len(paid_1) == len(set(paid_1))
    # every run that was paid is in runs.jsonl (committed), none is lost
    assert len(first) == len(paid_1)

    ds2 = _ParStub()
    tr2 = Tracker(out, "stub-1-abcdef0", echo_markers=False)
    r2 = Loop(ds2, _cfg(out, **{**FULL, "cap_usd": 50.0, "parallel": 4}), tracker=tr2).run()
    assert r2["status"] == "complete"
    assert not set(paid_1) & set(ds2.calls)  # nothing paid twice
    rows = _rows(out)
    assert len(rows) == len({r[0] for r in rows})
    # the resumed run has every slot of the serial run
    ser = _ParStub()
    _, _, o_ser = _run(tmp_path, "serial", ser, cap_usd=50.0, parallel=1)
    assert sorted(rows) == sorted(_rows(o_ser))


def test_spooled_run_is_committed_on_resume_not_paid_again(tmp_path):
    ds = _ParStub()
    lp, r1, out = _run(tmp_path, "run", ds, cap_usd=50.0, parallel=4)
    assert r1["status"] == "complete"
    runs = read_jsonl(out / "runs.jsonl")
    fin = [r for r in runs if r["stage"] == "final"]
    lost = fin[-1]
    # the process "died" after the spool write and before the commit of the last final run
    (out / "runs.jsonl").write_text(
        "".join(json.dumps(r) + "\n" for r in runs if r["run_id"] != lost["run_id"])
    )
    st = json.loads((out / "state.json").read_text())
    st["done"] = [s for s in st["done"] if s not in ("final", "results")]
    (out / "state.json").write_text(json.dumps(st))
    ds2 = _ParStub()
    tr = Tracker(out, "stub-1-abcdef0", echo_markers=False)
    r2 = Loop(ds2, _cfg(out, **{**FULL, "cap_usd": 50.0, "parallel": 4}), tracker=tr).run()
    assert r2["status"] == "complete"
    assert ds2.calls == []  # nothing ran again
    after = read_jsonl(out / "runs.jsonl")
    assert [r["run_id"] for r in after if r["stage"] == "final"] == [r["run_id"] for r in fin]
    ev = [e for e in read_jsonl(out / "events.jsonl") if e.get("from_spool")]
    assert [e["agent_run_id"] for e in ev] == [lost["run_id"]]


# ---- 3) cost guard with N tries in flight ------------------------------------------------
@pytest.mark.parametrize("parallel", [2, 4, 8])
def test_cap_is_never_exceeded_with_n_in_flight(tmp_path, parallel):
    # every run spends its whole ceiling; reservations are ceiling + a $0.2 call bound
    ds = _ParStub(call=0.2)
    lp, res, out = _run(
        tmp_path, f"p{parallel}", ds, cap_usd=9.0, parallel=parallel, final_reserve_run_usd=0.1
    )
    assert res["status"] in ("complete", "budget_stop") or res.get("budget_stop") is not None
    cap = 9.0
    assert lp.guard.spent <= cap + 1e-9
    assert _ledger_max_committed(out / "ledger.jsonl") <= cap + 1e-9
    assert ds.max_committed <= cap + 1e-9
    # the final ran every one of its runs (its reserve held one call bound per try in flight)
    fin = [r for r in read_jsonl(out / "runs.jsonl") if r["stage"] == "final"]
    assert len(fin) == 2 * 2 * 3
    reserve = lp._final_reserve()
    m = min(parallel, 12)
    assert reserve == pytest.approx(12 * 0.1 + m * 0.2)


def test_final_reserve_and_budget_hold_one_call_per_try_in_flight(tmp_path):
    cfg = {"final_reserve_run_usd": 0.5, "run_ceiling_usd": 0.75, "n_test": 20, "k_final": 5}
    # serial: exactly the old formula (200 x F + one call bound)
    assert final_reserve_usd(cfg, 1.64) == round(200 * 0.5 + 1.64, 6)
    assert final_reserve_usd({**cfg, "parallel": 16}, 1.64) == round(200 * 0.5 + 16 * 1.64, 6)
    assert final_reserve_usd(cfg, 1.64, parallel=16) == round(200 * 0.5 + 16 * 1.64, 6)
    # never more call bounds than final runs
    assert final_reserve_usd({**cfg, "n_test": 1, "k_final": 1}, 1.0, parallel=16) == 2 * 0.5 + 2.0

    # the final budget check: the cap that fits a serial final does not fit 4 in flight
    ds = _ParStub(call=0.2)
    out = tmp_path / "run"
    kw = {**FULL, "final_reserve_run_usd": 0.1}
    lp = Loop(ds, _cfg(out, **{**kw, "cap_usd": 12 * 0.1 + 0.2, "parallel": 4}))
    lp.stage_split()
    lp.state["incumbent"] = lp.state["H0"]
    with pytest.raises(BudgetStop) as ei:
        lp._final_budget(lp.state["split"]["test"])
    assert "4 in flight" in str(ei.value)
    lp2 = Loop(_ParStub(call=0.2), _cfg(tmp_path / "r2", **{**kw, "cap_usd": 12 * 0.1 + 4 * 0.2, "parallel": 4}))
    lp2.stage_split()
    lp2.state["incumbent"] = lp2.state["H0"]
    assert lp2._final_budget(lp2.state["split"]["test"]) == pytest.approx(0.1)
    # and that cap then carries all 12 final runs with 4 in flight, each spending its F
    lp2.runner.final_run_budget_usd = 0.1
    lp2.guard.floor_usd = 0.0
    lp2._run_set("final", "H0", lp2.h("H0"), lp2.state["split"]["test"], 3,
                 interleave_with=("current", lp2.h("incumbent")))  # fmt: skip
    assert len(read_jsonl(tmp_path / "r2" / "runs.jsonl")) == 12
    assert lp2.guard.spent <= lp2.guard.cap_usd + 1e-9


def test_precheck_leaves_room_for_every_try_in_flight(tmp_path):
    ds = _ParStub(call=0.2)
    lp = Loop(ds, _cfg(tmp_path / "run", **{**FULL, "cap_usd": 10.0, "parallel": 4,
                                             "est_run_usd": 0.1}))  # fmt: skip
    lp.guard.floor_usd = 1.0
    # 10 runs at $0.10 + 4 tails of (0.3 - 0.1) + 4 call bounds of 0.2 = 2.6 needed
    lp.guard.cap_usd = 1.0 + 2.6 + 0.001
    lp._precheck("ok", 10)
    lp.guard.cap_usd = 1.0 + 2.6 - 0.01
    with pytest.raises(BudgetStop):
        lp._precheck("too tight", 10)
    lp.parallel = 1  # serial: one tail + one call bound
    lp._precheck("serial fits", 10)


def test_dry_run_cap_math_with_parallel_tries():
    cfg = {"run_ceiling_usd": 0.75, "parallel": 1}
    row = {"agent_runs": 524, "final": 200}
    reserve = 95.64
    one = cap_needed_usd(row, 83.60, 0.15, cfg, 1.64, reserve)
    # the serial formula: spend before the last search run + its reservation + the reserve
    assert one == round(83.60 - 200 * 0.15 - 0.15 + 0.75 + 1.64 + reserve, 2)
    many = cap_needed_usd(row, 83.60, 0.15, {**cfg, "parallel": 16}, 1.64, reserve)
    assert many == round(83.60 - 200 * 0.15 - 16 * 0.15 + 16 * (0.75 + 1.64) + reserve, 2)
    # no reserve: the last runs of all
    assert cap_needed_usd(row, 10.0, 0.1, {**cfg, "parallel": 4}, 1.0, 0.0) == round(
        10.0 - 0.4 + 4 * 1.75, 2
    )


def test_concurrent_reservations_never_pass_the_cap(tmp_path):
    g = CostGuard(5.0, tmp_path / "ledger.jsonl")
    refused = []

    def worker(i):
        for j in range(20):
            try:
                r = g.reserve(f"w{i}-{j}", 0.7)
            except Exception:  # noqa: BLE001 - CapExceeded
                refused.append(1)
                time.sleep(0.001)
                continue
            time.sleep(0.001 * (i % 3))
            g.settle(r, 0.05 * (j % 3))

    ts = [threading.Thread(target=worker, args=(i,)) for i in range(16)]
    for t in ts:
        t.start()
    for t in ts:
        t.join()
    assert refused and g.spent <= 5.0 + 1e-9
    assert _ledger_max_committed(tmp_path / "ledger.jsonl") <= 5.0 + 1e-9
    assert not g.open


# ---- 4) grade slots -------------------------------------------------------------------------
class _GradeAd:
    def __init__(self):
        self.active = self.peak = 0
        self.lock = threading.Lock()
        self.envs = []

    def grade(self, task, workspace, answer):
        from pdrl_bench.ext_common.adapter import Grade

        with self.lock:
            self.active += 1
            self.peak = max(self.peak, self.active)
            self.envs.append(dict(getattr(self, "grader_env", None) or {}))
        time.sleep(0.05)
        with self.lock:
            self.active -= 1
        return Grade(passed=True, score=1.0, detail={})


def _grade_ds(tmp_path, monkeypatch, slots):
    monkeypatch.setenv("PDRL_LOCK_DIR", str(tmp_path / "locks"))
    ds = object.__new__(ExtDataset)
    ds.benchmark = "sganalog"
    ds.grade_concurrency = 1
    ds.grade_slots = 1
    ds.ad = _GradeAd()
    ds._tasks = {f"x{i}": object() for i in range(12)}
    ds.set_grade_slots(slots)
    return ds


def _grade_all(ds, tmp_path):
    out = []

    def one(i):
        out.append(ds.grade(f"x{i}", tmp_path, ""))

    ts = [threading.Thread(target=one, args=(i,)) for i in range(12)]
    for t in ts:
        t.start()
    for t in ts:
        t.join()
    return out


def test_grade_slots_limit_concurrency_host_wide(tmp_path, monkeypatch):
    ds = _grade_ds(tmp_path, monkeypatch, 3)
    gs = _grade_all(ds, tmp_path)
    assert ds.ad.peak == 3
    assert all(e == GRADER_THREAD_ENV for e in ds.ad.envs)
    assert GRADER_THREAD_ENV["OMP_NUM_THREADS"] == "1"
    locks = [g.detail["_pdrl_grade_lock"] for g in gs]
    assert {lk["concurrency"] for lk in locks} == {3} and {lk["slot"] for lk in locks} <= {0, 1, 2}


def test_one_grade_slot_is_the_serial_lock(tmp_path, monkeypatch):
    ds = _grade_ds(tmp_path, monkeypatch, 1)
    gs = _grade_all(ds, tmp_path)
    assert ds.ad.peak == 1
    assert all(e == {} for e in ds.ad.envs)  # the caller's env, as every recorded run
    assert all(set(g.detail["_pdrl_grade_lock"]) == {"concurrency", "waited_s"} for g in gs)
    assert (tmp_path / "locks" / "grade-sganalog.lock").is_file()
    with pytest.raises(ValueError):
        ds.set_grade_slots(0)


def test_grade_slots_are_shared_with_other_holders(tmp_path, monkeypatch):
    ds = _grade_ds(tmp_path, monkeypatch, 2)
    d = tmp_path / "locks"
    d.mkdir(parents=True, exist_ok=True)
    held = [open(d / "grade-sganalog.lock", "a"), open(d / "grade-sganalog.slot1.lock", "a")]
    for f in held:  # another process holds both slots
        fcntl.flock(f, fcntl.LOCK_EX)

    def release():
        time.sleep(0.4)
        fcntl.flock(held[1], fcntl.LOCK_UN)

    threading.Thread(target=release).start()
    g = ds.grade("x0", tmp_path, "")
    lk = g.detail["_pdrl_grade_lock"]
    assert lk["slot"] == 1 and lk["waited_s"] >= 0.3
    for f in held:
        f.close()


def test_grader_subprocess_gets_the_one_thread_env(monkeypatch):
    from pdrl_bench.analogcoder.adapter import _run_group

    monkeypatch.delenv("OMP_NUM_THREADS", raising=False)
    code = "import os; print(os.environ.get('OMP_NUM_THREADS'), os.environ.get('PATH') is not None)"
    r = _run_group([sys.executable, "-c", code], 30, dict(GRADER_THREAD_ENV))
    assert r.stdout.split() == ["1", "True"]
    r = _run_group([sys.executable, "-c", code], 30)
    assert r.stdout.split() == ["None", "True"]


# ---- 5) shared process env, serial fallback, stage-0 -------------------------------------
def test_shared_env_overlaps_equal_overrides_and_restores(monkeypatch):
    monkeypatch.delenv("PDRL_T_X", raising=False)
    order = []
    with SHARED_ENV.apply({"PDRL_T_X": "a"}):
        with SHARED_ENV.apply({"PDRL_T_X": "a"}):  # equal overrides share the application
            assert os.environ["PDRL_T_X"] == "a"

        def other():
            with SHARED_ENV.apply({"PDRL_T_X": "b"}):  # waits until "a" is released
                order.append(os.environ["PDRL_T_X"])

        t = threading.Thread(target=other)
        t.start()
        time.sleep(0.1)
        assert order == [] and os.environ["PDRL_T_X"] == "a"
    t.join()
    assert order == ["b"] and "PDRL_T_X" not in os.environ


def test_runner_that_is_not_parallel_safe_runs_serial(tmp_path):
    ds = _ParStub(safe=False)
    lp, res, out = _run(tmp_path, "run", ds, cap_usd=50.0, parallel=4)
    assert lp.parallel == 1 and ds.peak == 1 and res["status"] == "complete"
    ev = [e for e in read_jsonl(out / "events.jsonl") if e.get("phase") == "parallel"]
    assert ev and ev[0]["status"] == "serial" and ev[0]["parallel_requested"] == 4


def test_parallel_must_be_positive(tmp_path):
    with pytest.raises(ValueError):
        Loop(_ParStub(), _cfg(tmp_path / "run", **{**FULL, "parallel": 0}))


def test_failed_stage0_probe_fails_every_later_run_closed():
    from pdrl_bench.ext_common import isolation as iso

    r = object.__new__(BareExtRunner)
    r._stage0_lock = threading.Lock()
    r.stage0 = {"ok": False, "error": "ngspice missing"}
    with pytest.raises(iso.IsolationError) as ei:
        r._stage0_tools()
    assert ei.value.pdrl_no_model_call is True


def test_halt_is_raised_for_the_earliest_failing_slot(tmp_path):
    ds = _ParStub(fail_slot=("final", "H0", "t2", 0), sleep=0.0)
    lp = Loop(ds, _cfg(tmp_path / "run", **{**FULL, "cap_usd": 50.0, "parallel": 3}))
    lp.stage_split()
    with pytest.raises(Halt) as ei:
        lp._run_set("final", "H0", lp.h("H0"), ["t1", "t2", "t3", "t4"], 2)
    assert "t2" in str(ei.value)
    rows = _rows(tmp_path / "run")
    assert ("final", "H0", "t1", 0) in [(r[1], r[2], r[3], r[4]) for r in rows]


# ---- 6) the $0 grade-parallel oracle re-check, the dry run and the entry script ------------
REPO = Path(__file__).resolve().parents[1]


def test_oracle_all_grade_parallel_pass_compares_verdicts(tmp_path, monkeypatch):
    import importlib.util

    import pdrl_loop.adapters as adapters

    class _DS:
        benchmark = "fakebench"
        default_exclude: list = []
        slice_spec = None
        grade_concurrency = 1

        def __init__(self, flip=()):
            self.flip, self.slots, self.active, self.peak = set(flip), None, 0, 0
            self.lock = threading.Lock()

        def set_grade_slots(self, n):
            self.slots = n

        def all_ids(self):
            return ["a", "b", "c", "d"]

        def oracle_check(self, ref, work):
            with self.lock:
                self.active += 1
                self.peak = max(self.peak, self.active)
            time.sleep(0.05)
            with self.lock:
                self.active -= 1
            return {"passed": (ref != "b") ^ (ref in self.flip), "error": None}

    spec = importlib.util.spec_from_file_location(
        "_oracle_all", REPO / "fleet" / "remote" / "oracle_all.py"
    )
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    serial = _DS()
    monkeypatch.setattr(adapters, "make_dataset", lambda name, repo: serial)
    monkeypatch.setattr(sys, "argv", ["oracle_all.py", "ext:f", str(tmp_path), "--repo", "x"])
    assert mod.main() == 0 and serial.peak == 1  # serial reference: one at a time
    ref = tmp_path / "oracle_fakebench.json"
    for flip, same in (((), True), (("c",), False)):
        par = _DS(flip)
        monkeypatch.setattr(adapters, "make_dataset", lambda name, repo, d=par: d)
        out = tmp_path / f"gp{len(flip)}"
        monkeypatch.setattr(sys, "argv", ["oracle_all.py", "ext:f", str(out), "--repo", "x",
                                          "--grade-slots", "4", "--compare-to", str(ref)])  # fmt: skip
        assert mod.main() == 0
        rec = json.loads((out / "oracle_fakebench.json").read_text())
        assert par.slots == 4 and rec["workers"] == 4 and par.peak > 1
        assert rec["verdicts_identical"] is same
        assert rec["verdict_diff"] == ([] if same else [{"task_ref": "c", "before": True, "now": False}])


def test_entry_script_picks_a_bigger_vm_for_parallel_tries():
    import shutil
    import subprocess

    bash = shutil.which("bash")
    if bash is None:
        pytest.skip("bash not installed")
    script = REPO / "scripts" / "run_experiment.sh"
    env = {**os.environ, "PDRL_PY_LOCAL": sys.executable}
    env.pop("PDRL_MACHINE_TYPE", None)

    def vm_line(*args):
        p = subprocess.run([bash, str(script), *args], capture_output=True, text=True, env=env,
                           cwd=REPO, timeout=120)  # fmt: skip
        assert p.returncode == 0, p.stderr
        return next(ln for ln in p.stdout.splitlines() if "create_vm.sh" in ln)

    paid = ("--cap", "45", "--yes-spend", "--print-only")
    assert "n2-standard-32" in vm_line("analogcoder", "screen", *paid, "--", "--parallel", "16")
    assert "n2-standard-16" in vm_line("analogcoder", "screen", *paid)
    assert "n2-standard-16" in vm_line("analogcoder", "paper", "--cap", "120", "--yes-spend",
                                       "--print-only")  # fmt: skip
    assert "n2-standard-64" in vm_line("analogcoder", "screen", *paid, "--machine", "n2-standard-64",
                                       "--", "--parallel", "16")  # fmt: skip


# ---- 7) review round: env snapshot lock, spooled runs in the final budget, torn spool -----
def test_env_changes_and_snapshots_share_one_lock(monkeypatch):
    from pdrl_bench.ext_common import env as ext_env

    monkeypatch.delenv("PDRL_T_Y", raising=False)
    got = []
    with ext_env.ENV_LOCK:  # a snapshot in progress: an overlapping run's env change waits

        def change():
            with SHARED_ENV.apply({"PDRL_T_Y": "1"}):
                got.append(os.environ.get("PDRL_T_Y"))

        t = threading.Thread(target=change)
        t.start()
        time.sleep(0.1)
        assert got == [] and "PDRL_T_Y" not in ext_env.environ_snapshot()
    t.join()
    assert got == ["1"] and "PDRL_T_Y" not in os.environ


def test_final_budget_does_not_charge_spooled_runs_again(tmp_path):
    kw = {**FULL, "final_reserve_run_usd": 0.1, "parallel": 4}
    lp = Loop(_ParStub(call=0.2), _cfg(tmp_path / "run", **{**kw, "cap_usd": 50.0}))
    lp.stage_split()
    lp.state["incumbent"] = lp.state["H0"]
    test = lp.state["split"]["test"]
    from pdrl_loop.util import sha256_obj

    h0 = lp.h("H0")
    for rep in range(3):
        rid = sha256_obj(["final", "H0", test[0], rep, h0.sha])[:16]
        lp._spooled[rid] = {"run_id": rid}
    # 12 final runs, 3 of them spooled: 9 x F + 4 call bounds
    lp.guard.cap_usd = 9 * 0.1 + 4 * 0.2 + 0.001
    assert lp._final_budget(test) == pytest.approx(0.1)


def test_a_torn_spool_line_is_skipped_on_resume(tmp_path):
    out = tmp_path / "run"
    out.mkdir()
    good = {"run_id": "abc", "stage": "final"}
    (out / "runs_unordered.jsonl").write_text(json.dumps(good) + "\n" + '{"run_id": "de')
    lp = Loop(_ParStub(), _cfg(out, **{**FULL, "cap_usd": 50.0}))
    assert lp._spooled == {"abc": good}
