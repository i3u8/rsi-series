"""One PD-RL iteration: split -> h0 -> jury -> fix -> dispose -> final -> results.

Every artifact lands in the run dir (``--out``; the run store layout is
``<runs_root>/<run_id>/``):
  manifest.json / events.jsonl / calls.jsonl / stage_markers.log   (tracking.py contract)
  split.json            seeded split + sha256 (val/test registered BEFORE any agent run;
                        the search split is then drawn from tasks H0 fails, see stage_h0)
  harness/H0/, H1/ ...  harness versions (+ H1.diff)
  runs.jsonl            one record per agent run (all stages), in (rep, task, arm) slot order
                        whatever ``parallel`` is
  runs_unordered.jsonl  parallel tries only: each run as it finishes (crash safety; a resume
                        commits a run found only here to runs.jsonl without paying again)
  transcripts/raw|stripped|session/   raw stream, jury view, the CLI's own session JSONL
  grader/               grader detail / verifier logs per run (never shown to a model)
  jury/raw/<vendor>.txt raw judge replies; jury.json = findings + 2-of-3 agreement
  fix.json, fix_leak_check.json, harness/H1.diff   (+ a "leak_check" event)
  ab_report.json        criteria (+hash, written BEFORE the A/B), runs, decision  (+ "ab" events)
  results.json          per-run cost / tokens by class / wall / route / model / effort + totals;
                        key "results" (stage results): the paired H0 vs H-PD final with CIs
  results.md            the final as a table (results.py)
  ledger.jsonl          every cost-guard event;  halts.jsonl  every clean halt
  state.json            stage completion (re-running with the same --out resumes; a resumed
                        stage reuses every run already in runs.jsonl, "reuse" events)

Any runner error (IsolationError included) is a CLEAN HALT: the stage is closed with its
error class, message and traceback path, results.json and the manifest are still
written, and the run dir is synced.
"""

from __future__ import annotations

import json
import os
import platform
import random
import shutil
import sys
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from pdrl_loop import __version__
from pdrl_loop.adapters import batch_jury_snippets, jury_view, route_for
from pdrl_loop.behaviour import (
    MATCH_TIMEOUT_S,
    SPEC_MATCHED_NOTHING,
    SPEC_UNVALIDATED,
    ignored_note,
    tool_excerpts,
    validate_on,
)
from pdrl_loop.behaviour import followed as behaviour_followed
from pdrl_loop.behaviour import summarize as behaviour_summary
from pdrl_loop.cost import (
    CapExceeded,
    CostGuard,
    FloorReached,
    OverspendStop,
    call_bound_usd,
    load_prices,
    usd,
)
from pdrl_loop.findings import seat_health
from pdrl_loop.fixer import FIXER_MODEL, make_fake_fixer, propose
from pdrl_loop.full_loop import FUNCTIONAL_LABEL, FullMethodMixin
from pdrl_loop.harness import Harness
from pdrl_loop.infra import (
    INFRA_RETRIES,
    effective,
    infra_reason,
    is_infra,
    pair_runs,
)
from pdrl_loop.jury import (
    JUDGE_MODELS,
    QUORUM,
    SEAT_MAX_TOKENS,
    SEATS,
    agree,
    build_prompt,
    call_judges,
    fake_judge_reply,
    floor_refused,
    merge_quorum_retry,
    parse_seat_tokens,
    seat_max_tokens,
)
from pdrl_loop.llm import LLM, FakeLLM
from pdrl_loop.plan import parallel_of
from pdrl_loop.results import FULL_BENCHMARK_LABEL
from pdrl_loop.skill_audit import candidate_context
from pdrl_loop.stats import (
    control_protected,
    criteria,
    criteria_hash,
    decide,
    protected_tasks,
)
from pdrl_loop.tracking import agent_calls_from_lines, price_call, sum_calls
from pdrl_loop.util import append_jsonl, now, read_jsonl, safe, sha256_obj, write_json

#: Output cap per call when the config sets none (= adapters.ext.EXT_MAX_OUTPUT_TOKENS).
EXT_MAX_OUTPUT_TOKENS = 32000

STAGES = ("split", "h0", "jury", "fix", "dispose", "final", "results")
#: Stages that spend on the search for a better harness. While they run, the cost guard keeps
#: the final-stage reserve back (CostGuard.floor_usd); reaching it is a clean budget stop.
SEARCH_STAGES = ("h0", "jury", "fix", "dispose")
#: Stages of a --screen-only run: H0 screening of every eligible task, nothing after.
SCREEN_ONLY_STAGES = ("split", "h0")


def stratified_split(
    order: list[str], n_val: int, n_test: int, cat_of, rng: random.Random
) -> tuple[list[str], list[str], list[str], dict]:
    """Seeded stratified val / test / rest assignment. Tasks are grouped by stratum (cat_of),
    shuffled within each stratum, laid out stratum by stratum, then dealt to val / test / rest
    in proportion to their sizes (largest deficit first, ties test > val > rest), so each
    stratum is split about in proportion. ``rest`` (the search candidates) is interleaved
    round robin across strata. Returns (val, test, rest, record)."""
    groups: dict[str, list[str]] = {}
    for t in order:
        groups.setdefault(str(cat_of(t) or "-"), []).append(t)
    seq = []
    for g in sorted(groups):
        ts = sorted(groups[g])
        rng.shuffle(ts)
        groups[g] = ts
        seq += ts
    n = len(seq)
    quota = {"test": n_test, "val": n_val, "rest": max(0, n - n_val - n_test)}
    got = {k: 0 for k in quota}
    out: dict[str, list[str]] = {k: [] for k in quota}
    prio = {"test": 0, "val": 1, "rest": 2}
    for i, t in enumerate(seq):
        open_ = [k for k in quota if got[k] < quota[k]]
        if not open_:
            break
        k = max(open_, key=lambda k: (quota[k] * (i + 1) / n - got[k], -prio[k]))
        out[k].append(t)
        got[k] += 1
    by_g = {g: [t for t in groups[g] if t in set(out["rest"])] for g in sorted(groups)}
    rest = []
    while any(by_g.values()):
        for g in sorted(by_g):
            if by_g[g]:
                rest.append(by_g[g].pop(0))
    cat = {t: str(cat_of(t) or "-") for t in seq}
    rec = {
        "by": "category",
        "rule": "seeded shuffle within stratum, proportional deal (largest deficit)",
        "strata": {g: len(v) for g, v in sorted(groups.items())},
        "counts": {
            k: {g: sum(1 for t in v if cat[t] == g) for g in sorted(groups)}
            for k, v in (("val", out["val"]), ("test", out["test"]), ("rest", rest))
        },
    }
    return out["val"], out["test"], rest, rec


def screen_test_draw(pool: list[str], n_test: int, seed: int, cat_of=None):
    """Split mode screen, step 1: the seeded test draw (stratified when ``cat_of``); the rest is
    screened. Returns (test, rest, strat record or None)."""
    rng = random.Random(seed)
    order = sorted(pool)
    rng.shuffle(order)
    if cat_of is not None:
        _v, test, rest, strat = stratified_split(order, 0, n_test, cat_of, rng)
        return test, rest, strat
    return order[:n_test], order[n_test:], None


#: Split mode prior: the rule recorded in split.json (and pre-registered).
PRIOR_SPLIT_RULE = (
    "every oracle-valid task's stratum is its pass rate in the pre-registered prior H0 record "
    "of the same agent (passes / runs, 2 decimals; 'unknown' without a record); tasks are "
    "shuffled with the seed within each stratum and laid out from the lowest pass rate up "
    "(unknown last), then dealt to test / val / search in proportion to their sizes (largest "
    "deficit first, ties test > val > search; loop.stratified_split): a systematic "
    "stratified deal, so every run of the rate-sorted list is split about 10:5:4 and the "
    "headroom tasks (pass rate < 1) reach every split; protected = the search + val tasks "
    "with prior pass rate 1 (both arms run them at k_ab in every A/B)"
)


def prior_stratum(by_task: dict, task: str) -> str:
    """A task's stratum: its prior H0 pass rate ("pass_rate 0.50"), "unknown" without a
    record. The names sort from the lowest rate up, unknown last (stratified_split lays the
    strata out in name order)."""
    v = by_task.get(task) or {}
    n, p = int(v.get("n") or 0), int(v.get("passes") or 0)
    if n <= 0:
        return "unknown"
    return f"pass_rate {p / n:.2f}"


def prior_always_pass(by_task: dict, task: str) -> bool:
    v = by_task.get(task) or {}
    n = int(v.get("n") or 0)
    return n > 0 and int(v.get("passes") or 0) >= n


def prior_split(
    pool: list[str],
    n_search: int,
    n_val: int,
    n_test: int,
    seed: int,
    by_task: dict,
) -> dict:
    """Split mode prior (PRIOR_SPLIT_RULE): search / val / test stratified by the agent's
    prior H0 failure rate, protected = the always_pass tasks of search + val. Pure and
    seeded: the loop and the dry run call it with the same inputs and get the same split."""
    order = sorted(dict.fromkeys(pool))
    if len(order) < n_search + n_val + n_test or min(n_search, n_val, n_test) < 1:
        raise Halt(
            f"split: only {len(order)} oracle-valid tasks for search {n_search} / val "
            f"{n_val} / test {n_test} (split mode prior never shrinks)",
            error_class="SplitTooSmall",
        )
    rng = random.Random(seed)
    rng.shuffle(order)
    val, test, rest, strat = stratified_split(
        order, n_val, n_test, lambda t: prior_stratum(by_task, t), rng
    )
    strat = {**strat, "by": "prior_h0_failure_rate"}
    search, unused = rest[:n_search], rest[n_search:]
    protected = [t for t in search + val if prior_always_pass(by_task, t)]
    prior = {}
    for t in sorted(order):
        v = by_task.get(t) or {}
        n, p = int(v.get("n") or 0), int(v.get("passes") or 0)
        prior[t] = {
            "n": n,
            "passes": p,
            "pass_rate": round(p / n, 4) if n else None,
            "stratum": prior_stratum(by_task, t),
        }
    return {
        "search": search,
        "val": val,
        "test": test,
        "protected": protected,
        "unused": unused,
        "stratified": strat,
        "prior": prior,
    }


#: Split mode full_benchmark: the rule recorded in split.json (and pre-registered).
FULL_BENCHMARK_RULE = (
    "IN-SAMPLE, full-benchmark scoring (as MILO scores its benchmark): every oracle-valid "
    "task is in the final (test = the whole pool); search = check (val) = this agent's "
    "headroom tasks, i.e. every task with at least one failure in the pre-registered prior "
    "H0 record of the same agent; protected = n_protected of the always-pass tasks (every "
    "prior H0 run passed), the ones with the most prior runs first, ties in a seeded "
    "shuffle; tasks without a prior record are neither headroom nor protected (final "
    "only). The overlap of search / check / protected with the final is allowed only when "
    "the pinned pre-registration declares this mode."
)
#: The line a pre-registration document must carry to allow split mode full_benchmark.
FULL_BENCHMARK_MARKER = "Split mode: full_benchmark (in-sample)"


def full_benchmark_split(
    pool: list[str], n_protected: int, seed: int, by_task: dict
) -> dict:
    """Split mode full_benchmark (FULL_BENCHMARK_RULE). Pure and seeded: the loop and the
    dry run call it with the same inputs and get the same split. Halts (SplitTooSmall) with
    no headroom task or fewer always-pass tasks than ``n_protected``."""
    order = sorted(dict.fromkeys(pool), key=_task_key)
    prior, groups = {}, {"headroom": [], "always_pass": [], "no_prior": []}
    for t in order:
        v = by_task.get(t) or {}
        n, p = int(v.get("n") or 0), int(v.get("passes") or 0)
        g = "no_prior" if n <= 0 else "always_pass" if p >= n else "headroom"
        groups[g].append(t)
        prior[t] = {
            "n": n,
            "passes": p,
            "pass_rate": round(p / n, 4) if n else None,
            "group": g,
        }
    if not groups["headroom"]:
        raise Halt(
            "split (full_benchmark): no task with a prior H0 failure: nothing to search or "
            "check",
            error_class="SplitTooSmall",
        )
    if n_protected < 1 or len(groups["always_pass"]) < n_protected:
        raise Halt(
            f"split (full_benchmark): {len(groups['always_pass'])} always-pass task(s) for "
            f"{n_protected} protected (need 1 <= n_protected <= always-pass)",
            error_class="SplitTooSmall",
        )
    ap = list(groups["always_pass"])
    random.Random(seed).shuffle(ap)
    rank = {t: i for i, t in enumerate(ap)}
    chosen = sorted(ap, key=lambda t: (-prior[t]["n"], rank[t]))[:n_protected]
    protected = sorted(chosen, key=_task_key)
    return {
        "search": list(groups["headroom"]),
        "val": list(groups["headroom"]),
        "test": order,
        "protected": protected,
        "groups": groups,
        "prior": prior,
    }


#: Split mode held_out: the rule recorded in split.json (and pre-registered).
HELD_OUT_RULE = (
    "HELD-OUT design from the pre-registered prior H0 record of the same agent (a screen): "
    "headroom = tasks with at least one prior H0 failure, always-pass = every prior H0 run "
    "passed (tasks without a record are not used). The headroom tasks are dealt to the check "
    "split (val) and the test split stratified by prior pass rate (loop.stratified_split, "
    "seeded); search = check; test = the other n_test_headroom headroom tasks plus "
    "n_test_pass always-pass tasks (seeded shuffle); protected = n_protected further "
    "always-pass tasks (most prior runs first, ties seeded), never in the test split. No "
    "test task is ever searched, checked or protected."
)


def parse_held_out_test(v) -> tuple[int, int]:
    """``"10/10"`` (headroom / always-pass test tasks) -> (10, 10)."""
    try:
        h, p = (int(x) for x in str(v).split("/"))
    except ValueError as exc:
        raise ValueError(f"held_out_test {v!r}: want HEADROOM/PASS, e.g. 10/10") from exc
    if h < 1 or p < 0:
        raise ValueError(f"held_out_test {v!r}: need >= 1 headroom test task")
    return h, p


def held_out_split(
    pool: list[str],
    n_val: int,
    n_test_headroom: int,
    n_test_pass: int,
    n_protected: int,
    seed: int,
    by_task: dict,
) -> dict:
    """Split mode held_out (HELD_OUT_RULE). Pure and seeded: the loop, the dry run and
    prereg-check get the same split from the same inputs. Halts (SplitTooSmall) when the
    groups cannot fill the requested sizes (never shrunk)."""
    order = sorted(dict.fromkeys(pool), key=_task_key)
    prior, groups = {}, {"headroom": [], "always_pass": [], "no_prior": []}
    for t in order:
        v = by_task.get(t) or {}
        n, p = int(v.get("n") or 0), int(v.get("passes") or 0)
        g = "no_prior" if n <= 0 else "always_pass" if p >= n else "headroom"
        groups[g].append(t)
        prior[t] = {"n": n, "passes": p, "pass_rate": round(p / n, 4) if n else None, "group": g}
    if len(groups["headroom"]) < n_val + n_test_headroom or n_val < 1:
        raise Halt(
            f"split (held_out): {len(groups['headroom'])} headroom task(s) for check "
            f"{n_val} + test {n_test_headroom}",
            error_class="SplitTooSmall",
        )
    if len(groups["always_pass"]) < n_test_pass + n_protected:
        raise Halt(
            f"split (held_out): {len(groups['always_pass'])} always-pass task(s) for test "
            f"{n_test_pass} + protected {n_protected}",
            error_class="SplitTooSmall",
        )
    rng = random.Random(seed)
    hr = list(groups["headroom"])
    rng.shuffle(hr)
    val, test_h, rest_h, strat = stratified_split(
        hr, n_val, n_test_headroom, lambda t: prior_stratum(by_task, t), rng
    )
    ap = list(groups["always_pass"])
    rng.shuffle(ap)
    test_p = ap[:n_test_pass]
    left = ap[n_test_pass:]
    rank = {t: i for i, t in enumerate(left)}
    protected = sorted(left, key=lambda t: (-prior[t]["n"], rank[t]))[:n_protected]
    key = _task_key
    val, test_h, test_p = sorted(val, key=key), sorted(test_h, key=key), sorted(test_p, key=key)
    used = set(val) | set(test_h) | set(test_p) | set(protected)
    return {
        "search": list(val),
        "val": list(val),
        "test": sorted(test_h + test_p, key=key),
        "protected": sorted(protected, key=key),
        "unused": [t for t in order if t not in used],
        "groups": groups,
        # the final's breakdown: the test split by prior group
        "test_groups": {"headroom": test_h, "always_pass": test_p},
        "stratified": {**strat, "by": "prior_h0_failure_rate (headroom tasks only)"},
        "prior": prior,
    }


def _task_key(t: str):
    """Natural order of task ids (p2 before p10)."""
    import re

    return [int(x) if x.isdigit() else x for x in re.split(r"(\d+)", str(t))]


def full_benchmark_allowed(cfg: dict) -> bool:
    """Split mode full_benchmark may overlap search / check / protected with the final only
    under a pinned pre-registration (path + sha256, not refused) known to declare the mode
    (``declares_full_benchmark`` True): read from the document when it is here, else (the VM
    ships only the loop) vouched for by a shipped config that pins the same document
    (cli.prereg_record; prereg-check verified it on the Mac and a test pins it)."""
    pr = cfg.get("prereg") or {}
    return bool(
        cfg.get("split_mode") == "full_benchmark"
        and pr.get("sha256")
        and pr.get("path")
        and not pr.get("refused")
        and pr.get("declares_full_benchmark") is True
    )


def _round_of(tag: str | None) -> int:
    """The round of an A/B stage or fixer tag: "dispose" / None -> 1, "dispose_r2c1" /
    "r2c1" -> 2."""
    import re

    m = re.search(r"(?:^|_)r(\d+)c\d+$", tag or "")
    return int(m.group(1)) if m else 1


def check_overlap(split: dict, *, smoke: bool, full_benchmark: bool = False) -> None:
    """The held-out test split never shares a task with search / val / protected, except in a
    --smoke run (one task reused everywhere; its results say: pipeline check, no claim) and in
    a pre-registered full-benchmark run (``full_benchmark``: the caller has checked
    full_benchmark_allowed; its results say in-sample). A full-benchmark split still has its
    shape: search = val, protected distinct from val, every task in the final."""
    if smoke:
        return
    if full_benchmark:
        val, prot = list(split.get("val") or []), set(split.get("protected") or [])
        test = set(split.get("test") or [])
        bad = []
        if list(split.get("search") or []) != val or not val:
            bad.append("search must equal the (non-empty) check split")
        if prot & set(val):
            bad.append(f"protected {sorted(prot & set(val))} also in the check split")
        if not (set(val) | prot) <= test:
            bad.append("every searched, checked or protected task must be in the final")
        if bad:
            raise Halt(
                "split (full_benchmark): " + "; ".join(bad), error_class="SplitOverlap"
            )
        return
    test = set(split.get("test") or [])
    shared = sorted(
        test
        & set(
            (split.get("search") or [])
            + (split.get("val") or [])
            + (split.get("protected") or [])
        )
    )
    if shared:
        raise Halt(
            f"split: test task(s) {shared} also in search/val/protected; only --smoke allows that",
            error_class="SplitOverlap",
        )


#: Statistical floors of a FULL run (independent review 2026-11-07); smoke runs are exempt.
FULL_FLOORS = {"n_test": 10, "k_final": 3, "k_ab": 5}
FULL_MAX_TOLERANCE = 0.2


def check_floors(cfg: dict) -> list[str]:
    """Violations of the full-run floors (profile ``full*`` and not --smoke); [] when none."""
    if cfg.get("smoke") or not str(cfg.get("profile") or "").startswith("full"):
        return []
    bad = [
        f"{k} {cfg.get(k)} < {v}"
        for k, v in FULL_FLOORS.items()
        if int(cfg.get(k) or 0) < v
    ]
    if float(cfg.get("tolerance") or 0.0) > FULL_MAX_TOLERANCE + 1e-9:
        bad.append(f"tolerance {cfg.get('tolerance')} > {FULL_MAX_TOLERANCE}")
    if cfg.get("split_mode") == "smoke":
        bad.append("split_mode smoke in a full profile")
    if (
        cfg.get("split_mode") == "full_benchmark"
        and int(cfg.get("n_protected") or 0) < 1
    ):
        bad.append(
            "split_mode full_benchmark without a protected task (n_protected < 1)"
        )
    return bad


def fit_sizes(req: dict, n_pool: int) -> dict:
    """Shrink requested split sizes to an oracle-valid pool of ``n_pool`` tasks: one task at a
    time, round robin test -> val -> search -> protected, never above the request."""
    got = {k: 0 for k in req}
    order = [k for k in ("test", "val", "search", "protected") if k in req]
    left = n_pool
    while left > 0 and any(got[k] < req[k] for k in order):
        for k in order:
            if left > 0 and got[k] < req[k]:
                got[k] += 1
                left -= 1
    return got


#: Why a round has no fixer call (fix.json "skipped", events "skipped_<key>").
SKIP_REASONS = {
    "no_consensus": "no 2-of-3 jury agreement on a finding class",
    "no_failures": "no failed search run (infra errors excluded): nothing for the jury "
    "to explain, no jury call",
    "jury_quorum_failed": "fewer than 2 of the 3 jury seats answered, also after a retry",
    "jury_uncalibrated": "fewer than 2 calibrated seats answered (full method: only calibrated "
    "judges count) and no outside high-severity issue was confirmed in-house",
}


class BudgetStop(RuntimeError):
    """The search reached the budget kept back for the final stage (or cannot afford its next
    step): it stops cleanly, and the final and results stages run with what was accepted."""

    error_class = "BudgetStop"


class SmokeStop(RuntimeError):
    """A --smoke run that cannot exercise every stage (e.g. no screened candidate failed H0):
    it stops before spending more and is reported ``incomplete_smoke`` with the reason."""

    error_class = "SmokeStop"

    def __init__(self, reason: str, detail: str) -> None:
        super().__init__(f"{reason}: {detail}")
        self.reason = reason


#: Default number of candidate tasks a --smoke run screens at k=1 for an H0 failure.
SMOKE_SCREEN_MAX = 3


def run_identity(agent: str | None) -> dict:
    """What an H0 run's outcome depends on besides the model: the agent under test, the
    runner's driver and the start harness (select_start_harness's name). prior_h0 keys on it,
    so a bare-CLI H0 failure is never taken as an Aida+ H0 failure (or the reverse)."""
    agent = agent or "bare"
    if agent != "bare":
        return {"agent": agent, "driver": "product", "start": f"product-{agent}"}
    return {
        "agent": "bare",
        "driver": "ext-bench-bare-claude-p",
        "start": "open-start-eda",
    }


def _keep_attempt_files(rec: dict, attempt: int) -> None:
    """Rename an infra attempt's transcript / grader files (suffix ``.infra<attempt>``) so the
    retry, which writes the same names, never overwrites them; the record points at the new
    names."""
    for key in ("transcript_raw", "transcript_stripped", "grader_log"):
        p = rec.get(key)
        if p and Path(p).is_file():
            q = Path(f"{p}.infra{attempt}")
            Path(p).replace(q)
            rec[key] = str(q)
    sess = []
    for p in rec.get("transcript_session") or []:
        if Path(p).is_file():
            q = Path(f"{p}.infra{attempt}")
            Path(p).replace(q)
            sess.append(str(q))
    if sess:
        rec["transcript_session"] = sess
    d = rec.get("grader_log_dir")  # harbor: the trial's verifier output, a directory
    if d and Path(d).is_dir():
        q = Path(f"{d}.infra{attempt}")
        if q.exists():
            shutil.rmtree(q)
        Path(d).replace(q)
        rec["grader_log_dir"] = str(q)


class _PreCallError(Exception):
    """A runner exception before any model call (retried as an infra error; ``halt`` is
    raised once the retries are spent)."""

    def __init__(self, halt: "Halt") -> None:
        super().__init__(str(halt))
        self.halt = halt


class Halt(RuntimeError):
    def __init__(
        self,
        msg: str,
        *,
        error_class: str | None = None,
        traceback_path: str | None = None,
    ) -> None:
        super().__init__(msg)
        self.error_class = error_class
        self.traceback_path = traceback_path


#: Fixer attempt errors that are cost-guard refusals made BEFORE any model call (FloorReached,
#: the final-stage reserve, is a budget stop and handled on its own).
GUARD_REFUSALS = ("OverspendStop", "CapExceeded")


def _guard_refused(error) -> bool:
    return str(error or "").startswith(GUARD_REFUSALS)


def select_start_harness(ds, cfg: dict) -> dict:
    """The plan's v3.1 start harness: our own open harness everywhere (no MILO code).
    EDA: the ext-bench bare ``claude -p`` driver with the neutral system prompt. Recorded in
    every manifest."""
    agent = cfg.get("agent") or "bare"
    if agent != "bare":
        return {
            "used": f"product chat path, agent {agent} (agent-package harness)",
            "name": f"product-{agent}",
            "agent": agent,
            "reason": "the product agent under test; H0 = the pristine agent_packages tree",
        }
    return {
        "used": "ext-bench bare claude -p driver",
        "name": "open-start-eda",
        "reason": "plan v3.1: own open start harness; MILO base not used (CC BY-NC-ND)",
    }


class Loop(FullMethodMixin):
    def __init__(self, ds, cfg: dict, tracker=None) -> None:
        self.ds, self.cfg = ds, cfg
        self.tracker = tracker
        self.out = Path(cfg["out"])
        self.out.mkdir(parents=True, exist_ok=True)
        self.fake = bool(cfg["fake_model"])
        # a malformed per-seat judge cap fails here, at $0, not at the first jury
        parse_seat_tokens(cfg.get("judge_max_tokens_seat"))
        self.guard = CostGuard(
            cfg["cap_usd"],
            self.out / "ledger.jsonl",
            fake=self.fake,
            clear_overspend=bool(cfg.get("clear_overspend")),
        )
        self.state_path = self.out / "state.json"
        self.state = (
            json.loads(self.state_path.read_text())
            if self.state_path.is_file()
            else {"done": []}
        )
        self.runs_path = self.out / "runs.jsonl"
        # Resume: finished runs by run id (first record wins). Run ids are deterministic
        # (stage, arm, task, rep, harness sha), so a resumed stage reuses them instead of paying
        # for them again or overwriting their transcripts and grader files.
        self.finished: dict[str, dict] = {}
        for r in read_jsonl(self.runs_path) if self.runs_path.is_file() else []:
            if r.get("run_id"):
                self.finished.setdefault(r["run_id"], r)
        # Parallel tries write each finished run here first and commit it to runs.jsonl in slot
        # order; a run found only here (the process died before its commit) is committed on
        # resume, never paid for again.
        self.spool_path = self.out / "runs_unordered.jsonl"
        self._spooled: dict[str, dict] = {}
        for r in self._read_spool():
            rid = r.get("run_id")
            if rid and rid not in self.finished:
                self._spooled.setdefault(rid, r)
        #: guards self.state and state.json against writes from parallel tries
        self._state_lock = threading.RLock()
        #: per worker thread: the run records of the slot it is running (parallel tries)
        self._tls = threading.local()
        self.t0 = time.monotonic()
        self.start = select_start_harness(ds, cfg)
        self.terms = ds.leak_terms()
        self.prices = load_prices()
        self.runner = ds.runner(fake=self.fake, out=self.out, guard=self.guard, cfg=cfg)
        if self.fake:
            fixer_reply = make_fake_fixer(
                sorted(self.terms.ids)[0] if self.terms.ids else None
            )

            def responder(role, prompt):
                from pdrl_loop import calibration, findings, staging

                if role == "fixer":
                    return fixer_reply(role, prompt)
                if role.startswith("calib-"):
                    return calibration.fake_reply(role, prompt)
                if role.startswith("confirm-"):
                    return findings.fake_confirm_reply(role, prompt)
                if role.startswith("synth-"):
                    return staging.fake_reply(role, prompt)
                if "For each concrete issue that cost a failing run" in prompt:
                    return findings.fake_reply(role, prompt)
                return fake_judge_reply(role, prompt)

            self.llm = FakeLLM(self.guard, responder, tracker=tracker)
        else:
            self.llm = LLM(
                self.guard,
                route=cfg["judge_route"],
                or_provider=cfg["or_provider"],
                tracker=tracker,
            )
        self.parallel = self._resolve_parallel()
        self.grade_slots = self._resolve_grade_slots()
        if self.fm:
            self._fm_restore_variants()
        if tracker:
            tracker.update_manifest(
                parallel=self.parallel,
                parallel_requested=parallel_of(cfg),
                grade_slots=self.grade_slots,
            )

    # ---- parallel tries ----------------------------------------------------
    def _read_spool(self) -> list[dict]:
        """The spool's records; a line that does not parse (the process was killed mid-write)
        is skipped: that run is simply not reused (its reservation stays charged in full)."""
        if not self.spool_path.is_file():
            return []
        out = []
        for ln in self.spool_path.read_text(errors="replace").splitlines():
            if not ln.strip():
                continue
            try:
                rec = json.loads(ln)
            except ValueError:
                continue
            if isinstance(rec, dict):
                out.append(rec)
        return out

    def _resolve_parallel(self) -> int:
        """Tries run at once within a stage (config ``parallel``, default 1 = serial). A runner
        that does not declare ``parallel_safe`` runs serial whatever the config says (event)."""
        n = parallel_of(self.cfg)  # ValueError below 1
        if n > 1 and not getattr(self.runner, "parallel_safe", False):
            if self.tracker:
                self.tracker.event(
                    stage="setup",
                    phase="parallel",
                    status="serial",
                    parallel_requested=n,
                    reason=f"runner {type(self.runner).__name__} is not parallel-safe",
                )
            return 1
        # a runner bounded by its host (harbor: CPU / RAM / Docker disk per try) caps it (event)
        cap = getattr(self.runner, "max_parallel", None)
        if n > 1 and callable(cap):
            m = max(1, int(cap()))
            if m < n:
                if self.tracker:
                    self.tracker.event(
                        stage="setup",
                        phase="parallel",
                        status="clamped",
                        parallel_requested=n,
                        parallel=m,
                        reason=f"runner {type(self.runner).__name__}: host holds {m} tries",
                    )
                return m
        return n

    def _resolve_grade_slots(self) -> int | None:
        """Host-wide grade slots of a benchmark whose grading is limited (adapters.ext
        GRADE_CONCURRENCY): config ``grade_slots``; else, with parallel tries, one per CPU
        (``PDRL_GRADE_SLOTS`` overrides that default); else 1, the serial lock of every recorded
        run. None for a dataset without grade slots."""
        if (
            not hasattr(self.ds, "set_grade_slots")
            or getattr(self.ds, "grade_concurrency", None) != 1
        ):  # grading is not limited for this benchmark
            return None
        from pdrl_loop.adapters.ext import GRADE_SLOTS_ENV

        n = self.cfg.get("grade_slots")
        if n is None and self.parallel > 1 and not os.environ.get(GRADE_SLOTS_ENV):
            n = os.cpu_count() or 1
        if n is not None:
            self.ds.set_grade_slots(int(n))
        return int(getattr(self.ds, "grade_slots", 1) or 1)

    def _in_flight(self, n_runs: int) -> int:
        """How many of ``n_runs`` tries can be in flight at once (each holds its own reservation:
        its ceiling + one call bound)."""
        return min(int(self.parallel), int(n_runs)) if n_runs > 0 else 0

    # ---- plumbing --------------------------------------------------------
    def _save_state(self):
        with self._state_lock:
            write_json(self.state_path, self.state)

    def _done(self, stage):
        return stage in self.state["done"]

    def _mark(self, stage, **kw):
        with self._state_lock:
            if stage not in self.state["done"]:
                self.state["done"].append(stage)
            self.state.update(kw)
            self._save_state()

    def h(self, key) -> Harness:
        return Harness(Path(self.state[key]))

    def _multi(self) -> bool:
        """More than one round or more than one candidate per round (the full-run profile)."""
        return (
            int(self.cfg.get("rounds") or 1) > 1
            or int(self.cfg.get("max_candidates") or 1) > 1
        )

    def _final_reserve(self) -> float:
        """USD kept back for the final stage while the search runs: 2 arms x test tasks x
        k_final x the fixed final per-run ceiling (``final_reserve_run_usd``) + one worst-case
        call past a ceiling (``_call_reserve_usd``) for EVERY final run that can be in flight at
        once (min(parallel, final runs); 1 when serial). 0 without that option, and under a $0
        cap (a fake dry run keeps nothing)."""
        from pdrl_loop.plan import final_reserve_usd

        if (
            not self.cfg.get("final_reserve_run_usd")
            or self.guard.cap_usd <= 0
            or self.cfg.get("screen_only")
        ):
            return 0.0
        n_t = (self.state.get("sizes") or {}).get("test", self.cfg["n_test"])
        # one computation with the dry run (plan.final_reserve_usd)
        return final_reserve_usd(
            self.cfg, self._call_reserve_usd(), n_test=int(n_t), parallel=self.parallel
        )

    def _final_run_ceiling(self) -> float:
        """The FIXED per-run ceiling of every final-stage run, both arms: ``final_reserve_run_usd``
        (what the search keeps back per final run) capped at ``run_ceiling_usd``, else the run
        ceiling. Decided once; it never shrinks as the cap runs down."""
        ceiling = float(self.cfg["run_ceiling_usd"])
        per = self.cfg.get("final_reserve_run_usd")
        return min(ceiling, float(per)) if per else ceiling

    def _final_budget(self, test: list[str]) -> float:
        """The final stage's fixed per-run budget, reserved up front: every final run (both arms)
        gets the SAME ceiling F; the stage starts only when all of its runs not yet made fit at F
        (n_left x F + one call bound per run in flight, min(parallel, n_left), under the cap),
        else it is a budget stop with no final run (never a shrunken ceiling for the later
        runs). Kept in state, so a resume reuses F."""
        f = self.state.get("final_run_budget_usd")
        if f is None:
            f = self._final_run_ceiling()
            self.state["final_run_budget_usd"] = f
            self._save_state()
        if self.guard.cap_usd <= 0:  # a $0 fake run: nothing to reserve
            return float(f)
        h0, cur = self.h("H0"), self.h("incumbent")
        n_left = 0
        for rep in range(int(self.cfg["k_final"])):
            for task in test:
                for a, hz in (("H0", h0), ("current", cur)):
                    rid = sha256_obj(["final", a, task, rep, hz.sha])[:16]
                    # a spooled run (parallel tries) is committed on resume, never paid again
                    if rid not in self.finished and rid not in self._spooled:
                        n_left += 1
        call = self._call_reserve_usd()
        m = self._in_flight(n_left)
        need = n_left * float(f) + m * call
        left = self.guard.cap_usd - self.guard.committed
        if self.tracker:
            self.tracker.event(
                stage="final",
                phase="budget",
                status="ok" if left + 1e-9 >= need else "budget_stop",
                final_run_budget_usd=f,
                n_runs_left=n_left,
                in_flight=m,
                call_reserve_usd=round(call, 6),
                need_usd=round(need, 6),
                left_usd=round(left, 6),
                run_ceiling_usd=self.cfg["run_ceiling_usd"],
                cap_usd=self.guard.cap_usd,
                committed_usd=round(self.guard.committed, 6),
                final_reserve_usd=self._final_reserve(),
                budget_stop=bool(self.state.get("budget_stop")),
            )
        if left + 1e-9 < need:
            reason = (
                f"final: {n_left} run(s) at the fixed ${float(f):.4f} ceiling + {m} x the call "
                f"bound ${call:.4f} ({m} in flight) = ${need:.4f} > ${left:.4f} left under the "
                "cap; no final run "
                "(the ceiling is never shrunk, so both arms keep equal budgets)"
            )
            self.state["final_budget_stop"] = {"reason": reason, "at": now()}
            self._save_state()
            raise BudgetStop(reason)
        return float(f)

    def _est_run_usd(self) -> float:
        """Expected cost of one agent run for the search-step pre-check: the mean metered run
        cost so far, or ``est_run_usd`` from the config when larger or before any run."""
        costs = [
            float(r["cost_usd"])
            for r in self.finished.values()
            if r.get("cost_metered")
            and not r.get("no_model_call")
            and isinstance(r.get("cost_usd"), (int, float))
        ]
        mean = sum(costs) / len(costs) if costs else 0.0
        return max(mean, float(self.cfg.get("est_run_usd") or 0.0))

    def _call_reserve_usd(self) -> float:
        """What one agent run reserves on top of its ceiling (cost.call_bound_usd), from the
        runner when it says, else from the config's model and output cap ($0 for a fake run
        or an unpriced test model)."""
        f = getattr(self.runner, "call_reserve_usd", None)
        if callable(f):
            return float(f())
        if self.fake:
            return 0.0
        try:
            return call_bound_usd(
                self.cfg["model"],
                int(self.cfg.get("max_output_tokens") or EXT_MAX_OUTPUT_TOKENS),
                prices=self.prices,
            )
        except Exception:  # noqa: BLE001 - unpriced: the run's own reserve fails closed
            return 0.0

    def _judge_seat_tokens(self) -> dict:
        """Per-seat judge output caps: jury.SEAT_MAX_TOKENS, overridden by the config's
        ``judge_max_tokens_seat`` (``"kimi=32000"``)."""
        return {
            **SEAT_MAX_TOKENS,
            **parse_seat_tokens(self.cfg.get("judge_max_tokens_seat")),
        }

    def _jury_usd(self) -> float:
        """The search pre-check's allowance for one jury: per seat, the larger of
        ``est_llm_usd`` and the cost of its full output cap at its model's rate, twice (the
        call and its one answer-now retry, jury.call_judges). A raised seat cap raises this
        with it; the per-call reservation itself is the guard's worst case at that cap."""
        est = float(self.cfg.get("est_llm_usd") or 0.0)
        caps = self._judge_seat_tokens()
        total = 0.0
        for j in SEATS:
            mt = seat_max_tokens(j, int(self.cfg["judge_max_tokens"]), caps)
            try:
                out_usd = usd(JUDGE_MODELS[j], out=mt, prices=self.prices)
            except Exception:  # noqa: BLE001 - unpriced: the call itself is refused
                out_usd = 0.0
            total += 2 * max(est, out_usd)
        return total

    def _precheck(
        self, what: str, n_runs: int, n_llm: int = 0, jury_usd: float = 0.0
    ) -> None:
        """Before a search step: stop cleanly (BudgetStop) when its expected cost does not fit
        above the final-stage reserve, so no step is paid for that cannot finish. Only active
        with a final reserve (``final_reserve_run_usd``). ``jury_usd``: a jury in the step
        (``_jury_usd``), on top of ``n_llm`` other calls at ``est_llm_usd``."""
        if self.guard.floor_usd <= 0:
            return
        est = self._est_run_usd()
        # the last runs still reserve their full ceiling plus one call's worst case on top
        # (cost.call_bound_usd: the CLI checks its budget only after a call returns), so
        # leave room for that too: one such tail per run in flight (min(parallel, n_runs))
        m = self._in_flight(n_runs)
        call = self._call_reserve_usd() * m
        tail = max(0.0, float(self.cfg["run_ceiling_usd"]) - est) * m
        need = (
            n_runs * est
            + tail
            + call
            + n_llm * float(self.cfg.get("est_llm_usd") or 0.0)
            + float(jury_usd)
        )
        room = self.guard.search_headroom()
        if self.tracker:
            self.tracker.event(
                stage="budget",
                phase="precheck",
                status="ok" if room >= need else "stop",
                what=what,
                need_usd=round(need, 6),
                call_reserve_usd=round(call, 6),
                in_flight=m,
                headroom_usd=round(room, 6),
                floor_usd=self.guard.floor_usd,
                spent_usd=round(self.guard.spent, 6),
            )
        if room < need:
            raise BudgetStop(
                f"{what}: expected ${need:.2f} > ${room:.2f} left above the "
                f"${self.guard.floor_usd:.2f} final-stage reserve"
            )

    def _track_run(self, rec: dict) -> None:
        """calls.jsonl: one agent_run line + one agent_msg line per API message of the run."""
        if not self.tracker:
            return
        lines = []
        for p in rec.get("transcript_session") or []:
            lines += Path(p).read_text(errors="replace").splitlines()
        if not lines and rec.get("transcript_raw"):
            lines = Path(rec["transcript_raw"]).read_text(errors="replace").splitlines()
        msgs = agent_calls_from_lines(lines)
        # The CLI's run summary has no thinking count; the per-message usage does. Put the sum on
        # the run record so runs.jsonl and the results tables report thinking (else always 0).
        think = [
            m["tokens"].get("thinking")
            for m in msgs
            if m["tokens"].get("thinking") is not None
        ]
        tok = rec.get("tokens")
        if think and isinstance(tok, dict) and tok.get("thinking") is None:
            tok["thinking"] = sum(think)
        egress_ids = []
        if rec.get("egress_log") and Path(rec["egress_log"]).is_file():
            for e in read_jsonl(Path(rec["egress_log"])):
                if e.get("request_id"):
                    egress_ids.append(e["request_id"])
        for m in msgs:
            self.tracker.call(
                kind="agent_msg",
                role=f"agent:{rec['arm']}",
                model=m["model"],
                tokens=m["tokens"],
                cost_usd=None
                if self.fake
                else price_call(m["model"], m["tokens"], self.prices),
                latency_s=m["latency_s"],
                request_id=m["request_id"] or m["message_id"],
                message_id=m["message_id"],
                run_id_short=rec["run_id"],
                task=rec["task"],
                sidechain=m["sidechain"],
            )
        self.tracker.call(
            kind="agent_run",
            role=f"agent:{rec['arm']}",
            model=rec.get("model_actual") or rec.get("model"),
            is_total=bool(msgs),
            tokens=rec.get("tokens"),
            cost_usd=rec.get("cost_usd"),
            latency_s=rec.get("wall_s"),
            request_id=(msgs[0]["request_id"] if msgs else None),
            run_id_short=rec["run_id"],
            task=rec["task"],
            rep=rec["rep"],
            passed=rec["passed"],
            route=rec.get("route"),
            effort=rec.get("effort"),
            n_api_messages=len(msgs),
            egress_request_ids=egress_ids[:200],
            cost_metered=rec.get("cost_metered"),
            no_model_call=rec.get("no_model_call"),
            error=rec.get("error"),
            grade_error=rec.get("grade_error"),
        )

    def _grader_log(self, rec: dict) -> None:
        det = rec.get("grade_detail")
        if det is None:
            return
        stem = safe(f"{rec['stage']}__{rec['arm']}__{rec['task']}__r{rec['rep']}")
        p = self.out / "grader" / f"{stem}.json"
        write_json(
            p,
            {
                "run_id": rec["run_id"],
                "task": rec["task"],
                "passed": rec["passed"],
                "score": rec["score"],
                "grade_error": rec["grade_error"],
                "detail": det,
            },
        )
        rec["grader_log"] = str(p)

    def _run_one(self, stage, a, hz, task, rep) -> dict:
        """One slot (stage, arm, task, rep). An infra error (infra.infra_reason: grader error,
        no workspace copy, CLI / cage failure before any model call, or a runner-set
        ``infra_error``) is retried up to ``infra_retries`` times, each a fresh run under the
        cost guard; the last attempt is returned (still infra: excluded from the paired
        comparisons). A runner EXCEPTION before any model call is retried the same way and
        halts the run when it persists (a broken cage leaves nothing to compare)."""
        sp = self.state.get("split") or {}
        if (
            not self.cfg.get("smoke")
            and stage != "final"
            and task in set(sp.get("test") or [])
            and not (  # a declared full-benchmark run: its search / check / protected only
                full_benchmark_allowed(self.cfg)
                and task
                in set((sp.get("search") or []) + (sp.get("val") or []))
                | set(sp.get("protected") or [])
            )
            and not (  # a functional full-method run searches its one final task (no claim)
                self.cfg.get("split_mode") == "functional"
                and self.fm
                and task in set(sp.get("search") or [])
            )
        ):  # the held-out test split is run in the final stage only (smoke: pipeline check)
            raise Halt(
                f"{stage}: test task {task} outside the final stage (refused)",
                error_class="TestLeak",
            )
        base = sha256_obj([stage, a, task, rep, hz.sha])[:16]
        n_retry = int(self.cfg.get("infra_retries", INFRA_RETRIES))
        for attempt in range(n_retry + 1):
            rid = (
                base
                if attempt == 0
                else sha256_obj([stage, a, task, rep, hz.sha, "infra", attempt])[:16]
            )
            try:
                rec = self._attempt(stage, a, hz, task, rep, rid, attempt, base)
            except _PreCallError as exc:
                if attempt < n_retry:
                    self._infra_event(stage, a, task, rep, attempt, str(exc), rid)
                    continue
                raise exc.halt from None
            why = rec.get("infra_reason") if rec.get("infra_error") else None
            if not why or attempt >= n_retry:
                return rec
            self._infra_event(stage, a, task, rep, attempt, why, rid)
        return rec

    def _infra_event(self, stage, a, task, rep, attempt, why, rid) -> None:
        if self.tracker:
            self.tracker.event(
                stage=stage,
                phase="infra_retry",
                status="retry",
                agent_run_id=rid,
                task=task,
                arm=a,
                rep=rep,
                attempt=attempt,
                reason=str(why)[:300],
            )

    def _attempt(self, stage, a, hz, task, rep, rid, attempt, base) -> dict:
        prev = self.finished.get(rid)
        if prev is not None:  # resume: never re-run (or overwrite) a finished run
            if self.tracker:
                # agent_run_id, not run_id: the tracker's run_id is the loop run's id
                self.tracker.event(
                    stage=stage,
                    phase="reuse",
                    status="ok",
                    agent_run_id=rid,
                    task=task,
                    arm=a,
                    rep=rep,
                    passed=prev.get("passed"),
                )
            return dict(prev)
        spooled = self._spooled.pop(rid, None)
        if spooled is not None:  # finished by parallel tries, never committed: commit, not pay
            if self.tracker:
                self.tracker.event(
                    stage=stage,
                    phase="reuse",
                    status="ok",
                    agent_run_id=rid,
                    task=task,
                    arm=a,
                    rep=rep,
                    passed=spooled.get("passed"),
                    from_spool=True,
                )
            self._emit(spooled, spool=False)
            return spooled
        try:
            rec = self.runner.run(task, hz, stage=stage, arm=a, rep=rep)
        except FloorReached as exc:
            raise BudgetStop(f"{stage}: {exc}") from None
        except CapExceeded as exc:
            ecls = type(exc).__name__  # CapExceeded, or OverspendStop (budget stop)
            append_jsonl(
                self.out / "halts.jsonl",
                {
                    "t": now(),
                    "stage": stage,
                    "reason": str(exc),
                    "error_class": ecls,
                },
            )
            if isinstance(exc, OverspendStop):
                with self._state_lock:
                    self.state["overspend_stop"] = {
                        "stage": stage,
                        "reason": str(exc),
                        **(self.guard.overspend or {}),
                    }
                    self._save_state()
                raise Halt(
                    f"budget stop in {stage}: {exc}", error_class="OverspendStop"
                ) from None
            raise Halt(
                f"cost cap reached in {stage}: {exc}", error_class="CapExceeded"
            ) from None
        except Exception as exc:  # noqa: BLE001 - IsolationError and every runner error: clean halt
            tb = self.tracker.write_traceback(stage, exc) if self.tracker else None
            ecls = type(exc).__name__
            append_jsonl(
                self.out / "halts.jsonl",
                {
                    "t": now(),
                    "stage": stage,
                    "task": task,
                    "arm": a,
                    "rep": rep,
                    "error_class": ecls,
                    "reason": str(exc)[:2000],
                    "traceback_path": tb,
                    "no_model_call": getattr(exc, "pdrl_no_model_call", None),
                },
            )
            halt = Halt(
                f"{stage}: runner error on {task} ({a}, r{rep}): {ecls}: {exc}",
                error_class=ecls,
                traceback_path=tb,
            )
            if getattr(exc, "pdrl_no_model_call", None) is True:
                raise _PreCallError(halt) from None
            raise halt from None
        rec["run_id"] = rid
        rec["t"] = now()
        why = infra_reason(rec)
        if why:
            rec["infra_error"], rec["infra_reason"] = True, why
            if attempt < int(self.cfg.get("infra_retries", INFRA_RETRIES)):
                _keep_attempt_files(
                    rec, attempt
                )  # the retry writes the same file names
        if attempt:
            rec["attempt"], rec["infra_retry_of"] = attempt, base
        try:  # bounded (behaviour.MATCH_TIMEOUT_S); never loses the paid run below
            fc = self._followed_change(stage, a, hz, rec)
        except Exception as exc:  # noqa: BLE001 - recorded as null with the reason
            fc = {"value": None, "reason": f"match_error: {type(exc).__name__}: {exc}"}
        rec["followed_change"] = fc["value"]
        if (
            "per_spec" in fc
            or fc.get("reason") == "no transcript"
            or str(fc.get("reason") or "").startswith("match_")
        ):
            rec["followed_change_detail"] = fc
        self._grader_log(rec)
        self._emit(rec)
        return rec

    def _emit(self, rec: dict, *, spool: bool = True) -> None:
        """A finished run record: committed now (serial), or, inside a parallel try, written to
        the spool and buffered for the in-order commit (``_run_parallel``)."""
        buf = getattr(self._tls, "buf", None)
        if buf is None:
            self._commit(rec)
            return
        if spool:
            append_jsonl(self.spool_path, rec)
        buf.append(rec)

    def _commit(self, rec: dict) -> None:
        """calls.jsonl rows + runs.jsonl line + resume index of one run record (the main thread
        only, in slot order)."""
        # first: it fills the run's thinking total from the per-message rows
        self._track_run(rec)
        append_jsonl(self.runs_path, rec)
        self.finished.setdefault(rec["run_id"], rec)

    def _behaviour_specs_for(
        self, stage: str, a: str, hz: Harness
    ) -> list[dict] | None:
        """The expected_behaviour specs a run is matched against: an A/B's arm B, its
        candidate's spec; the final's H-PD arm, the specs of every accepted change in it.
        None (followed_change null) for H0, the A/B control arm A, the search runs, and an
        H-PD that is H0."""
        specs = self.state.get("behaviour_specs") or {}
        if stage.startswith("dispose") and a == "B":
            return [specs[hz.sha]] if hz.sha in specs else []
        if stage == "final" and a == "current":
            if hz.sha == self.h("H0").sha:
                return None
            return [
                specs[c["sha"]]
                for c in self.state.get("accepted_changes") or []
                if c.get("sha") in specs
            ]
        return None

    def _followed_change(self, stage: str, a: str, hz: Harness, rec: dict) -> dict:
        specs = self._behaviour_specs_for(stage, a, hz)
        if specs is None:
            return {"value": None, "reason": "not a candidate arm"}
        return behaviour_followed(rec, specs)

    def _run_set(
        self, stage, arm, harness, tasks, k, *, interleave_with=None
    ) -> list[dict]:
        """Every (rep, task, arm) slot of a stage, in that fixed order (an A/B alternates the
        arm order across reps). ``parallel`` > 1 runs up to that many slots at once; the
        returned records, runs.jsonl and the calls.jsonl agent rows keep this same order, and
        run ids depend on the slot only, so stats, resume and naming match a serial run."""
        slots = []
        for rep in range(k):
            for task in tasks:
                pairs = [(arm, harness)]
                if interleave_with:
                    pairs.append(interleave_with)
                    if rep % 2:
                        pairs.reverse()  # alternate A/B order across reps
                for a, hz in pairs:
                    slots.append((a, hz, task, rep))
        n = self._in_flight(len(slots))
        if n <= 1:
            return [self._run_one(stage, a, hz, task, rep) for a, hz, task, rep in slots]
        return self._run_parallel(stage, slots, n)

    def _run_parallel(self, stage, slots: list, n: int) -> list[dict]:
        """Run ``slots`` on ``n`` threads. Each finished run is spooled at once (crash safety) and
        committed (calls rows, runs.jsonl, resume index) by this thread in slot order. On the
        first error no new slot starts; the slots already running finish and are committed (paid
        runs are never dropped), then the error of the EARLIEST failing slot is raised, as the
        serial loop would have raised it."""
        stop = threading.Event()

        def work(slot):
            if stop.is_set():
                return [], None, None, True
            self._tls.buf = buf = []
            try:
                return buf, self._run_one(stage, *slot), None, False
            except BaseException as exc:  # noqa: BLE001 - re-raised in slot order below
                stop.set()
                return buf, None, exc, False
            finally:
                self._tls.buf = None

        if self.tracker:
            self.tracker.event(
                stage=stage, phase="parallel", status="running", n_slots=len(slots),
                in_flight=n,
            )
        recs: list[dict] = []
        first_exc: BaseException | None = None
        with ThreadPoolExecutor(max_workers=n, thread_name_prefix=f"pdrl-{stage}") as ex:
            futs = [ex.submit(work, slot) for slot in slots]
            try:
                for fut in futs:
                    buf, rec, exc, skipped = fut.result()
                    for r in buf:
                        self._commit(r)
                    if exc is not None and first_exc is None:
                        first_exc = exc
                    if rec is not None and first_exc is None:
                        recs.append(rec)
            except BaseException:  # e.g. KeyboardInterrupt: start nothing new, keep the spool
                stop.set()
                raise
        if first_exc is not None:
            raise first_exc
        return recs

    # ---- stages ----------------------------------------------------------
    def _target(self):
        if getattr(self.ds, "kind", None) == "ext":
            from pdrl_loop.adapters.ext import target_of

            return target_of
        return lambda ref: ref

    def _known_ids(self) -> set | None:
        try:
            return set(self.ds.all_ids())
        except Exception:  # noqa: BLE001 - e.g. TB without a task pool: no filter
            return None

    def stage_split(self):
        c = self.cfg
        n_screen = c["n_screen"] if c["search_from_h0_fails"] else c["n_search"]
        n_prot = int(c.get("n_protected") or 0)
        need = c["n_val"] + c["n_test"] + n_screen + n_prot
        excl = set(c["exclude"]) | set(getattr(self.ds, "default_exclude", []) or [])
        known = self._known_ids()
        restrict = set(c["task_pool"]) if c.get("task_pool") else None

        def usable(ts):
            return [
                t
                for t in dict.fromkeys(ts or [])
                if t not in excl
                and (known is None or t in known)
                and (restrict is None or t in restrict)
            ]

        # Preferences from earlier runs (cli: --prefer-search / --prefer-protected / --prior-runs):
        # tasks H0 failed go to the search candidates first, tasks H0 passed to the protected split.
        pref_fail, pref_pass = (
            usable(c.get("prefer_search")),
            usable(c.get("prefer_protected")),
        )
        pref_pass = [t for t in pref_pass if t not in pref_fail]
        pre_pool, pre_src = [], None
        pref_check = pref_fail[:n_screen] + pref_pass[: max(0, 3 * n_prot)]
        if pref_check and not c.get("oracle_run"):
            pre_pool, pre_src = self.ds.oracle_pool(
                seed=c["seed"],
                need=len(pref_check),
                exclude=c["exclude"],
                work=self.out,
                oracle_run=None,
                pool=pref_check,
                fake=self.fake,
            )
            pre_pool = [t for t in pre_pool if t in set(pref_check)]
        rest_need = max(0, need - len(pre_pool))
        pool, src = self.ds.oracle_pool(
            seed=c["seed"],
            need=rest_need if c["smoke_pool"] else 10**9,
            exclude=list(c["exclude"]) + pre_pool,
            work=self.out,
            oracle_run=c.get("oracle_run"),
            pool=c.get("task_pool"),
            fake=self.fake,
        )
        tgt, seen, merged = self._target(), set(), []
        for t in list(pre_pool) + list(pool):  # one oracle-valid ref per target task
            if tgt(t) not in seen:
                seen.add(tgt(t))
                merged.append(t)
        pool = merged
        # every oracle verdict (incl. the grader error) is kept, also when the split halts
        write_json(
            self.out / "oracle_checks.json",
            {
                "pool": pool,
                "source": src,
                "preferred_source": pre_src,
                "preferred_checked": pref_check,
            },
        )
        if c.get("split_mode") == "screen":
            self._split_screen(pool, src, excl)
            return
        if c.get("split_mode") == "smoke":
            self._split_smoke(pool, src, excl, pref_fail)
            return
        if c.get("split_mode") == "prior":
            self._split_prior(pool, src, excl)
            return
        if c.get("split_mode") == "full_benchmark":
            self._split_full_benchmark(pool, src, excl)
            return
        if c.get("split_mode") == "held_out":
            self._split_held_out(pool, src, excl)
            return
        if c.get("split_mode") == "functional":
            if not self.fm:
                raise Halt("split mode functional needs full_method", error_class="SplitMismatch")
            self._split_functional(pool, src, excl)
            return
        req = {
            "search": c["n_search"],
            "val": c["n_val"],
            "test": c["n_test"],
            "protected": n_prot,
        }
        n_s, n_v, n_t = c["n_search"], c["n_val"], c["n_test"]
        shrink_note = None
        if len(pool) < n_s + n_v + n_t + n_prot and c.get("shrink_to_pool"):
            got = fit_sizes(req, len(pool))
            n_s, n_v, n_t, n_prot = (
                got["search"],
                got["val"],
                got["test"],
                got["protected"],
            )
            shrink_note = (
                f"only {len(pool)} oracle-valid task(s): sizes {req} shrunk to {got}"
            )
        n_screen = max(n_s, min(n_screen, len(pool) - n_v - n_t - n_prot))
        min_need = n_v + n_t + n_s
        if len(pool) < min_need or min(n_s, n_v, n_t) < 1:
            raise Halt(
                f"split: only {len(pool)} oracle-passing tasks for sizes {req} (need at least one search, "
                f"val and test task: {max(3, min_need)})",
                error_class="SplitTooSmall",
            )
        rng = random.Random(c["seed"])
        pf = [t for t in pref_fail if t in pool][:n_screen]
        order = [t for t in sorted(pool) if t not in pf]
        rng.shuffle(order)
        prot = [t for t in pref_pass if t in order][:n_prot]
        order = [t for t in order if t not in prot]
        strat = None
        if c.get("stratify") and hasattr(self.ds, "category"):
            val, test, rest, strat = stratified_split(
                order, n_v, n_t, self.ds.category, rng
            )
        else:
            val, test = order[:n_v], order[n_v : n_v + n_t]
            rest = order[n_v + n_t :]
        if len(prot) < n_prot:  # no (or too few) prior H0 passes: fill from the rest
            prot += rest[: n_prot - len(prot)]
            rest = [t for t in rest if t not in prot]
        cands = (pf + rest)[:n_screen]
        registered = {
            "dataset": self.ds.name,
            "seed": c["seed"],
            "val": val,
            "test": test,
            "search_candidates": cands,
            "protected": prot,
        }
        split = {
            "search": cands[:n_s] if not c["search_from_h0_fails"] else [],
            "val": val,
            "test": test,
            "protected": prot,
        }
        body = {
            "dataset": self.ds.name,
            "seed": c["seed"],
            "sizes": [n_s, n_v, n_t],
            "n_protected": n_prot,
            "sizes_requested": req,
            "shrink_note": shrink_note,
            "pool_rule": "oracle-passing tasks only",
            "pool_size": len(pool),
            "stratified": strat,
            "exclude": sorted(excl),
            "search_rule": (
                "drawn from search candidates H0 fails (screened in stage h0); candidates H0 "
                "failed in earlier runs come first; fallback to passing candidates is recorded"
            )
            if c["search_from_h0_fails"]
            else "first n_search candidates",
            "protected_rule": (
                "tasks H0 passed in earlier runs first, else seeded draw; qualified by fresh "
                f"H0 protect runs ({c.get('protected_mode', 'wilson')})"
            )
            if n_prot
            else None,
            "preferences": {
                "search_from_prior_h0_fails": pref_fail,
                "protected_from_prior_h0_passes": pref_pass,
                "source": c.get("prior_h0_source"),
            },
            "registered": registered,
            "registered_sha256": sha256_obj(registered),
            "split": split,
        }
        body["sha256"] = sha256_obj(
            {k: body[k] for k in ("dataset", "seed", "sizes", "split")}
        )
        body["pool_source"] = src
        check_overlap(split, smoke=bool(c.get("smoke")))
        body["headroom_guard"] = self._headroom_guard(split, cands)
        write_json(self.out / "split.json", body)
        h0 = self._create_h0()
        self._mark(
            "split",
            split=split,
            split_sha256=body["sha256"],
            registered_sha256=body["registered_sha256"],
            search_candidates=cands,
            H0=str(h0.root),
            incumbent=str(h0.root),
            sizes={
                "search": n_s,
                "val": n_v,
                "test": n_t,
                "protected": n_prot,
                "screen": n_screen,
            },
        )

    def _headroom_guard(self, split: dict, cands: list[str]) -> dict:
        """Pre-run headroom guard (before any agent run). A search split H0 already passes
        gives the jury nothing to explain (the round is skipped as ``no_failures``) and a val
        split H0 passes leaves no room for a gain. Screen mode (``search_from_h0_fails``, or
        ``split_mode: screen``) draws search from fresh H0 failures, so it is the guard.
        Without it, the only evidence is observed H0 failures from earlier paid runs
        (``prefer_search`` / ``--prior-runs``): none on search or val is warned loudly (stderr,
        an event, split.json ``headroom_guard``), and in a fake dry run the fake model's
        failures are never taken as headroom."""
        c = self.cfg
        screen = bool(c.get("search_from_h0_fails")) or c.get("split_mode") == "screen"
        seen = set(c.get("prefer_search") or [])
        obs = {
            "search": [t for t in (split.get("search") or cands) if t in seen],
            "val": [t for t in split.get("val") or [] if t in seen],
        }
        g = {
            "mode": "screen" if screen else "no_screen",
            "observed_h0_failures": obs,
            "source": c.get("prior_h0_source") or ("prefer_search" if seen else None),
            "warning": None,
        }
        if not screen and not obs["search"] and not obs["val"]:
            g["warning"] = (
                "HEADROOM: no observed H0 failure on the search or val tasks and the search "
                "split is not screened (search_from_h0_fails off): the jury may have nothing "
                "to explain and the A/B no room to gain. Pass --prior-runs auto or "
                "--prefer-search <prior H0 fails>, or screen the search split."
                + (
                    " (dry run: the fake model's failures are not evidence of headroom)"
                    if self.fake
                    else ""
                )
            )
            import sys

            print(f"WARNING {g['warning']}", file=sys.stderr)
            if self.tracker:
                self.tracker.event(
                    stage="split",
                    phase="headroom",
                    status="warn_no_observed_failures",
                    warning=g["warning"],
                    fake=self.fake,
                )
        return g

    def _create_h0(self) -> Harness:
        """H0: the text harness from the dataset's base prompt, or (product agent) the pristine
        agent_packages tree, snapshotted under the work root (not synced with the run dir)."""
        agent = self.cfg.get("agent") or "bare"
        if agent == "bare":
            base_text, base_src = self.ds.base_system_prompt()
            return Harness.create(
                self.out / "harness" / "H0",
                system_prompt=base_text,
                name="H0",
                start_harness={**self.start, "base_prompt": base_src},
            )
        from pdrl_loop.plugins import load

        plugin = load(agent)
        package_source, create_h0 = plugin.package_source, plugin.create_h0
        repo = Path(self.cfg.get("repo") or getattr(self.ds, "repo", "."))
        src = Path(self.cfg.get("packages_source") or package_source(repo))
        return create_h0(
            self.out / "harness" / "H0",
            source_tree=src,
            agent=agent,
            name="H0",
            start_harness=self.start,
            repo=repo,
            snapshot=Path(self.cfg["work_root"]) / "_base_agent_packages",
        )

    #: Split rule of split_mode "screen" (recorded in split.json and the manifest).
    SCREEN_RULE = (
        "test first: a seeded draw (stratified by category when --stratify) of n_test tasks "
        "from the oracle-valid pool, registered before any agent run. Every other eligible task "
        "is screened: H0 runs it screen_k times (stage h0). Tasks with headroom (H0 pass rate "
        "< 1, i.e. 0 < pass < 1 or all failed) go to val first and search second (seeded, "
        "stratified deal; val gets n_val, search n_search, both shrunk so search keeps >= 1 "
        "and val >= 1); saturated tasks (H0 passed every screening run) only go to the "
        "protected split (up to n_protected), never to val or search. The screening runs on "
        "the search tasks are the jury's round-1 runs; the A/B and final use fresh runs."
    )

    SMOKE_RULE = (
        "smoke: up to smoke_screen_max oracle-valid candidates (prior H0 failures of the same "
        "agent, driver and start harness first, then a seeded draw) are screened by H0 at k=1 "
        "in that order; the FIRST H0 failure (infra errors excluded) is the search, val AND "
        "test task, so every stage runs (h0, jury, fix + leak check, A/B, final, results); no "
        "failure among them stops the run as incomplete_smoke: no_h0_failure. The results are "
        "stamped 'smoke: pipeline check, no claim', and a smoke that skipped the jury, the fix "
        "or the A/B is incomplete_smoke, never complete. Refused unless --smoke."
    )

    def _split_smoke(self, pool: list[str], src, excl, prefer: list[str]) -> None:
        c = self.cfg
        if not c.get("smoke"):
            raise Halt(
                "split_mode smoke reuses one task for search, val and test: pass --smoke",
                error_class="SplitOverlap",
            )
        if not pool:
            raise Halt(
                "split (smoke): no oracle-valid task", error_class="SplitTooSmall"
            )
        n_cand = max(1, int(c.get("smoke_screen_max") or SMOKE_SCREEN_MAX))
        pick = [t for t in dict.fromkeys(prefer) if t in pool]
        rest = sorted(t for t in pool if t not in set(pick))
        random.Random(c["seed"]).shuffle(rest)
        cands = (pick + rest)[:n_cand]
        how = (
            f"{len([t for t in cands if t in set(pick)])} prior H0 failure(s) first, then a "
            f"seeded draw (seed {c['seed']}); screened in this order at k=1, the first H0 "
            "failure is the smoke task"
        )
        t = cands[0]  # provisional until the h0 screen picks the first H0 failure
        split = {"search": [t], "val": [t], "test": [t], "protected": []}
        registered = {
            "dataset": self.ds.name,
            "seed": c["seed"],
            "candidates": cands,
            "rule": self.SMOKE_RULE,
        }
        body = {
            "dataset": self.ds.name,
            "seed": c["seed"],
            "split_mode": "smoke",
            "smoke": "pipeline check, no claim",
            "sizes": [1, 1, 1],
            "pool_rule": "oracle-passing tasks only",
            "pool_size": len(pool),
            "exclude": sorted(excl),
            "smoke_rule": self.SMOKE_RULE,
            "smoke_task_choice": how,
            "smoke_candidates": cands,
            "registered": registered,
            "registered_sha256": sha256_obj(registered),
            "split": split,
        }
        body["sha256"] = sha256_obj(
            {k: body[k] for k in ("dataset", "seed", "sizes", "split")}
        )
        body["pool_source"] = src
        write_json(self.out / "split.json", body)
        h0 = self._create_h0()
        self._mark(
            "split",
            split=split,
            split_sha256=body["sha256"],
            registered_sha256=body["registered_sha256"],
            search_candidates=cands,
            H0=str(h0.root),
            incumbent=str(h0.root),
            sizes={
                "search": 1,
                "val": 1,
                "test": 1,
                "protected": 0,
                "screen": len(cands),
            },
        )

    def _h0_smoke(self, h0: Harness) -> None:
        """--smoke: screen the registered candidates at k=1 in order; the first H0 failure
        (infra errors excluded) becomes the search, val AND test task (its k_search search runs
        reuse the screening run as rep 0). No failure: SmokeStop(no_h0_failure), no more spend."""
        c = self.cfg
        cands = list(self.state["search_candidates"])
        screened, chosen = [], None
        try:  # a smoke that cannot afford its screen stops: no final on an unscreened task
            self._precheck("smoke screen", len(cands))
            for task in cands:
                recs = [
                    r
                    for r in self._run_set("h0", "H0", h0, [task], 1)
                    if not is_infra(r)
                ]
                if not recs:
                    screened.append({"task": task, "passed": None, "infra": True})
                    continue
                failed = not recs[0]["passed"]
                screened.append(
                    {"task": task, "passed": not failed, "run_id": recs[0]["run_id"]}
                )
                if failed:
                    chosen = task
                    break
        except BudgetStop as exc:
            self.state["smoke_stop"] = {
                "reason": "budget_stop",
                "detail": str(exc),
                "screened": screened,
            }
            self._save_state()
            raise SmokeStop("budget_stop", str(exc)) from None
        sp = json.loads((self.out / "split.json").read_text())
        sp["smoke_screen"] = {"screened": screened, "chosen": chosen, "at": now()}
        if chosen is None:
            write_json(self.out / "split.json", sp)
            self.state["smoke_stop"] = {
                "reason": "no_h0_failure",
                "detail": f"H0 passed (or hit infra on) every one of the {len(screened)} "
                f"screened smoke candidate(s) {cands}: nothing for the jury, the fix or the "
                "A/B to exercise",
                "screened": screened,
            }
            self._save_state()
            raise SmokeStop("no_h0_failure", self.state["smoke_stop"]["detail"])
        k = int(c["k_search"])
        recs = self._run_set("h0", "H0", h0, [chosen], k) if k > 1 else []
        split = {"search": [chosen], "val": [chosen], "test": [chosen], "protected": []}
        sp["split"] = split
        sp["sha256"] = sha256_obj(
            {k_: sp[k_] for k_ in ("dataset", "seed", "sizes", "split")}
        )
        write_json(self.out / "split.json", sp)
        self._mark(
            "h0",
            split=split,
            split_sha256=sp["sha256"],
            h0_failed=[chosen],
            smoke_screen=screened,
            h0_search_pass=[r["passed"] for r in recs] or [False],
        )

    def _split_screen(self, pool: list[str], src, excl) -> None:
        c = self.cfg
        if c.get("screen_only"):
            self._split_screen_only(pool, src, excl)
            return
        n_t = int(c["n_test"])
        test, rest, strat = screen_test_draw(
            pool,
            n_t,
            c["seed"],
            self.ds.category
            if (c.get("stratify") and hasattr(self.ds, "category"))
            else None,
        )
        if len(test) < 1 or len(rest) < 2:
            raise Halt(
                f"split (screen): {len(pool)} oracle-valid tasks leave {len(rest)} to screen after "
                f"{n_t} test tasks; need >= 1 test and >= 2 to screen",
                error_class="SplitTooSmall",
            )
        registered = {
            "dataset": self.ds.name,
            "seed": c["seed"],
            "test": test,
            "screen": rest,
            "rule": self.SCREEN_RULE,
        }
        split = {"search": [], "val": [], "test": test, "protected": []}
        body = {
            "dataset": self.ds.name,
            "seed": c["seed"],
            "split_mode": "screen",
            "screen_k": int(c.get("screen_k") or 2),
            "sizes": [c["n_search"], c["n_val"], n_t],
            "n_protected": int(c.get("n_protected") or 0),
            "pool_rule": "oracle-passing tasks only",
            "pool_size": len(pool),
            "stratified": strat,
            "exclude": sorted(excl),
            "screen_rule": self.SCREEN_RULE,
            "registered": registered,
            "registered_sha256": sha256_obj(registered),
            "split": split,
        }
        body["sha256"] = sha256_obj(
            {k: body[k] for k in ("dataset", "seed", "sizes", "split")}
        )
        body["pool_source"] = src
        write_json(self.out / "split.json", body)
        h0 = self._create_h0()
        self._mark(
            "split",
            split=split,
            split_sha256=body["sha256"],
            registered_sha256=body["registered_sha256"],
            search_candidates=rest,
            H0=str(h0.root),
            incumbent=str(h0.root),
            sizes={
                "search": c["n_search"],
                "val": c["n_val"],
                "test": n_t,
                "protected": int(c.get("n_protected") or 0),
                "screen": len(rest),
            },
        )

    def _split_prior(self, pool: list[str], src, excl) -> None:
        """Split mode prior (PRIOR_SPLIT_RULE): sizes exact (never shrunk), strata from the
        pre-registered prior H0 record of this agent (``prior_h0``, checked against the
        run's identity by the CLI), protected = the always_pass tasks of search + val."""
        c = self.cfg
        prior = c.get("prior_h0") or {}
        by_task = prior.get("by_task") or {}
        n_s, n_v, n_t = int(c["n_search"]), int(c["n_val"]), int(c["n_test"])
        sp = prior_split(pool, n_s, n_v, n_t, c["seed"], by_task)
        split = {k: sp[k] for k in ("search", "val", "test", "protected")}
        registered = {
            "dataset": self.ds.name,
            "seed": c["seed"],
            **split,
            "rule": PRIOR_SPLIT_RULE,
            "prior_sha256": sha256_obj(prior),
        }
        seen = {
            t
            for t, v in sp["prior"].items()
            if v["pass_rate"] is not None and v["pass_rate"] < 1
        }
        body = {
            "dataset": self.ds.name,
            "seed": c["seed"],
            "split_mode": "prior",
            "sizes": [n_s, n_v, n_t],
            "n_protected": len(split["protected"]),
            "pool_rule": "oracle-passing tasks only",
            "pool_size": len(pool),
            "unused": sp["unused"],
            "stratified": sp["stratified"],
            "exclude": sorted(excl),
            "prior_rule": PRIOR_SPLIT_RULE,
            "prior": sp["prior"],
            "prior_source": {k: v for k, v in prior.items() if k != "by_task"},
            "registered": registered,
            "registered_sha256": sha256_obj(registered),
            "split": split,
            # the evidence of headroom is the prior record itself (no screen in this mode)
            "headroom_guard": {
                "mode": "prior",
                "observed_h0_failures": {
                    "search": [t for t in split["search"] if t in seen],
                    "val": [t for t in split["val"] if t in seen],
                },
                "source": "prior_h0",
                "warning": None,
            },
        }
        body["sha256"] = sha256_obj(
            {k: body[k] for k in ("dataset", "seed", "sizes", "split")}
        )
        body["pool_source"] = src
        check_overlap(split, smoke=False)
        body["power"] = self._power_gate(split["val"], by_task)
        write_json(self.out / "split.json", body)
        h0 = self._create_h0()
        self._mark(
            "split",
            split=split,
            split_sha256=body["sha256"],
            registered_sha256=body["registered_sha256"],
            search_candidates=list(split["search"]),
            # protected qualification (all_pass) reads these prior H0 outcomes
            prior_protect_runs={
                t: [1] * sp["prior"][t]["passes"]
                + [0] * (sp["prior"][t]["n"] - sp["prior"][t]["passes"])
                for t in split["protected"]
            },
            H0=str(h0.root),
            incumbent=str(h0.root),
            sizes={
                "search": n_s,
                "val": n_v,
                "test": n_t,
                "protected": len(split["protected"]),
                "screen": n_s,
            },
        )

    def _power_gate(self, val: list[str], by_task: dict) -> dict:
        """Before any agent run of a full-profile prior / full_benchmark split: can an A/B on
        this check split EVER accept (plan.acceptance_power, best case)? A protocol that
        cannot halts here (UnpoweredProtocol) unless the config says ``allow_unpowered``
        (a registered, deliberate choice). Returns the power record (kept in split.json)."""
        from pdrl_loop.plan import acceptance_power

        pw = acceptance_power(self.cfg, list(val), by_task)
        full = str(self.cfg.get("profile") or "").startswith("full")
        if full and not pw["can_accept"] and not self.cfg.get("allow_unpowered"):
            raise Halt(
                f"split: no change can be accepted on the check split {list(val)} (best case: "
                f"lower bound {pw['best_case_lower_bound']}, p_gain "
                f"{pw['best_case_p_gain']}; headroom tasks {pw['val_headroom_tasks']}); "
                "fix the protocol or set allow_unpowered in a registered config",
                error_class="UnpoweredProtocol",
            )
        return pw

    def _split_full_benchmark(self, pool: list[str], src, excl) -> None:
        """Split mode full_benchmark (FULL_BENCHMARK_RULE): in-sample, the whole oracle-valid
        pool in the final; search = check = this agent's prior headroom tasks; protected = a
        fixed subset of its always-pass tasks. Allowed only under a pre-registration that
        declares it (full_benchmark_allowed); the sizes and the pool must be the registered
        ones (``--sizes`` = headroom / headroom / pool, ``expect_pool``)."""
        c = self.cfg
        if not full_benchmark_allowed(c):
            raise Halt(
                "split mode full_benchmark overlaps search / check / protected with the final: "
                "it needs a pinned pre-registration (prereg path + sha256) whose document "
                f"declares {FULL_BENCHMARK_MARKER!r}",
                error_class="SplitOverlap",
            )
        exp = c.get("expect_pool")
        if exp and sorted(pool, key=_task_key) != sorted(exp, key=_task_key):
            raise Halt(
                f"split (full_benchmark): oracle-valid pool {sorted(pool, key=_task_key)} is "
                f"not the registered pool {sorted(exp, key=_task_key)}",
                error_class="SplitMismatch",
            )
        prior = c.get("prior_h0") or {}
        by_task = prior.get("by_task") or {}
        sp = full_benchmark_split(
            pool, int(c.get("n_protected") or 0), c["seed"], by_task
        )
        split = {k: sp[k] for k in ("search", "val", "test", "protected")}
        got = (len(split["search"]), len(split["val"]), len(split["test"]))
        want = (int(c["n_search"]), int(c["n_val"]), int(c["n_test"]))
        if got != want:
            raise Halt(
                f"split (full_benchmark): sizes search/val/test {got} are not the registered "
                f"{want} (--sizes must be headroom/headroom/pool)",
                error_class="SplitMismatch",
            )
        check_overlap(split, smoke=False, full_benchmark=True)
        power = self._power_gate(split["val"], by_task)
        registered = {
            "dataset": self.ds.name,
            "seed": c["seed"],
            **split,
            "rule": FULL_BENCHMARK_RULE,
            "prior_sha256": sha256_obj(prior),
        }
        body = {
            "dataset": self.ds.name,
            "seed": c["seed"],
            "split_mode": "full_benchmark",
            "in_sample": True,
            "label": FULL_BENCHMARK_LABEL,
            "sizes": list(want),
            "n_protected": len(split["protected"]),
            "pool_rule": "oracle-passing tasks only",
            "pool_size": len(pool),
            "groups": sp["groups"],
            "exclude": sorted(excl),
            "rule": FULL_BENCHMARK_RULE,
            "prior": sp["prior"],
            "prior_source": {k: v for k, v in prior.items() if k != "by_task"},
            "prereg": c.get("prereg"),
            "power": power,
            "registered": registered,
            "registered_sha256": sha256_obj(registered),
            "split": split,
            "headroom_guard": {
                "mode": "full_benchmark",
                "observed_h0_failures": {
                    "search": split["search"],
                    "val": split["val"],
                },
                "source": "prior_h0",
                "warning": None,
            },
        }
        body["sha256"] = sha256_obj(
            {k: body[k] for k in ("dataset", "seed", "sizes", "split")}
        )
        body["pool_source"] = src
        write_json(self.out / "split.json", body)
        h0 = self._create_h0()
        self._mark(
            "split",
            split=split,
            split_groups=sp["groups"],
            split_sha256=body["sha256"],
            registered_sha256=body["registered_sha256"],
            search_candidates=list(split["search"]),
            prior_protect_runs={
                t: [1] * sp["prior"][t]["passes"]
                + [0] * (sp["prior"][t]["n"] - sp["prior"][t]["passes"])
                for t in split["protected"]
            },
            H0=str(h0.root),
            incumbent=str(h0.root),
            sizes={
                "search": want[0],
                "val": want[1],
                "test": want[2],
                "protected": len(split["protected"]),
                "screen": want[0],
            },
        )

    def _split_held_out(self, pool: list[str], src, excl) -> None:
        """Split mode held_out (HELD_OUT_RULE): check and test both carry headroom tasks from
        this agent's prior H0 record (a screen), the test split never overlaps search / check
        / protected. Sizes exact (``--sizes`` = check/check/test, ``held_out_test`` =
        headroom/pass test tasks); ``expect_pool`` when registered."""
        c = self.cfg
        exp = c.get("expect_pool")
        if exp and sorted(pool, key=_task_key) != sorted(exp, key=_task_key):
            raise Halt(
                f"split (held_out): oracle-valid pool {sorted(pool, key=_task_key)} is "
                f"not the registered pool {sorted(exp, key=_task_key)}",
                error_class="SplitMismatch",
            )
        n_th, n_tp = parse_held_out_test(c.get("held_out_test"))
        want = (int(c["n_search"]), int(c["n_val"]), int(c["n_test"]))
        if want != (want[1], want[1], n_th + n_tp):
            raise Halt(
                f"split (held_out): --sizes {want} must be check/check/(test headroom + test "
                f"pass) = {want[1]}/{want[1]}/{n_th + n_tp}",
                error_class="SplitMismatch",
            )
        prior = c.get("prior_h0") or {}
        by_task = prior.get("by_task") or {}
        sp = held_out_split(
            pool, want[1], n_th, n_tp, int(c.get("n_protected") or 0), c["seed"], by_task
        )
        split = {k: sp[k] for k in ("search", "val", "test", "protected")}
        check_overlap(split, smoke=False)
        power = self._power_gate(split["val"], by_task)
        registered = {
            "dataset": self.ds.name,
            "seed": c["seed"],
            **split,
            "rule": HELD_OUT_RULE,
            "prior_sha256": sha256_obj(prior),
        }
        body = {
            "dataset": self.ds.name,
            "seed": c["seed"],
            "split_mode": "held_out",
            "in_sample": False,
            "sizes": list(want),
            "held_out_test": [n_th, n_tp],
            "n_protected": len(split["protected"]),
            "pool_rule": "oracle-passing tasks only",
            "pool_size": len(pool),
            "groups": sp["groups"],
            "test_groups": sp["test_groups"],
            "unused": sp["unused"],
            "stratified": sp["stratified"],
            "exclude": sorted(excl),
            "rule": HELD_OUT_RULE,
            "prior": sp["prior"],
            "prior_source": {k: v for k, v in prior.items() if k != "by_task"},
            "prereg": c.get("prereg"),
            "power": power,
            "registered": registered,
            "registered_sha256": sha256_obj(registered),
            "split": split,
            "headroom_guard": {
                "mode": "held_out",
                "observed_h0_failures": {"search": split["search"], "val": split["val"]},
                "source": "prior_h0",
                "warning": None,
            },
        }
        body["sha256"] = sha256_obj({k: body[k] for k in ("dataset", "seed", "sizes", "split")})
        body["pool_source"] = src
        write_json(self.out / "split.json", body)
        h0 = self._create_h0()
        self._mark(
            "split",
            split=split,
            split_groups=sp["test_groups"],
            split_sha256=body["sha256"],
            registered_sha256=body["registered_sha256"],
            search_candidates=list(split["search"]),
            prior_protect_runs={
                t: [1] * sp["prior"][t]["passes"]
                + [0] * (sp["prior"][t]["n"] - sp["prior"][t]["passes"])
                for t in split["protected"]
            },
            H0=str(h0.root),
            incumbent=str(h0.root),
            sizes={
                "search": want[0],
                "val": want[1],
                "test": want[2],
                "protected": len(split["protected"]),
                "screen": want[0],
            },
        )

    #: Rule of --screen-only (recorded in split.json).
    SCREEN_ONLY_RULE = (
        "screen-only: every oracle-valid task is screened by H0 at screen_k (stage h0); the "
        "per-task H0 pass rate is recorded (infra errors excluded) and the run stops after h0: "
        "no test, val, search or protected split, no jury, fix, A/B or final"
    )

    def _split_screen_only(self, pool: list[str], src, excl) -> None:
        """--screen-only: every oracle-valid task is screened by H0 at screen_k; no test, val,
        search or protected split is drawn and the run stops after stage h0."""
        c = self.cfg
        rest = sorted(pool)
        if not rest:
            raise Halt(
                "split (screen-only): no oracle-valid task to screen",
                error_class="SplitTooSmall",
            )
        registered = {
            "dataset": self.ds.name,
            "seed": c["seed"],
            "test": [],
            "screen": rest,
            "rule": self.SCREEN_ONLY_RULE,
        }
        split = {"search": [], "val": [], "test": [], "protected": []}
        body = {
            "dataset": self.ds.name,
            "seed": c["seed"],
            "split_mode": "screen",
            "screen_only": True,
            "screen_k": int(c.get("screen_k") or 2),
            "sizes": [0, 0, 0],
            "n_protected": 0,
            "pool_rule": "oracle-passing tasks only",
            "pool_size": len(pool),
            "stratified": None,
            "exclude": sorted(excl),
            "screen_rule": self.SCREEN_ONLY_RULE,
            "registered": registered,
            "registered_sha256": sha256_obj(registered),
            "split": split,
        }
        body["sha256"] = sha256_obj(
            {k: body[k] for k in ("dataset", "seed", "sizes", "split")}
        )
        body["pool_source"] = src
        write_json(self.out / "split.json", body)
        h0 = self._create_h0()
        self._mark(
            "split",
            split=split,
            split_sha256=body["sha256"],
            registered_sha256=body["registered_sha256"],
            search_candidates=rest,
            H0=str(h0.root),
            incumbent=str(h0.root),
            sizes={
                "search": 0,
                "val": 0,
                "test": 0,
                "protected": 0,
                "screen": len(rest),
            },
        )

    def _h0_screen(self, h0: Harness) -> None:
        """Split mode "screen": H0 on every screened task at screen_k, then the headroom deal."""
        c = self.cfg
        k = int(c.get("screen_k") or 2)
        cands = list(self.state["search_candidates"])
        self._precheck(f"h0 screen ({len(cands)} tasks x k={k})", len(cands) * k)
        recs = self._run_set("h0", "H0", h0, cands, k)
        runs: dict[str, list[int]] = {}
        for r in recs:
            if not is_infra(r):  # an infra error says nothing about H0's headroom
                runs.setdefault(r["task"], []).append(int(r["passed"]))
        rate = {t: sum(v) / max(1, len(v)) for t, v in runs.items()}
        # a task whose screening runs were all infra errors has no H0 reading: in neither list
        head = [t for t in cands if t in rate and rate[t] < 1.0]
        sat = [t for t in cands if t in rate and rate[t] >= 1.0]
        if c.get(
            "screen_only"
        ):  # record the screen and stop: no headroom deal, no halt
            sp = json.loads((self.out / "split.json").read_text())
            sp["screen"] = {
                "k": k,
                "rates": rate,
                "headroom": head,
                "saturated": sat,
                "infra_only": [t for t in cands if t not in rate],
                "run_ids": [r["run_id"] for r in recs],
                "at": now(),
            }
            write_json(self.out / "split.json", sp)
            note = (
                f"screen-only k={k}: {len(cands)} tasks, {len(head)} with headroom, "
                f"{len(sat)} saturated, {len(cands) - len(rate)} infra only"
            )
            self._mark("h0", screen_runs=runs, h0_failed=head, h0_screen_note=note)
            return
        if len(head) < 2:
            raise Halt(
                f"split (screen): only {len(head)} screened task(s) with headroom (H0 pass rate < 1 "
                f"at k={k}); need >= 2 (one search, one val). Saturated: {len(sat)}",
                error_class="NoHeadroom",
            )
        n_s = min(int(c["n_search"]), max(1, len(head) - int(c["n_val"])))
        n_v = min(int(c["n_val"]), len(head) - n_s)
        rng = random.Random(f"{c['seed']}-screen")
        cat = (
            self.ds.category
            if (c.get("stratify") and hasattr(self.ds, "category"))
            else (lambda t: None)
        )
        # partial passes (0 < rate < 1) carry the most A/B signal: dealt to val first
        partial = [t for t in head if rate[t] > 0]
        zero = [t for t in head if rate[t] == 0]
        val, _t, rest_p, _ = stratified_split(
            partial, min(n_v, len(partial)), 0, cat, rng
        )
        if len(val) < n_v:
            more, _t, rest_z, _ = stratified_split(zero, n_v - len(val), 0, cat, rng)
            val += more
        else:
            rest_z = zero
        rest = rest_p + rest_z
        search = rest[:n_s]
        unused = rest[n_s:]
        prot = sorted(sat)
        rng.shuffle(prot)
        prot = prot[: int(c.get("n_protected") or 0)]
        split = {**self.state["split"], "search": search, "val": val, "protected": prot}
        sp = json.loads((self.out / "split.json").read_text())
        sp["split"] = split
        sp["sizes"] = [len(search), len(val), len(split["test"])]
        sp["screen"] = {
            "k": k,
            "rates": rate,
            "headroom": head,
            "saturated": sat,
            "unused_headroom": unused,
            "unused_saturated": [t for t in sat if t not in prot],
            "run_ids": [r["run_id"] for r in recs],
            "at": now(),
        }
        sp["sha256"] = sha256_obj(
            {k2: sp[k2] for k2 in ("dataset", "seed", "sizes", "split")}
        )
        write_json(self.out / "split.json", sp)
        note = (
            f"screen k={k}: {len(head)} with headroom, {len(sat)} saturated; val {len(val)}, "
            f"search {len(search)}, protected {len(prot)}"
        )
        self.state["sizes"] = {
            **(self.state.get("sizes") or {}),
            "search": len(search),
            "val": len(val),
            "protected": len(prot),
        }
        self._mark(
            "h0",
            split=split,
            split_sha256=sp["sha256"],
            screen_runs=runs,
            h0_failed=head,
            h0_screen_note=note,
            h0_search_pass=[rate[t] for t in search],
        )
        if self.tracker:
            self.tracker.update_manifest(
                split={
                    "ids": split,
                    "sha256": sp["sha256"],
                    "registered_sha256": sp["registered_sha256"],
                    "search_selection_note": note,
                    "split_mode": "screen",
                }
            )

    def stage_h0(self):
        c = self.cfg
        n_search = (self.state.get("sizes") or {}).get("search", c["n_search"])
        h0 = self.h("H0")
        split = self.state["split"]
        if c.get("split_mode") == "screen":
            self._h0_screen(h0)
            return
        if c.get("split_mode") == "smoke":
            self._h0_smoke(h0)
            return
        if not c["search_from_h0_fails"]:
            recs = self._run_set("h0", "H0", h0, split["search"], c["k_search"])
            if self.fm:  # held-aside calibration runs + control qualification runs
                self._fm_h0_extras(h0)
            self._mark("h0", h0_search_pass=[r["passed"] for r in recs])
            return
        failed, screened = [], []
        for task in self.state["search_candidates"]:
            recs = [
                r
                for r in self._run_set("h0", "H0", h0, [task], c["k_search"])
                if not is_infra(r)
            ]
            if not recs:  # every screen run an infra error: no evidence either way
                screened.append({"task": task, "pass_rate": None, "infra": True})
                continue
            rate = sum(int(r["passed"]) for r in recs) / max(1, len(recs))
            screened.append(
                {
                    "task": task,
                    "pass_rate": rate,
                    "run_ids": [r["run_id"] for r in recs],
                }
            )
            if rate < 1.0:
                failed.append(task)
            if len(failed) >= n_search:
                break
        note = None
        search = failed[:n_search]
        if len(search) < n_search:
            fill = [
                s["task"]
                for s in screened
                if s["task"] not in search and not s.get("infra")
            ][: n_search - len(search)]
            search += fill
            note = (
                f"only {len(failed)} H0 failure(s) among {len(screened)} screened oracle-valid candidates; "
                f"search split filled with passing task(s) {fill}: the jury sees passing runs for those"
            )
        split = {**split, "search": search}
        sp = json.loads((self.out / "split.json").read_text())
        sp["split"] = split
        sp["search_selection"] = {
            "screened": screened,
            "h0_failed": failed,
            "note": note,
            "at": now(),
        }
        sp["sha256"] = sha256_obj(
            {k: sp[k] for k in ("dataset", "seed", "sizes", "split")}
        )
        write_json(self.out / "split.json", sp)
        self._mark(
            "h0",
            split=split,
            split_sha256=sp["sha256"],
            h0_failed=failed,
            h0_screen_note=note,
            h0_search_pass=[s["pass_rate"] for s in screened if s["task"] in search],
        )
        if self.tracker:
            self.tracker.update_manifest(
                split={
                    "ids": split,
                    "sha256": sp["sha256"],
                    "registered_sha256": sp["registered_sha256"],
                    "search_selection_note": note,
                }
            )

    def stage_jury(self):
        search = set(self.state["split"]["search"])
        recs = [
            r
            for r in read_jsonl(self.runs_path)
            if r["stage"] == "h0" and r["task"] in search
        ]
        ag = self._jury(recs, None)
        self._mark(
            "jury",
            agreed=ag["top"],
            agreed_all=ag.get("agreed") or [],
            jury_skip=ag.get("skipped"),
        )

    def _jury(self, recs: list[dict], tag: str | None) -> dict:
        """Jury on the given search runs; round 1 (tag None) writes jury/ + jury.json, round r
        writes jury/<tag>/ + jury_<tag>.json. A judge refused at the final-stage reserve is a
        budget stop, not a missing vote.

        Gates (each recorded in the jury file and as an event, ``skipped`` in the return):
        ``no_failures`` - the search runs (infra errors excluded) have no failure, so there is
        nothing to explain and no judge is called; ``jury_quorum_failed`` - fewer than 2 of the
        3 seats answered, also after one retry of the silent seats."""
        if self._findings_mode():  # full method: RLNVR mining + staging (full_loop.py)
            return self._jury_findings(recs, tag)
        jdir = self.out / "jury" / tag if tag else self.out / "jury"
        jpath = self.out / (f"jury_{tag}.json" if tag else "jury.json")
        n_all = len(recs)
        recs = [r for r in effective(recs) if not is_infra(r)]
        n_failed = sum(1 for r in recs if not r["passed"])
        if n_failed == 0:
            body = {
                "skipped": "no_failures",
                "reason": "no failed search run this round (infra errors excluded): "
                "no jury call, no fixer",
                "n_runs": len(recs),
                "n_infra_excluded": n_all - len(recs),
                "run_ids": [r["run_id"] for r in recs],
                "n_failed_runs": 0,
                "all_search_runs_passed": True,
            }
            write_json(jpath, body)
            if self.tracker:
                self.tracker.event(
                    stage="jury",
                    phase="gate",
                    status="skipped_no_failures",
                    round=tag,
                    n_runs=len(recs),
                    record=str(jpath),
                )
            return {
                "skipped": "no_failures",
                "top": None,
                "agreed": [],
                "answered": [],
                "votes": {},
            }
        views = []
        for r in recs:
            views.append(
                (
                    f"{'pass' if r['passed'] else 'fail'}",
                    jury_view(r, sorted(getattr(self.terms, "echo", ()) or ())),
                )
            )
        # one snippet set over the batch: the joined text is checked as a whole, so a line the
        # agent printed itself in any run is environment output, not grader output
        snippets = batch_jury_snippets(recs, getattr(self.ds, "strip_cmd_patterns", ()))
        all_passed = all(r["passed"] for r in recs)
        prompt = build_prompt(self.h("incumbent").render(), views, snippets)
        jdir.mkdir(parents=True, exist_ok=True)
        (jdir / "prompt.txt").write_text(prompt)
        if hasattr(self.llm, "route") and not self.fake:
            self.llm.route = route_for(self.cfg, "jury", "judge_route")
        seat_caps = self._judge_seat_tokens()
        verdicts = call_judges(
            self.llm,
            prompt,
            max_tokens=self.cfg["judge_max_tokens"],
            effort=self.cfg["judge_effort"],
            max_tokens_seat=seat_caps,
        )
        silent = [
            j
            for j, v in verdicts.items()
            if v.get("error") and v.get("error_class") != "FloorReached"
        ]
        retried = None
        # a seat already asked twice (its answer-now retry) is not called again: at most two
        # calls per seat per jury, which is what _jury_usd prices
        to_retry = [j for j in silent if not verdicts[j].get("retried_empty")]
        if len(verdicts) - len(silent) < QUORUM and to_retry:
            retried = to_retry  # one retry of the seats that did not answer
            again = call_judges(
                self.llm,
                prompt,
                judges=tuple(to_retry),
                max_tokens=self.cfg["judge_max_tokens"],
                effort=self.cfg["judge_effort"],
                max_tokens_seat=seat_caps,
                answer_now_retry=False,
            )
            merge_quorum_retry(verdicts, again)
        for j, v in verdicts.items():
            raw = v.pop("raw_text", None)
            p = jdir / "raw" / f"{j}.txt"
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(raw if raw is not None else f"(no reply: {v.get('error')})\n")
            v["raw_path"] = str(p)
            if "raw_text_first" in v:  # the reply before the answer-now retry
                p1 = jdir / "raw" / f"{j}.first.txt"
                p1.write_text(v.pop("raw_text_first") or "(empty reply)\n")
                v["raw_path_first"] = str(p1)
        ag = agree(verdicts)
        if not ag.get("quorum"):
            ag["skipped"] = "jury_quorum_failed"
        write_json(
            jpath,
            {
                "n_runs": len(recs),
                "n_infra_excluded": n_all - len(recs),
                "run_ids": [r["run_id"] for r in recs],
                "n_failed_runs": n_failed,
                "all_search_runs_passed": all_passed,
                "skipped": ag.get("skipped"),
                "retried_seats": retried,
                "retried_empty": sorted(
                    j for j, v in verdicts.items() if v.get("retried_empty")
                ),
                "seat_max_tokens": {
                    j: seat_max_tokens(j, self.cfg["judge_max_tokens"], seat_caps)
                    for j in SEATS
                },
                "transcripts_stripped": True,
                "prompt_chars": len(prompt),
                "prompt_sha256": sha256_obj(prompt),
                "seat_health": seat_health(verdicts),
                "verdicts": verdicts,
                "agreement": ag,
            },
        )
        floor_hit = floor_refused(verdicts)
        if floor_hit:
            raise BudgetStop(
                f"jury{' ' + tag if tag else ''}: judge(s) {floor_hit} refused at the "
                "final-stage reserve"
            )
        if ag.get("skipped") and self.tracker:
            self.tracker.event(
                stage="jury",
                phase="gate",
                status="jury_quorum_failed",
                round=tag,
                answered=ag.get("answered"),
                seats=ag.get("seats"),
                retried_seats=retried,
                record=str(jpath),
            )
        return ag

    def stage_fix(self):
        agreed = self.state.get("agreed")
        if not agreed:
            # Jury gate: no finding class reached 2-of-3 agreement, so there is nothing the
            # jury stands behind. No fixer call, no candidate, no A/B: H-PD stays the incumbent.
            # Also when the jury was skipped (no failed search run, or no quorum).
            self._skip_fix_no_consensus(self.state.get("jury_skip"))
            return
        self._precheck("fix r1c1 + its A/B", self._ab_runs_planned(), n_llm=1)
        res = self._fix(agreed, "H1", None)
        if self._multi():
            self.state.setdefault("tried", []).append(
                {
                    "round": 1,
                    "cand": 1,
                    "category": agreed.get("category"),
                    "incumbent_sha": self.h("incumbent").sha,
                    **({"finding": agreed} if self._findings_mode() else {}),
                }
            )
            self.state["n_cands"] = 1
        self._mark("fix", candidate=res.get("candidate"))

    def _ab_runs_planned(self) -> int:
        """Agent runs one A/B costs: both arms on val (+ protected tasks outside val) at k_ab,
        plus the H0 protect runs of the protected-split modes."""
        c, split = self.cfg, self.state.get("split") or {}
        if self.fm:
            return self._fm_ab_runs()
        val = list(split.get("val") or [])
        if c.get("protected_mode") == "control":
            return 2 * (len(val) + len(self._protected_extra())) * int(c["k_ab"])
        if c.get("protected_mode") in ("screen", "prior", "full_benchmark", "held_out"):
            prot = [t for t in split.get("protected") or [] if t not in val]
            return 2 * (len(val) + len(prot)) * int(c["k_ab"])
        prot = list(split.get("protected") or [])
        extra = [t for t in prot if t not in val]
        return 2 * (len(val) + len(extra)) * int(c["k_ab"]) + len(prot or val) * int(
            c.get("k_protect") or 0
        )

    def _context_surface(self) -> dict | None:
        """What reached the product agent in this run's incumbent turns (the failing runs the
        jury read are among them): the prompt fragments every captured system prompt carried
        and the package files the agent opened (records' ``prompt_context``). None for a
        runner without the audit (the text harness)."""
        inc = self.h("incumbent")
        recs = [
            r
            for r in self.finished.values()
            if isinstance(r.get("prompt_context"), dict)
            and r.get("harness_sha") == inc.sha
            and not r.get("infra_error")
        ]
        if not recs:
            return None
        captured = [r for r in recs if r["prompt_context"].get("prompt_captured")]
        frags = (
            set.intersection(
                *(
                    set(r["prompt_context"].get("fragments_in_prompt") or [])
                    for r in captured
                )
            )
            if captured
            else set()
        )
        opened = set()
        for r in recs:
            opened |= set(r["prompt_context"].get("opened") or [])
        return {
            "source": f"{len(recs)} incumbent turn(s), {len(captured)} with the system prompt",
            "prompt_captured": bool(captured),
            "fragments": sorted(frags),
            "opened": sorted(opened),
        }

    def _round_search_recs(self, tag: str | None) -> list[dict]:
        """The incumbent runs the round's jury read: round 1 the H0 search runs, round r the
        ``search_r<r>`` runs (infra errors and superseded attempts out)."""
        r = _round_of(tag)
        stage = "h0" if r <= 1 else f"search_r{r}"
        search = set((self.state.get("split") or {}).get("search") or [])
        if not self.runs_path.is_file():
            return []
        recs = [
            x
            for x in read_jsonl(self.runs_path)
            if x.get("stage") == stage and x.get("task") in search
        ]
        return [x for x in effective(recs) if not is_infra(x)]

    def _validate_spec(self, spec: dict, recs: list[dict], tag: str | None) -> dict:
        try:  # bounded per run (behaviour.MATCH_TIMEOUT_S); a failure never stops the round
            val = validate_on(
                spec, recs, timeout_s=None if self.fake else MATCH_TIMEOUT_S
            )
        except Exception as exc:  # noqa: BLE001 - recorded, the A/B still runs
            val = {"status": "error", "error": f"{type(exc).__name__}: {exc}"}
        if (val or {}).get("status") == SPEC_UNVALIDATED:
            print(
                f"WARNING {SPEC_UNVALIDATED}: fix {tag or 'r1c1'}: the expected_behaviour "
                f"spec matched none of the {val['n_read']} incumbent run(s) of this round "
                "(the A/B still runs; a spec that matches no run of the A/B either is "
                f"reported null, {SPEC_MATCHED_NOTHING})",
                file=sys.stderr,
            )
        if self.tracker:
            self.tracker.event(
                stage="fix",
                phase="spec_validation",
                status=(val or {}).get("status"),
                round=tag,
                n_read=(val or {}).get("n_read"),
                n_matched=(val or {}).get("n_matched"),
            )
        return val

    def _fix(self, finding: dict, cand_name: str, tag: str | None) -> dict:
        """One fixer proposal for ``finding`` on the current incumbent. Round 1 candidate 1
        (tag None) writes fix.json + fix_leak_check.json; later ones rounds/<tag>_fix*.json."""
        if hasattr(self.llm, "route") and not self.fake:
            self.llm.route = route_for(self.cfg, "fix", "judge_route")
        # the note of a rejected, in-context but ignored candidate goes to the first fixer
        # call of a LATER round (counts only, never grader output), then is used up; a resume
        # that repeats this same fixer call (no candidate was saved) gets it again. Only the
        # fixer of the note's own class gets it: another class never saw that change
        pend = self.state.get("fixer_note") or {}
        note = None
        if (
            pend.get("note")
            and pend.get("used_by") in (None, tag)
            and _round_of(tag) > int(pend.get("round") or 1)
            and "category" in pend
            and pend["category"] == (finding or {}).get("category")
        ):
            note = pend["note"]
            pend["used_by"] = tag
            self._save_state()
        round_recs = self._round_search_recs(tag)
        res = propose(
            self.llm,
            self.h("incumbent"),
            finding,
            self.terms,
            self.out,
            attempts=self.cfg["fixer_attempts"],
            max_tokens=self.cfg["fixer_max_tokens"],
            effort=self.cfg["fixer_effort"],
            cand_name=cand_name,
            surface=self._context_surface(),
            require_behaviour=bool(self.cfg.get("require_behaviour_spec")),
            note=note,
            # what the agent really ran in the failing runs: the spec targets its idioms
            excerpts=tool_excerpts(round_recs, self.terms),
            **(
                {"require_discriminating": True}
                if self.fm and self._fmv("require_failing_then_passing", default=True)
                else {}
            ),
        )
        if self.fm and res.get("candidate") and res.get("unit_test") is not None:
            self.state.setdefault("unit_tests", {})[res["candidate_sha"]] = res["unit_test"]
            self._save_state()
        if res.get("candidate") and res.get("expected_behaviour"):
            self.state.setdefault("behaviour_specs", {})[res["candidate_sha"]] = res[
                "expected_behaviour"
            ]
            # the spec on the round's incumbent runs the jury read, before any A/B run: no
            # match there is a warning (spec_unvalidated), the A/B still runs
            val = self._validate_spec(res["expected_behaviour"], round_recs, tag)
            res["spec_validation"] = val
            self.state.setdefault("behaviour_validation", {})[res["candidate_sha"]] = (
                val
            )
            self._save_state()
        fix_path = (
            self.out / "fix.json"
            if tag is None
            else self.out / "rounds" / f"{tag}_fix.json"
        )
        leak_path = (
            self.out / "fix_leak_check.json"
            if tag is None
            else self.out / "rounds" / f"{tag}_fix_leak_check.json"
        )
        write_json(fix_path, res)
        attempts = [
            {
                "attempt": a.get("attempt"),
                "file": a.get("file"),
                "leak": a.get("leak"),
                "rejected": a.get("rejected"),
                "accepted_as_candidate": a.get("accepted_as_candidate"),
            }
            for a in res.get("attempts", [])
        ]
        write_json(
            leak_path,
            {
                "terms": self.terms.size(),
                "attempts": attempts,
                "candidate": res.get("candidate"),
                "diff_path": str(self.out / "harness" / f"{cand_name}.diff")
                if res.get("candidate")
                else None,
            },
        )
        self._leak_event(attempts, res.get("candidate"), leak_path)
        floor_hit = [
            a
            for a in res.get("attempts", [])
            if str(a.get("error") or "").startswith("FloorReached")
        ]
        if floor_hit and not res.get("candidate"):
            raise BudgetStop(
                f"fix {tag or 'r1c1'}: fixer refused at the final-stage reserve"
            )
        guard_hit = [
            a for a in res.get("attempts", []) if _guard_refused(a.get("error"))
        ]
        if guard_hit and not res.get("candidate"):
            # The cost guard refused the fixer call (an overspend stop or the cap): no model
            # call was made, so this is no "fixer produced none". Halt before the stage is
            # marked done; a resume (after --clear-overspend for an overspend) runs it again.
            err = str(guard_hit[-1].get("error"))
            raise Halt(
                f"fix {tag or 'r1c1'}: fixer call refused by the cost guard, no model "
                f"call made: {err[:400]}",
                error_class=err.split(":", 1)[0],
            )
        return res

    def _reopen_guard_refused_fix(self) -> None:
        """Resume repair for a run written before ``_fix`` halted on a cost-guard refusal
        (paid run analogcoder-13-6d1a2e8, 2026-11-11): its round-1 fix stage was marked done
        with no candidate although every fixer attempt was refused by the guard before any
        model call, so the round would have been lost as "fixer produced none". When that is
        so AND no run was made after the fix (no A/B or later-round run), reopen the fix and
        dispose stages so the fixer runs again on the same jury finding; recorded in state
        (``fix_reopened``) and as an event."""
        st = self.state
        if "fix" not in st["done"] or st.get("candidate"):
            return
        p = self.out / "fix.json"
        if not p.is_file():
            return
        att = json.loads(p.read_text()).get("attempts") or []
        if not att or not all(_guard_refused(a.get("error")) for a in att):
            return
        later = [
            r
            for r in (read_jsonl(self.runs_path) if self.runs_path.is_file() else [])
            if str(r.get("stage") or "").startswith(("dispose", "search_r", "final"))
        ]
        if later:
            return
        st["done"] = [s for s in st["done"] if s not in ("fix", "dispose")]
        for k in ("r1c1_ab_done", "tried", "n_cands", "rounds_log", "candidate"):
            st.pop(k, None)
        st["fix_reopened"] = {
            "at": now(),
            "reason": "round-1 fixer refused by the cost guard before any model call",
            "attempts": att,
        }
        self._save_state()
        if self.tracker:
            self.tracker.event(
                stage="fix", phase="reopen", status="fix_reopened", attempts=att
            )

    def _reopen_guard_refused_cands(self) -> None:
        """The same resume repair for a candidate of round 2+ (``rounds/r<N>c<M>_fix.json``):
        a candidate marked done with no candidate harness although every fixer attempt was
        refused by the cost guard, and with no run after it (its A/B, a later round's search,
        the final), is reopened: the round and the dispose stage are not done, the fixer runs
        again on resume. Recorded in ``state.fix_reopened_cands`` and as an event."""
        st = self.state
        log = st.get("rounds_log") or []
        runs = read_jsonl(self.runs_path) if self.runs_path.is_file() else []
        stages = {str(r.get("stage") or "") for r in runs}
        for rec in log:
            r = int(rec.get("round") or 0)
            if r < 2:
                continue
            for cr in rec.get("cands") or []:
                if not cr.get("done") or cr.get("candidate") or "candidate" not in cr:
                    continue
                tag = f"r{r}c{cr.get('cand')}"
                p = self.out / "rounds" / f"{tag}_fix.json"
                if not p.is_file():
                    continue
                att = json.loads(p.read_text()).get("attempts") or []
                if not att or not all(_guard_refused(a.get("error")) for a in att):
                    continue
                after = [
                    s
                    for s in stages
                    if s == f"dispose_{tag}"
                    or s == "final"
                    or (
                        s.startswith("search_r")
                        and s[len("search_r") :].isdigit()
                        and int(s[len("search_r") :]) > r
                    )
                ]
                if after:
                    continue
                for k in ("candidate", "accept", "reason"):
                    cr.pop(k, None)
                cr["done"] = False
                rec["done"] = False
                st["done"] = [s for s in st["done"] if s not in ("dispose",)]
                st.setdefault("fix_reopened_cands", []).append(
                    {"at": now(), "tag": tag, "attempts": att}
                )
                self._save_state()
                if self.tracker:
                    self.tracker.event(
                        stage="fix",
                        phase="reopen",
                        status="fix_reopened",
                        tag=tag,
                        attempts=att,
                    )

    def _skip_fix_no_consensus(self, why: str | None = None) -> None:
        jury = (
            json.loads((self.out / "jury.json").read_text())
            if (self.out / "jury.json").is_file()
            else {}
        )
        ag = jury.get("agreement") or {}
        why = why or "no_consensus"
        reason = SKIP_REASONS.get(why, why)
        res = {
            "skipped": why,
            "reason": reason,
            "finding_source": None,
            "finding": None,
            "candidate": None,
            "attempts": [],
            "jury_answered": ag.get("answered"),
            "jury_votes": ag.get("votes"),
        }
        write_json(self.out / "fix.json", res)
        write_json(
            self.out / "fix_leak_check.json",
            {
                "terms": self.terms.size(),
                "attempts": [],
                "candidate": None,
                "diff_path": None,
                "skipped": why,
            },
        )
        if self.tracker:
            self.tracker.event(
                stage="fix",
                phase="gate",
                status=f"skipped_{why}",
                reason=reason,
                answered=ag.get("answered"),
                votes=ag.get("votes"),
                incumbent_kept=self.state.get("incumbent"),
                record=str(self.out / "fix.json"),
            )
        self._mark("fix", candidate=None, fix_skipped=why)

    def _leak_event(self, attempts: list[dict], candidate, record=None) -> None:
        """Own event for the leak check (stage "leak_check"): one line per fix stage."""
        if not self.tracker:
            return
        checked = [a for a in attempts if isinstance(a.get("leak"), dict)]
        leaky = [a for a in checked if not a["leak"].get("clean")]
        status = (
            "no_edit_checked"
            if not checked
            else "clean"
            if not leaky and candidate
            else "leak_rejected"
            if leaky and not candidate
            else "leak_rejected_then_clean"
            if leaky
            else "clean_no_candidate"
        )
        self.tracker.event(
            stage="leak_check",
            phase="end",
            status=status,
            n_attempts=len(attempts),
            n_checked=len(checked),
            n_leak_rejected=len(leaky),
            hits=[h.get("term") for a in leaky for h in (a["leak"].get("hits") or [])][
                :20
            ],
            candidate=bool(candidate),
            record=str(record or self.out / "fix_leak_check.json"),
        )

    def _criteria(self) -> dict:
        c = self.cfg
        if self.fm:
            from pdrl_loop.fullstats import full_criteria

            return full_criteria(
                c["alpha"],
                c["n_boot"],
                c["seed"],
                controls={"tasks": self.state.get("controls"), "expert_status": "pending"},
            )
        pmode = c.get("protected_mode", "wilson")
        return criteria(
            c["alpha"],
            c["n_boot"],
            c["seed"],
            c["tolerance"],
            c["protected_lcb"],
            protected_mode=pmode,
            protected_min_passes=c.get("protected_min_passes")
            if pmode == "control"
            else None,
            k_ab=c["k_ab"] if pmode == "control" else None,
            protected_distinct=pmode == "control" and bool(self._protected_extra()),
        )

    def _protected_extra(self) -> list[str]:
        """Protected-split tasks outside val (registered by the split when the config asks
        for ``n_protected`` > 0). In mode control these, not the val tasks, are the protected
        set, so non-inferiority is not checked on the very runs the gain is measured on."""
        split = self.state.get("split") or {}
        val = set(split.get("val") or [])
        return [t for t in split.get("protected") or [] if t not in val]

    def stage_dispose(self):
        rep_path = self.out / "ab_report.json"
        if not self.state.get("candidate"):
            if not self.state.get("r1c1_ab_done"):
                crit = self._criteria()
                skipped = self.state.get("fix_skipped")
                no_consensus = skipped == "no_consensus"
                report = {
                    "criteria": crit,
                    "criteria_hash": criteria_hash(crit),
                    "registered_at": now(),
                    "decision": {
                        "accept": False,
                        "reason": "no candidate (fix skipped: no 2-of-3 jury agreement)"
                        if no_consensus
                        else f"no candidate (fix skipped: {SKIP_REASONS[skipped]})"
                        if skipped in SKIP_REASONS
                        else "no candidate (fixer produced none)",
                    },
                }
                if skipped:
                    report["skipped"] = skipped
                write_json(rep_path, report)
                if self.tracker:
                    self.tracker.event(
                        stage="ab",
                        phase="end",
                        status="skipped",
                        reason="no consensus" if no_consensus else "no candidate",
                        criteria_hash=report["criteria_hash"],
                    )
                self.state["r1c1_ab_done"] = True
                self._save_state()
        elif not self.state.get("r1c1_ab_done"):
            dec = self._ab(
                Harness(Path(self.state["candidate"])),
                "dispose",
                rep_path,
                category=(self.state.get("agreed") or {}).get("category"),
                finding_id=(self.state.get("agreed") or {}).get("finding_id"),
            )
            self._note_category(
                "dispose", (self.state.get("agreed") or {}).get("category")
            )
            self.state["accepted"] = bool(dec["accept"])
            self._accept_if(dec, self.state["candidate"], 1, 1, rep_path)
            self.state["r1c1_ab_done"] = True
            self._save_state()
        if self._multi():
            self._more_rounds()
        if self.fm:
            self._null_checks()
        self._mark("dispose")

    def _accept_if(self, dec: dict, cand_path: str, rnd: int, idx: int, rep_path):
        """An accepted candidate becomes the incumbent; every acceptance is listed in
        state.accepted_changes (results stage: H-PD = the last accepted harness)."""
        if not dec.get("accept"):
            return
        cand = Harness(Path(cand_path))
        self.state["incumbent"] = str(cand.root)
        self.state["accepted"] = True
        self.state.setdefault("accepted_changes", []).append(
            {
                "name": cand.name,
                "sha": cand.sha,
                "round": rnd,
                "cand": idx,
                "lower_bound": (dec.get("bootstrap") or {}).get("lower_bound"),
                "point": (dec.get("bootstrap") or {}).get("point"),
                "report": str(rep_path),
            }
        )
        self._save_state()

    def _ab(
        self,
        cand: Harness,
        stage: str,
        rep_path: Path,
        category: str | None = None,
        finding_id: str | None = None,
    ) -> dict:
        """Paired A/B of ``cand`` (arm B) against the CURRENT incumbent (arm A, fresh control
        runs under this stage name) on val, under the pre-registered rule written to
        ``rep_path`` before any run. Protected tasks: the H0 protect runs on the protected split
        (modes wilson / all_pass), or (mode control) the val tasks the incumbent passes in at
        least protected_min_passes of its k_ab control runs. A budget stop mid-A/B records a
        rejected decision with the reason and re-raises."""
        if self.fm:  # clustered variants + nearby controls (full_loop._ab_full)
            return self._ab_full(cand, stage, rep_path, finding_id, category)
        c = self.cfg
        pmode = c.get("protected_mode", "wilson")
        crit = self._criteria()
        report = {
            "criteria": crit,
            "criteria_hash": criteria_hash(crit),
            "registered_at": now(),
        }
        write_json(rep_path, report)  # rule registered BEFORE any A/B run
        val = self.state["split"]["val"]
        prot_split = list(self.state["split"].get("protected") or [])
        inc = self.h("incumbent")
        spent0 = self.guard.spent
        prot_runs = {}
        prot_src = (
            prot_split or val
        )  # a protected split when registered, else (v1) the val tasks
        try:
            if pmode != "control" and c["k_protect"] > 0 and prot_src:
                pr = self._run_set(
                    "protect", "H0", self.h("H0"), prot_src, c["k_protect"]
                )
                for r in pr:
                    if not is_infra(r):  # an infra error says nothing about H0
                        prot_runs.setdefault(r["task"], []).append(int(r["passed"]))
            if pmode == "screen":  # qualified by the H0 screening runs (stage h0)
                scr = self.state.get("screen_runs") or {}
                prot_runs = {t: list(scr.get(t) or []) for t in prot_split}
            elif pmode in (
                "prior",
                "full_benchmark",
                "held_out",
            ):  # the pre-registered prior record
                pri = self.state.get("prior_protect_runs") or {}
                prot_runs = {t: list(pri.get(t) or []) for t in prot_split}
            prot = (
                protected_tasks(
                    prot_runs,
                    c["protected_lcb"],
                    mode="all_pass"
                    if pmode in ("screen", "prior", "full_benchmark", "held_out")
                    else pmode,
                )
                if prot_runs
                else {}
            )
            protected = [t for t, v in prot.items() if v["protected"]]
            ab_tasks = list(val) + [t for t in protected if t not in val]
            if pmode == "control":  # a distinct protected split runs beside val
                ab_tasks = list(val) + self._protected_extra()
            if self.tracker:
                self.tracker.event(
                    stage="ab",
                    phase="start",
                    status="running",
                    ab_stage=stage,
                    criteria_hash=report["criteria_hash"],
                    incumbent=inc.name,
                    candidate=cand.name,
                    val_tasks=val,
                    protected=protected
                    if pmode != "control"
                    else "from this A/B's control runs",
                    k_ab=c["k_ab"],
                    n_runs_planned=2 * len(ab_tasks) * c["k_ab"],
                )
            recs = self._run_set(
                stage, "A", inc, ab_tasks, c["k_ab"], interleave_with=("B", cand)
            )
        except BudgetStop as exc:
            report.update(
                ab_stage=stage,
                incumbent={"name": inc.name, "sha": inc.sha},
                candidate={"name": cand.name, "sha": cand.sha},
                decision={"accept": False, "reason": f"budget stop mid-A/B: {exc}"},
                budget_stop=True,
            )
            write_json(rep_path, report)
            if self.tracker:
                self.tracker.event(
                    stage="ab",
                    phase="end",
                    status="budget_stop",
                    ab_stage=stage,
                    criteria_hash=report["criteria_hash"],
                    record=str(rep_path),
                )
            raise
        # infra errors (after retries) drop the whole (task, rep) pair from both arms
        pairs, excluded = pair_runs(recs, "A", "B")
        if pmode == "control":
            prot = control_protected(
                pairs,
                self._protected_extra() or list(val),
                int(c.get("protected_min_passes") or c["k_ab"]),
            )
            protected = [t for t, v in prot.items() if v["protected"]]
        dec = decide(pairs, protected, crit, gain_tasks=val)
        # an A/B whose candidate never reached the agent is an A/A: infra, not a rejection
        ctx = candidate_context([r for r in recs if r.get("arm") == "B"])
        not_in_context = ctx["applies"] and not ctx["in_context"]
        if not_in_context:
            dec = {
                **dec,
                "accept": False,
                "infra": True,
                "reason": (
                    "infra: candidate_not_in_context: in none of the "
                    f"{ctx['n_scored']} scored B run(s) was the candidate's text in the "
                    "agent's system prompt or an edited file opened (the A/B was an A/A)"
                ),
            }
        # followed-change measure (behaviour.py): did the B runs act on the change?
        spec = (self.state.get("behaviour_specs") or {}).get(cand.sha)
        fc = behaviour_summary(
            [r for r in recs if r.get("arm") == "B"],
            [r for r in recs if r.get("arm") == "A"],
            spec,
            ctx,
            rendered=getattr(cand, "kind", "text") == "text",
            pre_ab=(self.state.get("behaviour_validation") or {}).get(cand.sha),
        )
        fixer_note = (
            ignored_note(fc, ctx)
            if not dec["accept"] and not dec.get("infra")
            else None
        )
        if dec["accept"]:
            self.state.pop("fixer_note", None)  # a new incumbent: nothing pending
        elif fixer_note and self.cfg.get("fixer_ignored_note"):
            self.state["fixer_note"] = {
                "note": fixer_note,
                "from_ab": stage,
                "round": _round_of(stage),
                "used_by": None,
            }
            if category is not None:  # tagged at birth: a halt before the caller's tag
                self.state["fixer_note"]["category"] = category  # cannot strand it
        self._save_state()
        note = None
        if not protected:
            note = (
                f"no protected task qualified (mode {pmode}; Wilson LCB >= {c['protected_lcb']} for the plan rule; "
                f"k_protect={c['k_protect']}; candidates {sorted(prot_runs)})"
                if pmode != "control"
                else f"no protected-set task passed by the incumbent in >= {c.get('protected_min_passes')} "
                f"of {c['k_ab']} control runs"
            )
        report.update(
            ab_stage=stage,
            incumbent={"name": inc.name, "sha": inc.sha},
            candidate={"name": cand.name, "sha": cand.sha},
            val_tasks=val,
            ab_tasks=ab_tasks,
            k_ab=c["k_ab"],
            k_protect=c["k_protect"],
            protected_split=prot_split,
            protected_source="protected split (distinct from val)"
            if pmode == "control" and self._protected_extra()
            else "val control runs (same runs as the gain)"
            if pmode == "control"
            else "pre-registered prior H0 record (always_pass tasks of search + val)"
            if pmode == "prior"
            else "pre-registered fixed subset of the always-pass tasks (distinct from the "
            "check split)"
            if pmode in ("full_benchmark", "held_out")
            else "H0 protect runs",
            protected_selection=prot,
            protected=protected,
            protected_deltas=dec.get("protected_deltas"),
            non_inferiority_margin=c["tolerance"],
            route=route_for(c, "dispose"),
            protected_note=note,
            pairs={t: {"A": a, "B": b} for t, (a, b) in pairs.items()},
            candidate_context=ctx,
            candidate_not_in_context=not_in_context,
            followed_change=fc,
            fixer_note_next_round=fixer_note,
            decision=dec,
            n_excluded_infra=len(excluded),
            excluded_infra=excluded,
            run_ids=[r["run_id"] for r in recs],
            cost_usd=round(self.guard.spent - spent0, 6),
        )
        write_json(rep_path, report)
        if self.tracker:
            bs = dec.get("bootstrap") or {}
            self.tracker.event(
                stage="ab",
                phase="end",
                status="accept"
                if dec["accept"]
                else ("infra" if dec.get("infra") else "reject"),
                candidate_not_in_context=not_in_context,
                followed_rate=fc.get("rate"),
                followed_null_reason=fc.get("null_reason"),
                in_context_rate=fc.get("in_context_rate"),
                ab_stage=stage,
                criteria_hash=report["criteria_hash"],
                point=bs.get("point"),
                lower_bound=bs.get("lower_bound"),
                lower_bound_ok=dec["lower_bound_ok"],
                protected_ok=dec["protected_ok"],
                protected=protected,
                n_runs=len(recs),
                n_excluded_infra=len(excluded),
                cost_usd=round(self.guard.spent - spent0, 6),
                record=str(rep_path),
            )
        return dec

    # ---- rounds beyond round 1's first candidate (full-run profile) ---------------------
    def _rounds_log(self) -> list[dict]:
        log = self.state.get("rounds_log")
        if log is None:
            first = [
                {
                    "cand": 1,
                    "category": (self.state.get("agreed") or {}).get("category"),
                    "finding_id": (self.state.get("agreed") or {}).get("finding_id"),
                    "name": Harness(Path(self.state["candidate"])).name
                    if self.state.get("candidate")
                    else "H1",
                    "candidate": self.state.get("candidate"),
                    "fix": str(self.out / "fix.json"),
                    "ab": str(self.out / "ab_report.json"),
                    "accept": any(
                        a.get("round") == 1 and a.get("cand") == 1
                        for a in self.state.get("accepted_changes") or []
                    ),
                    "done": True,
                }
            ]
            log = [
                {
                    "round": 1,
                    "search_stage": "h0",
                    "jury": str(self.out / "jury.json"),
                    "agreed": [
                        f.get("category") for f in self.state.get("agreed_all") or []
                    ],
                    "agreed_findings": self.state.get("agreed_all") or [],
                    "cands": first if self.state.get("agreed") else [],
                    "done": False,
                }
            ]
            self.state["rounds_log"] = log
            self._save_state()
        return log

    def _note_category(self, stage: str, category: str | None) -> None:
        """Tag the fixer note an A/B just left (behaviour.ignored_note) with its class."""
        pend = self.state.get("fixer_note") or {}
        if pend.get("from_ab") == stage and "category" not in pend:
            pend["category"] = category
            self._save_state()

    def _retry_class(self) -> str | None:
        """The class whose candidate was in context but ignored (an unused fixer note): it
        is tried again on the same incumbent, first and with the note, in a later round (once
        per ignored rejection: a new rejection with a new note re-arms it)."""
        pend = self.state.get("fixer_note") or {}
        return (
            pend.get("category")
            if pend.get("note") and not pend.get("used_by")
            else None
        )

    def _untried(self, findings: list[dict], used: set) -> dict | None:
        """The next agreed finding class not used in this round (``used``) and not yet tried
        on the current incumbent in an earlier round, except the class of an ignored
        candidate (``_retry_class``), which is retried once with the fixer note."""
        if self._findings_mode():
            return self._untried_findings(findings, used)
        sha = self.h("incumbent").sha
        tried = {
            (t.get("category"), t.get("incumbent_sha"))
            for t in self.state.get("tried") or []
        }
        retry = self._retry_class()
        # the ignored class goes first, so the note reaches the fixer of the change it is
        # about (not a fixer working on another class)
        for f in findings:
            if retry is not None and f.get("category") == retry and retry not in used:
                return f
        for f in findings:
            cat = f.get("category")
            if cat not in used and (cat, sha) not in tried:
                return f
        return None

    def _round_candidates(self, rec: dict) -> None:
        """Up to max_candidates fixer candidates for this round, one per agreed class not yet
        tried on the incumbent. Each is built on and A/B'd against the CURRENT incumbent, so
        a candidate accepted earlier in the round is kept by the next one."""
        m = int(self.cfg.get("max_candidates") or 1)
        r = rec["round"]
        while True:
            open_c = [x for x in rec["cands"] if not x.get("done")]
            if open_c:
                cr = open_c[0]
            else:
                if len(rec["cands"]) >= m:
                    return
                finding = self._untried(
                    rec.get("agreed_findings") or [],
                    {
                        (x.get("finding_id") or x.get("category"))
                        if self._findings_mode()
                        else x.get("category")
                        for x in rec["cands"]
                    },
                )
                if finding is None:
                    rec.setdefault(
                        "note",
                        "no further agreed class untried on the current incumbent",
                    )
                    self._save_state()
                    return
                self._precheck(
                    f"fix r{r}c{len(rec['cands']) + 1} + its A/B",
                    self._ab_runs_planned(),
                    n_llm=1,
                )
                n = int(self.state.get("n_cands") or 0) + 1
                self.state["n_cands"] = n
                cr = {
                    "cand": len(rec["cands"]) + 1,
                    "category": finding.get("category"),
                    "finding_id": finding.get("finding_id"),
                    "finding": finding,
                    "name": f"H{n}",
                    "incumbent_sha": self.h("incumbent").sha,
                    "done": False,
                }
                rec["cands"].append(cr)
                self.state.setdefault("tried", []).append(
                    {
                        "round": r,
                        "cand": cr["cand"],
                        "category": cr["category"],
                        "incumbent_sha": cr["incumbent_sha"],
                        **({"finding": finding} if self._findings_mode() else {}),
                    }
                )
                self._save_state()
            tag = f"r{r}c{cr['cand']}"
            if "candidate" not in cr:
                res = self._fix(cr["finding"], cr["name"], tag)
                cr["candidate"] = res.get("candidate")
                cr["fix"] = str(self.out / "rounds" / f"{tag}_fix.json")
                self._save_state()
            if cr["candidate"]:
                rep_path = self.out / "rounds" / f"{tag}_ab.json"
                dec = self._ab(
                    Harness(Path(cr["candidate"])),
                    f"dispose_{tag}",
                    rep_path,
                    category=cr.get("category"),
                    finding_id=cr.get("finding_id"),
                )
                self._note_category(f"dispose_{tag}", cr.get("category"))
                cr["ab"] = str(rep_path)
                cr["accept"] = bool(dec.get("accept"))
                if dec.get("infra"):  # never reached the agent: infra, not a rejection
                    cr["infra"] = True
                    cr["reason"] = dec.get("reason")
                self._accept_if(dec, cr["candidate"], r, cr["cand"], rep_path)
            else:
                cr["accept"] = False
                cr["reason"] = "fixer produced no candidate"
            cr["done"] = True
            self._save_state()
            if self.tracker:
                self.tracker.after_stage(f"dispose.{tag}", "ok")

    def _more_rounds(self) -> None:
        """Round 1's remaining candidates, then rounds 2..rounds: the incumbent on the search
        tasks (k_search, fresh runs), the jury on those runs (no 2-of-3 class: no fixer that
        round), then up to max_candidates candidates. Progress is kept in state.rounds_log, so
        a resume continues where it stopped (finished runs are reused, finished jury and fixer
        calls are not repeated)."""
        c = self.cfg
        n_rounds = int(c.get("rounds") or 1)
        log = self._rounds_log()
        if self.state.get("jury_skip") == "no_failures":
            self._stop_search_no_failures(1)
        for r in range(1, n_rounds + 1):
            if self.state.get("search_stop") and len(log) < r:
                break  # the incumbent failed no search run: later rounds have nothing to fix
            if self.fm and len(log) < r and self._stop_rule_hit(r):
                self.state["search_stop"] = {
                    "reason": "no_new_high_two_rounds",
                    "round": r,
                    "note": "two consecutive rounds with no new high-severity finding",
                }
                self._save_state()
                break
            if len(log) < r:
                log.append(
                    {
                        "round": r,
                        "search_stage": f"search_r{r}",
                        "cands": [],
                        "done": False,
                    }
                )
                self._save_state()
            rec = log[r - 1]
            if rec.get("done"):
                continue
            if r > 1 and "agreed" not in rec:
                self._precheck(
                    f"round {r}: search + jury + one A/B",
                    len(self.state["split"]["search"]) * int(c["k_search"])
                    + self._ab_runs_planned()
                    + (self._fm_screen_runs() if self.fm else 0),
                    # the fixer; the jury below is priced per seat; the full method adds its
                    # confirm and synthesis calls (full_loop._fm_round_llm)
                    n_llm=1 + (self._fm_round_llm() if self.fm else 0),
                    jury_usd=self._jury_usd(),
                )
                inc = self.h("incumbent")
                rec["incumbent"] = {"name": inc.name, "sha": inc.sha}
                recs = self._run_set(
                    f"search_r{r}",
                    "inc",
                    inc,
                    self.state["split"]["search"],
                    c["k_search"],
                )
                rec["search_pass"] = [int(x["passed"]) for x in recs]
                ag = self._jury(recs, f"r{r}")
                rec["jury"] = str(self.out / f"jury_r{r}.json")
                rec["agreed"] = [f.get("category") for f in ag.get("agreed") or []]
                rec["agreed_findings"] = ag.get("agreed") or []
                if ag.get("skipped"):
                    rec["skipped"] = ag["skipped"]
                    rec["note"] = (
                        f"{SKIP_REASONS[ag['skipped']]}: no fixer, no A/B this round"
                    )
                    if ag["skipped"] == "no_failures":
                        self._stop_search_no_failures(r)
                elif not rec["agreed"]:
                    rec["note"] = (
                        "no 2-of-3 jury agreement: no fixer, no A/B this round"
                    )
                    if self.tracker:
                        self.tracker.event(
                            stage="fix",
                            phase="gate",
                            status="skipped_no_consensus",
                            round=r,
                            answered=ag.get("answered"),
                            votes=ag.get("votes"),
                            incumbent_kept=self.state.get("incumbent"),
                        )
                self._save_state()
            self._round_candidates(rec)
            rec["done"] = True
            rec["incumbent_after"] = self.h("incumbent").name
            self._save_state()
            write_json(self.out / "rounds.json", {"rounds": log})
            if self.tracker:
                self.tracker.event(
                    stage="round",
                    phase="end",
                    status="ok",
                    round=r,
                    agreed=rec.get("agreed"),
                    candidates=[
                        {k: x.get(k) for k in ("name", "category", "accept")}
                        for x in rec["cands"]
                    ],
                    incumbent=rec["incumbent_after"],
                    spent_usd=round(self.guard.spent, 6),
                )
                self.tracker.after_stage(f"dispose.r{r}", "ok")

    def _stop_search_no_failures(self, r: int) -> None:
        """The incumbent failed no search run in round ``r``: no later round is started (it
        would re-run the same search split for a jury with nothing to explain)."""
        if self.state.get("search_stop"):
            return
        self.state["search_stop"] = {
            "reason": "no_failures",
            "round": r,
            "note": SKIP_REASONS["no_failures"],
        }
        self._save_state()
        if self.tracker:
            self.tracker.event(
                stage="round",
                phase="stop",
                status="no_failures",
                round=r,
                incumbent=self.h("incumbent").name,
            )

    def expected_run_usd(self) -> float | None:
        """Expected cost of one agent run: the most expensive metered agent run so far in this
        run (None before any). The final stage reserves at least this much per run."""
        costs = [
            float(r["cost_usd"])
            for r in self.finished.values()
            if r.get("cost_metered")
            and not r.get("no_model_call")
            and isinstance(r.get("cost_usd"), (int, float))
        ]
        exp = max(costs) if costs else 0.0
        return round(exp, 6) if exp > 0 else None

    def stage_final(self):
        test = self.state["split"]["test"]
        h0, cur = self.h("H0"), self.h("incumbent")
        if hasattr(self.runner, "final_run_budget_usd"):
            # one fixed ceiling for every final run of both arms (raises BudgetStop up front)
            self.runner.final_run_budget_usd = self._final_budget(test)
        if self.tracker:  # the run tracker's final_progress total (run_tracker.py)
            self.tracker.event(
                stage="final",
                phase="plan",
                status="running",
                n_tasks=len(test),
                k_final=int(self.cfg["k_final"]),
                n_runs_total=2 * len(test) * int(self.cfg["k_final"]),
            )
        self._run_set(
            "final",
            "H0",
            h0,
            test,
            self.cfg["k_final"],
            interleave_with=("current", cur),
        )
        self._mark("final")

    def stage_results(self):
        """$0: the paired H0 vs H-PD final with CIs -> results.json["results"] + results.md."""
        from pdrl_loop.results import run_md, run_results

        res = run_results(
            self.out,
            cfg=self.cfg,
            state=self.state,
            dataset=self.ds.name,
            spent_usd=self.guard.spent,
            fake=self.fake,
        )
        res["calls_sum"] = sum_calls(self.out / "calls.jsonl")
        extra_md = ""
        if self.fm:
            from pdrl_loop.kinds import by_kind_arms

            fin = [r for r in read_jsonl(self.runs_path) if r.get("stage") == "final"]
            cat_of = self.ds.category if hasattr(self.ds, "category") else (lambda t: None)
            res["final_by_kind"] = by_kind_arms(fin, ("H0", "current"), cat_of, dataset=self.ds.name)
        if self.cfg.get("split_mode") == "functional":
            res["label"], res["in_sample"] = FUNCTIONAL_LABEL, True
        if self.fm:
            res["full_method"] = self._full_report()
            write_json(self.out / "full_method.json", res["full_method"])
            extra_md = self._full_md(res["full_method"], res.get("final_by_kind"))
        write_json(self.out / "final_results.json", res)
        (self.out / "results.md").write_text(
            run_md(res, self.tracker.run_id if self.tracker else None) + extra_md
        )
        if self.tracker:
            f = res["final"]
            self.tracker.update_manifest(
                results={
                    "reading": f.get("reading"),
                    "delta_pp": f.get("delta_pp"),
                    "delta_ci_pp": f.get("delta_ci_pp"),
                    "label": res.get("label"),
                }
            )
        self._mark("results")

    # ---- driver ----------------------------------------------------------
    def run(self, stages=STAGES) -> dict:
        halted, crashed = None, None
        self._reopen_guard_refused_fix()
        self._reopen_guard_refused_cands()
        for s in STAGES:
            if s not in stages or self._done(s):
                continue
            if self.tracker:
                self.tracker.stage_start(s, self.guard.spent)
            # search stages keep the final-stage reserve back; the final runs with it
            self.guard.floor_usd = self._final_reserve() if s in SEARCH_STAGES else 0.0
            try:
                getattr(self, f"stage_{s}")()
            except BudgetStop as exc:
                self._budget_stop(s, exc)
                self._close_stage(s, "budget_stop", exc)
                continue
            except SmokeStop as exc:
                # --smoke cannot exercise every stage: stop, no more spend, incomplete_smoke
                if self.tracker:
                    self.tracker.event(
                        stage=s,
                        phase="smoke_stop",
                        status="incomplete_smoke",
                        reason=exc.reason,
                        detail=str(exc)[:2000],
                    )
                self._close_stage(s, "smoke_stop", exc)
                break
            except Halt as exc:
                halted = str(exc)
                self._close_stage(
                    s, "halted", exc, getattr(exc, "traceback_path", None)
                )
                break
            except Exception as exc:  # noqa: BLE001 - a driver bug: still close, write results, sync
                tb = self.tracker.write_traceback(s, exc) if self.tracker else None
                crashed = f"{s}: {type(exc).__name__}: {exc}"
                append_jsonl(
                    self.out / "halts.jsonl",
                    {
                        "t": now(),
                        "stage": s,
                        "error_class": type(exc).__name__,
                        "reason": str(exc)[:2000],
                        "traceback_path": tb,
                        "kind": "crash",
                    },
                )
                self._close_stage(s, "crashed", exc, tb)
                break
            self._close_stage(s, "ok")
        return self.write_results(halted or crashed, crashed=bool(crashed))

    def _close_stage(self, s, status, exc=None, tb=None):
        if not self.tracker:
            return
        self.write_results(
            None if status in ("ok", "budget_stop", "smoke_stop") else str(exc),
            crashed=status == "crashed",
            final=False,
        )
        self.tracker.update_manifest(
            stages_done=list(self.state["done"]),
            spent_usd=round(self.guard.spent, 6),
            **self._harness_manifest(),
        )
        self.tracker.stage_end(
            s, status, self.guard.spent, error=exc, traceback_path=tb
        )

    def _budget_stop(self, stage: str, exc: BaseException) -> None:
        """Clean stop of the search: record why, mark every search stage done (nothing more is
        searched), keep the incumbent as it is; the final and results stages then run."""
        rec = {
            "stage": stage,
            "reason": str(exc)[:2000],
            "spent_usd": round(self.guard.spent, 6),
            "committed_usd": round(self.guard.committed, 6),
            "floor_usd": self.guard.floor_usd,
            "cap_usd": self.guard.cap_usd,
            "incumbent": self.state.get("incumbent"),
            "n_accepted": len(self.state.get("accepted_changes") or []),
            "at": now(),
        }
        self.state["budget_stop"] = rec
        skipped = [s for s in SEARCH_STAGES if not self._done(s)]
        for s in skipped:
            self.state["done"].append(s)
        if self.state.get("rounds_log") is not None:
            write_json(
                self.out / "rounds.json",
                {"rounds": self.state["rounds_log"], "budget_stop": rec},
            )
        self._save_state()
        if self.tracker:
            self.tracker.event(
                stage="budget",
                phase="stop",
                status="budget_stop",
                stages_skipped=skipped,
                stopped_in=stage,
                **{k: v for k, v in rec.items() if k != "stage"},
            )
            self.tracker.update_manifest(budget_stop=rec)

    def _smoke_gaps(self, runs: list[dict]) -> list[dict]:
        """Why a --smoke run did NOT exercise every stage ([] when it did): a smoke whose H0
        screen found no failure, or that skipped the jury, the fix or the A/B, or stopped on
        budget, is ``incomplete_smoke`` with these reasons, never ``complete``."""
        st, gaps = self.state, []
        if st.get("smoke_stop"):
            stop = st["smoke_stop"]
            return [
                {
                    "stage": "h0",
                    "reason": stop.get("reason"),
                    "detail": stop.get("detail"),
                }
            ]
        if st.get("budget_stop"):
            gaps.append(
                {
                    "stage": st["budget_stop"].get("stage"),
                    "reason": "budget_stop",
                    "detail": st["budget_stop"].get("reason"),
                }
            )
        if "jury" in st["done"] and st.get("jury_skip"):
            why = st["jury_skip"]
            gaps.append(
                {
                    "stage": "jury",
                    "reason": f"skipped_{why}",
                    "detail": SKIP_REASONS.get(why, why),
                }
            )
        if "fix" in st["done"] and not st.get("candidate"):
            why = st.get("fix_skipped")
            gaps.append(
                {
                    "stage": "fix",
                    "reason": f"skipped_{why}" if why else "no_candidate",
                    "detail": SKIP_REASONS.get(why, why)
                    if why
                    else "the fixer produced no candidate (leak check or invalid edits)",
                }
            )
        if "dispose" in st["done"]:
            rep = self.out / "ab_report.json"
            ab = json.loads(rep.read_text()) if rep.is_file() else {}
            ran = [r for r in runs if r.get("stage") == "dispose"]
            if ab.get("candidate_not_in_context"):
                gaps.append(
                    {
                        "stage": "dispose",
                        "reason": "candidate_not_in_context",
                        "detail": (ab.get("decision") or {}).get("reason"),
                    }
                )
            if ab.get("skipped") or ab.get("budget_stop") or not ran:
                gaps.append(
                    {
                        "stage": "dispose",
                        "reason": "ab_skipped",
                        "detail": (ab.get("decision") or {}).get("reason")
                        or "no A/B run was made",
                    }
                )
        if "final" in st["done"] and not any(r.get("stage") == "final" for r in runs):
            gaps.append(
                {"stage": "final", "reason": "no_final_runs", "detail": "no final run"}
            )
        if st.get("final_budget_stop"):
            gaps.append(
                {
                    "stage": "final",
                    "reason": "budget_stop",
                    "detail": st["final_budget_stop"].get("reason"),
                }
            )
        return gaps

    def _harness_manifest(self) -> dict:
        out = {}
        try:
            h0 = self.h("H0")
            inc = self.h("incumbent")
            out["harness"] = {
                "start": self.start,
                "H0": {"name": h0.name, "sha256": h0.sha},
                "incumbent": {"name": inc.name, "sha256": inc.sha},
                "candidate": (
                    {
                        "name": Harness(Path(self.state["candidate"])).name,
                        "sha256": Harness(Path(self.state["candidate"])).sha,
                    }
                    if self.state.get("candidate")
                    else None
                ),
                "accepted": self.state.get("accepted"),
                "accepted_changes": self.state.get("accepted_changes") or [],
            }
        except KeyError:
            out["harness"] = {"start": self.start}
        if self.state.get("split"):
            out["split"] = {
                "ids": self.state["split"],
                "sha256": self.state.get("split_sha256"),
                "registered_sha256": self.state.get("registered_sha256"),
                "search_selection_note": self.state.get("h0_screen_note"),
                "h0_failed": self.state.get("h0_failed"),
            }
        return out

    def write_results(
        self, halted: str | None, *, crashed: bool = False, final: bool = True
    ) -> dict:
        from pdrl_loop.results import load_runs, stage_arm_groups

        runs = load_runs(self.out)
        for r in runs:
            r.pop(
                "grade_detail", None
            )  # grader detail stays in grader/ + runs.jsonl only, never in summaries
            r.pop("isolation_record", None)
            r.pop("driver_config", None)
        groups = stage_arm_groups(runs)
        ledger = read_jsonl(self.out / "ledger.jsonl")
        by_role = {}
        for ev in ledger:
            if ev.get("event") == "settle":
                role = ev.get("role") or ev.get("label", "").split(":")[0]
                by_role[role] = round(
                    by_role.get(role, 0.0) + float(ev.get("actual_usd") or 0), 6
                )
        jury = (
            json.loads((self.out / "jury.json").read_text())
            if (self.out / "jury.json").is_file()
            else {}
        )
        run_errors = [
            {
                "run_id": r["run_id"],
                "stage": r["stage"],
                "task": r["task"],
                "error": r.get("error"),
                "grade_error": r.get("grade_error"),
            }
            for r in runs
            if (r.get("error") or r.get("grade_error")) and not is_infra(r)
        ]
        # infra errors are handled (retried, then the pair excluded and reported), so they
        # are listed apart and do not mark the run "complete_with_run_errors"
        infra_errors = [
            {
                "run_id": r["run_id"],
                "stage": r["stage"],
                "arm": r.get("arm"),
                "task": r["task"],
                "rep": r.get("rep"),
                "attempt": r.get("attempt", 0),
                "reason": infra_reason(r),
            }
            for r in runs
            if is_infra(r)
        ]
        all_done = all(s in self.state["done"] for s in STAGES)
        screen_done = bool(self.cfg.get("screen_only")) and all(
            s in self.state["done"] for s in SCREEN_ONLY_STAGES
        )
        smoke_gaps = (
            self._smoke_gaps(runs) if self.cfg.get("smoke") and not halted else []
        )
        status = (
            "crashed"
            if crashed
            else "halted"
            if halted
            else "incomplete_smoke"
            if smoke_gaps and (all_done or self.state.get("smoke_stop"))
            else "screen_complete"
            if screen_done and not run_errors
            else "screen_complete_with_run_errors"
            if screen_done
            else "complete"
            if all_done and not run_errors
            else "complete_with_run_errors"
            if all_done
            else "partial"
        )
        res = {
            "pdrl_loop_version": __version__,
            "run_id": self.tracker.run_id if self.tracker else None,
            "dataset": self.ds.name,
            "license": self.ds.license(),
            "status": status,
            "fake_model": self.fake,
            "config": {k: v for k, v in self.cfg.items()},
            "start_harness": self.start,
            "stages_done": self.state["done"],
            "halted": halted,
            "split_sha256": self.state.get("split_sha256"),
            "registered_split_sha256": self.state.get("registered_sha256"),
            "search_selection_note": self.state.get("h0_screen_note"),
            "incumbent": self.state.get("incumbent"),
            "accepted": self.state.get("accepted"),
            "accepted_changes": self.state.get("accepted_changes") or [],
            "rounds": self.state.get("rounds_log"),
            "budget_stop": self.state.get("budget_stop"),
            "final_reserve_usd": self._final_reserve(),
            "runs": runs,
            "run_errors": run_errors,
            "infra_errors": infra_errors,
            "search_stop": self.state.get("search_stop"),
            "overspend_stop": self.state.get("overspend_stop"),
            "smoke_incomplete": smoke_gaps or None,
            "by_stage_arm": groups,
            "model_calls": {
                j: {
                    k: v.get(k)
                    for k in (
                        "model",
                        "route",
                        "cost_usd",
                        "tokens",
                        "wall_s",
                        "error",
                        "request_id",
                    )
                }
                for j, v in (jury.get("verdicts") or {}).items()
            },
            "cost_by_role_usd": by_role,
            "guard": self.guard.summary(),
            "results": (
                json.loads((self.out / "final_results.json").read_text())
                if "results" in self.state["done"]
                and (self.out / "final_results.json").is_file()
                else None
            ),
            "wall_s_total": round(time.monotonic() - self.t0, 2),
            "host": platform.node(),
            "python": platform.python_version(),
            "finished_at": now(),
        }
        write_json(self.out / "results.json", res)
        stop = self.state.get("smoke_stop")
        if (
            stop
            and status == "incomplete_smoke"
            and "results" not in self.state["done"]
        ):
            # a smoke stopped before the final (no_h0_failure, budget_stop): stage_results
            # never runs, so results.md says why here (status, reason, screened tasks)
            from pdrl_loop.results import smoke_stop_md

            (self.out / "results.md").write_text(smoke_stop_md(res, stop))
        if self.tracker and final:
            self.tracker.update_manifest(
                status=status,
                halted=halted,
                smoke_incomplete=smoke_gaps or None,
                end_utc=now(),
                stages_done=list(self.state["done"]),
                spent_usd=round(self.guard.spent, 6),
                run_errors=len(run_errors),
                **self._harness_manifest(),
            )
        return res


def manifest_models(cfg: dict) -> dict:
    return {"agent": cfg["model"], "judges": dict(JUDGE_MODELS), "fixer": FIXER_MODEL}
