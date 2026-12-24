"""Results: the per-run final table (stage "results") and the cross-run comparison.

Per run (``results.json`` key ``results`` + ``results.md``): the paired FINAL on the test
split, H0 (arm "H0") vs H-PD (arm "current" = the last accepted harness, = H0 when none was
accepted; both arms are always run). Pass rate per arm and the paired delta in percentage
points, each with a 95% CI from a seeded hierarchical bootstrap (tasks, then runs), the
reading word (proven gain / not proven / proven loss), cost and tokens per arm.

Across runs (``python -m pdrl_loop summarize --runs DIR --out FILE``): the latest
VERIFIED-COMPLETE non-fake run per dataset (status complete, results stage done, the stored
numbers re-derived from runs.jsonl and equal), one table row each, plus context rows from
citations.json (published numbers only; never a paired arm), and a headroom section per
dataset (H0 pass on the search tasks, H0 and H-PD on test) so a 'not proven' row with no room
to improve reads as such. A pinned dataset ref shows a short name in the tables; the full ref
is a footnote and the JSON ``dataset_pin`` field.

Also: ``prior_h0`` scans earlier runs in a run store for the tasks the start harness H0
failed (search split preference) and passed (protected-task preference).
"""

from __future__ import annotations

import json
import re
from pathlib import Path

from pdrl_loop.behaviour import (
    NO_MATCHABLE_RUNS,
    NO_SPEC,
    SPEC_BASELINE_UNCHECKED,
    SPEC_MATCHED_NOTHING,
    SPEC_UNVALIDATED,
)
from pdrl_loop.infra import effective, is_infra, pair_runs
from pdrl_loop.stats import paired_final
from pdrl_loop.util import append_jsonl, now, read_jsonl, write_json

PKG = Path(__file__).resolve().parent
H0_ARM, HPD_ARM = "H0", "current"
SMOKE_LABEL = "SMOKE (n tiny, not a paper result)"
#: split mode full_benchmark: every task is scored, searched / checked ones included.
FULL_BENCHMARK_LABEL = (
    "in-sample, full-benchmark scoring as in MILO; held-out claims come from other "
    "benchmarks"
)
#: --smoke (one task reused as search, val and test): the run checks the pipeline only.
SMOKE_OVERLAP_LABEL = (
    "smoke: pipeline check, no claim (one task used for search, val AND test)"
)
TOKEN_CLASSES = ("input", "cache_read", "cache_write", "output", "thinking")
COLUMNS = (
    "dataset",
    "model",
    "effort",
    "n test tasks x k",
    "H0 pass% [CI]",
    "H-PD pass% [CI]",
    "delta pp [CI]",
    "reading",
    "accepted changes",
    "cost",
)


def load_citations(path: Path | None = None) -> list[dict]:
    return json.loads(Path(path or PKG / "citations.json").read_text())["rows"]


# ---- prior H0 outcomes ------------------------------------------------------------------
def _slug_of_dir(name: str) -> str | None:
    m = re.fullmatch(r"(.+)-(\d+)-[0-9a-f]{7}", name)
    return m.group(1) if m else None


def _rec_identity(r: dict, m: dict) -> dict:
    """agent / driver / start harness of one H0 record: the record's own fields first (every
    runner writes ``driver`` and ``start_harness``; the product runner ``agent``), then the
    run manifest's ``identity``. A legacy record without ``agent`` is the bare CLI arm."""
    ident = m.get("identity") or {}
    start = r.get("start_harness")
    start = start.get("name") if isinstance(start, dict) else start
    if not start:
        start = ((m.get("harness") or {}).get("start") or {}).get("name") or ident.get(
            "start"
        )
    return {
        "agent": r.get("agent") or ident.get("agent") or "bare",
        "driver": r.get("driver") or ident.get("driver"),
        "start": start,
    }


def prior_h0(
    runs_root: Path,
    slug: str,
    *,
    model: str | None = None,
    agent: str | None = None,
    driver: str | None = None,
    start: str | None = None,
    skip: Path | None = None,
    only: list[str] | None = None,
) -> dict:
    """H0 outcomes per task from earlier NON-fake runs of this dataset in ``runs_root``.

    Counted: run records with arm H0 (stages h0 / protect / final) without a runner or
    grader error or an infra error, from runs whose manifest says fake_model false and (when
    given) the same agent model, and -- per record -- the same agent, driver and start harness
    (loop.run_identity): a bare-CLI H0 failure says nothing about Aida+ and the reverse; a
    record whose identity is unknown is not counted. ``fail``: tasks with at least one H0
    failure, highest fail rate first; ``pass``: tasks H0 always passed, most runs first."""
    root = Path(runs_root)
    by_task: dict[str, list[int]] = {}
    scanned = []
    want = {
        k: v
        for k, v in (("agent", agent), ("driver", driver), ("start", start))
        if v is not None
    }
    if root.is_dir():
        for d in sorted(root.iterdir()):
            if (
                not d.is_dir()
                or _slug_of_dir(d.name) != slug
                or (skip and d.resolve() == Path(skip).resolve())
                or (only is not None and d.name not in set(only))
            ):
                continue
            mp = d / "manifest.json"
            if not mp.is_file() or not (d / "runs.jsonl").is_file():
                continue
            try:
                m = json.loads(mp.read_text())
            except ValueError:
                continue
            if m.get("fake_model") is not False:
                continue
            run_model = (m.get("models") or {}).get("agent")
            if model and run_model != model:
                continue
            n = skipped = 0
            for r in read_jsonl(d / "runs.jsonl"):
                if r.get("arm") != H0_ARM or r.get("stage") not in (
                    "h0",
                    "protect",
                    "final",
                ):
                    continue
                if (
                    r.get("error")
                    or r.get("grade_error")
                    or r.get("infra_error")
                    or r.get("passed") is None
                ):
                    continue
                ident = _rec_identity(r, m)
                if any(ident.get(k) != v for k, v in want.items()):
                    skipped += 1
                    continue
                by_task.setdefault(r["task"], []).append(int(bool(r["passed"])))
                n += 1
            scanned.append(
                {
                    "run": d.name,
                    "model": run_model,
                    "h0_records": n,
                    "other_identity_skipped": skipped,
                }
            )
    fail = sorted(
        (t for t, xs in by_task.items() if sum(xs) < len(xs)),
        key=lambda t: (-(1 - sum(by_task[t]) / len(by_task[t])), -len(by_task[t]), t),
    )
    passed = sorted(
        (t for t, xs in by_task.items() if xs and sum(xs) == len(xs)),
        key=lambda t: (-len(by_task[t]), t),
    )
    return {
        "slug": slug,
        "model": model,
        "only_runs": list(only) if only is not None else None,
        "identity": want,
        "fail": fail,
        "pass": passed,
        "by_task": {
            t: {"n": len(xs), "passes": sum(xs)} for t, xs in sorted(by_task.items())
        },
        "runs_scanned": scanned,
    }


# ---- per-run results ----------------------------------------------------------------------
def unique_runs(runs: list[dict]) -> list[dict]:
    """One record per agent run id, the first written (the loop's resume rule). Runs written
    before resumes reused finished runs can repeat a run id; those repeats are dropped."""
    seen, out = set(), []
    for r in runs:
        rid = r.get("run_id")
        if rid is not None and rid in seen:
            continue
        if rid is not None:
            seen.add(rid)
        out.append(r)
    return out


def duplicate_run_ids(runs: list[dict]) -> list[str]:
    seen, dup = set(), []
    for r in runs:
        rid = r.get("run_id")
        if rid is None:
            continue
        if rid in seen and rid not in dup:
            dup.append(rid)
        seen.add(rid)
    return dup


def backfill_thinking(runs: list[dict], calls_path: Path) -> list[dict]:
    """Fill ``tokens.thinking`` of agent runs that lack it from calls.jsonl's per-message rows
    (``agent_msg``, one per API message id, matched on ``run_id_short``). The CLI's run summary
    has no thinking count; runs written before the loop summed it themselves show 0 otherwise.
    Thinking tokens are part of the output tokens (the API's output_tokens_details)."""
    calls_path = Path(calls_path)
    if not calls_path.is_file():
        return runs
    # A run's agent_msg rows are followed by its agent_run row; a run id written twice (a resume
    # before finished runs were reused) has two such groups, matched to its records in order.
    groups: dict[str, list[dict[str, int]]] = {}
    open_: dict[str, dict[str, int]] = {}
    for c in read_jsonl(calls_path):
        rid = str(c.get("run_id_short"))
        if c.get("kind") == "agent_run":
            groups.setdefault(rid, []).append(open_.pop(rid, {}))
        elif c.get("kind") == "agent_msg" and isinstance(
            c.get("thinking_tokens"), (int, float)
        ):
            msgs = open_.setdefault(rid, {})
            mid = c.get("message_id") or c.get("request_id") or f"row{len(msgs)}"
            msgs[mid] = int(c["thinking_tokens"])  # a repeated message id counts once
    for rid, msgs in open_.items():  # rows without a closing agent_run row
        groups.setdefault(rid, []).append(msgs)
    n_recs: dict[str, int] = {}
    for r in runs:
        n_recs[str(r.get("run_id"))] = n_recs.get(str(r.get("run_id")), 0) + 1
    for (
        rid,
        g,
    ) in groups.items():  # more groups than records: the extras join the last one
        n = n_recs.get(rid, 0)
        if 0 < n < len(g):
            tail: dict[str, int] = {}
            for m in g[n - 1 :]:
                tail.update(m)
            groups[rid] = g[: n - 1] + [tail]
    seen: dict[str, int] = {}
    out = []
    for r in runs:
        rid = str(r.get("run_id"))
        i = seen.get(rid, 0)
        seen[rid] = i + 1
        tok = r.get("tokens")
        g = groups.get(rid) or []
        msgs = g[i] if i < len(g) else None
        if isinstance(tok, dict) and tok.get("thinking") is None and msgs:
            r = {**r, "tokens": {**tok, "thinking": sum(msgs.values())}}
            r["thinking_source"] = "calls.jsonl agent_msg rows"
        out.append(r)
    return out


def load_runs(run_dir: Path) -> list[dict]:
    """runs.jsonl as the results use it: thinking back-filled, one record per run id."""
    run_dir = Path(run_dir)
    return unique_runs(
        backfill_thinking(read_jsonl(run_dir / "runs.jsonl"), run_dir / "calls.jsonl")
    )


def stage_arm_groups(runs: list[dict]) -> dict:
    """results.json ``by_stage_arm``: runs, passes, cost, wall and tokens per stage/arm."""
    groups: dict[str, dict] = {}
    for r in runs:
        g = groups.setdefault(
            f"{r['stage']}/{r['arm']}",
            {"n": 0, "passed": 0, "cost_usd": 0.0, "wall_s": 0.0, "tokens": {}},
        )
        g["n"] += 1
        g["passed"] += int(bool(r["passed"]))
        g["cost_usd"] = round(g["cost_usd"] + float(r.get("cost_usd") or 0), 6)
        g["wall_s"] = round(g["wall_s"] + float(r.get("wall_s") or 0), 3)
        for k, v in (r.get("tokens") or {}).items():
            if isinstance(v, (int, float)):
                g["tokens"][k] = g["tokens"].get(k, 0) + v
    return groups


def _arm_totals(recs: list[dict]) -> dict:
    tok = {k: 0 for k in TOKEN_CLASSES}
    cost = wall = 0.0
    for r in recs:
        cost += float(r.get("cost_usd") or 0)
        wall += float(r.get("wall_s") or 0)
        t = r.get("tokens") or {}
        for k in TOKEN_CLASSES:
            v = t.get(k, t.get("reasoning") if k == "thinking" else None)
            if isinstance(v, (int, float)):
                tok[k] += v
    n = len(recs)
    return {
        "n_runs": n,
        "cost_usd": round(cost, 6),
        "cost_usd_per_run": round(cost / n, 6) if n else None,
        "tokens": tok,
        "tokens_per_run": {k: round(v / n, 1) for k, v in tok.items()} if n else None,
        "wall_s": round(wall, 2),
    }


def final_pairs_ex(
    runs: list[dict],
) -> tuple[dict[str, tuple[list[int], list[int]]], list[dict]]:
    """The final's (task, rep) pairs aligned by rep, and the pairs dropped from BOTH arms
    because a run was still an infra error after its retries (infra.pair_runs)."""
    return pair_runs([r for r in runs if r.get("stage") == "final"], H0_ARM, HPD_ARM)


def final_pairs(runs: list[dict]) -> dict[str, tuple[list[int], list[int]]]:
    return final_pairs_ex(runs)[0]


def is_smoke(cfg: dict, n_tasks: int) -> bool:
    if cfg.get("split_mode") == "functional":  # labelled FUNCTIONAL CHECK by the loop
        return False
    return (
        bool(cfg.get("smoke"))
        or str(cfg.get("profile") or "").startswith("smoke")
        or n_tasks < 10
    )


def followed_report(run_dir: Path, runs: list[dict]) -> dict:
    """The followed-change measure (behaviour.py) of a run: per A/B, the fraction of scored
    B runs whose transcript shows the candidate's expected behaviour, beside the in-context
    rate and the A-arm control rate; and the same fraction over the final's scored H-PD runs
    (null when H-PD is H0 or carries no spec)."""
    run_dir = Path(run_dir)
    paths = [run_dir / "ab_report.json"] + sorted(
        (run_dir / "rounds").glob("*_ab.json")
    )
    abs_ = []
    for p in paths:
        if not p.is_file():
            continue
        ab = json.loads(p.read_text())
        fc = ab.get("followed_change")
        if not fc:
            continue
        abs_.append(
            {
                "ab_stage": ab.get("ab_stage"),
                "candidate": (ab.get("candidate") or {}).get("name"),
                "accept": (ab.get("decision") or {}).get("accept"),
                "behaviour": (fc.get("spec") or {}).get("summary"),
                **{
                    k: fc.get(k)
                    for k in (
                        "n_scored_b",
                        "n_matched",
                        "n_followed",
                        "rate",
                        "in_context_rate",
                        "control_n",
                        "control_rate",
                        "control_n_followed",
                        "null_reason",
                    )
                },
                "reliable": fc.get("reliable", True),
                "unreliable_reason": fc.get("unreliable_reason"),
                "spec_validation": (fc.get("spec_validation") or {}).get("status"),
                "fixer_note_next_round": ab.get("fixer_note_next_round"),
            }
        )
    fin = [
        r
        for r in effective(runs)
        if r.get("stage") == "final" and r.get("arm") == HPD_ARM and not is_infra(r)
    ]
    known = [
        bool(r["followed_change"]) for r in fin if r.get("followed_change") is not None
    ]
    final = {
        "n_scored": len(fin),
        "n_matched": len(known),
        "n_followed": sum(known),
        "rate": round(sum(known) / len(known), 4) if known else None,
        "null_reason": None,
    }
    # an accepted change whose spec matched no run of its A/B either and no H-PD run here:
    # the 0 says the spec missed the agent's idiom, not that the change was ignored
    acc = [x for x in abs_ if x.get("accept")]
    if (
        known
        and not any(known)
        and acc
        and all(x.get("null_reason") == SPEC_MATCHED_NOTHING for x in acc)
    ):
        final.update(rate=None, null_reason=SPEC_MATCHED_NOTHING)
    return {"ab": abs_, "final_hpd": final}


def _frac(x) -> str:
    return f"{x:.2f}" if isinstance(x, (int, float)) else "n/a"


_UNRELIABLE = {
    NO_SPEC: f"{NO_SPEC}: the fixer gave no expected_behaviour spec, nothing was measured",
    NO_MATCHABLE_RUNS: (
        f"{NO_MATCHABLE_RUNS}: no scored B or control transcript could be read, nothing "
        "was measured"
    ),
    SPEC_BASELINE_UNCHECKED: (
        f"{SPEC_BASELINE_UNCHECKED}: 0 in both arms and the pre-A/B check of the spec was "
        "unavailable, so a spec that misses the agent's idiom is not ruled out"
    ),
}


def followed_md(fc: dict | None) -> list[str]:
    """results.md lines of the followed-change measure."""
    if not fc or not (fc.get("ab") or (fc.get("final_hpd") or {}).get("n_matched")):
        return []
    out = [
        "",
        "Followed change (secondary): the share of B runs whose transcript shows the "
        "behaviour the change asks for (its expected_behaviour spec), beside the share that "
        "had the change in context and the share of A runs that show the same behaviour "
        "without it (control).",
    ]
    for x in fc.get("ab") or []:
        out.append(
            f"- {x.get('ab_stage')} {x.get('candidate')} ({x.get('behaviour')}): followed "
            f"{x.get('n_followed')}/{x.get('n_matched')} ({_frac(x.get('rate'))}); in "
            f"context {_frac(x.get('in_context_rate'))}; control "
            f"{_frac(x.get('control_rate'))}; "
            + ("accepted" if x.get("accept") else "not accepted")
            + (
                f"; UNRELIABLE ({x['null_reason']}: the spec matched no run of either "
                "arm nor of the round's incumbent runs, so the rates are null and no "
                "'not acted on' note was sent)"
                if x.get("null_reason") == SPEC_MATCHED_NOTHING
                else f"; UNRELIABLE ({_UNRELIABLE.get(r, r)})"
                if (r := x.get("unreliable_reason") or x.get("null_reason"))
                else ""
            )
            + (
                f"; warning before the A/B: {x['spec_validation']} (the spec matched none "
                "of the round's incumbent runs)"
                if x.get("spec_validation") == SPEC_UNVALIDATED
                else ""
            )
            + (
                f"; note to the next fixer: {x['fixer_note_next_round']}"
                if x.get("fixer_note_next_round")
                else ""
            )
        )
    f = fc.get("final_hpd") or {}
    if f.get("n_matched"):
        out.append(
            f"- final H-PD: followed {f['n_followed']}/{f['n_matched']} ({_frac(f['rate'])})"
            + (f"; UNRELIABLE ({f['null_reason']})" if f.get("null_reason") else "")
        )
    return out


#: Groups of a full-benchmark final breakdown, in report order.
BREAKDOWN_GROUPS = (
    ("headroom", "headroom tasks (>= 1 prior H0 failure; searched and checked)"),
    ("always_pass", "always-pass tasks (every prior H0 run passed)"),
    ("no_prior", "tasks without a prior H0 record (final only)"),
)
#: Split mode held_out: the test split by prior group (none of it searched or checked).
HELD_OUT_GROUPS = (
    ("headroom", "held-out headroom tasks (>= 1 prior H0 failure; never searched or checked)"),
    ("always_pass", "held-out always-pass tasks (every prior H0 run passed)"),
)


def full_benchmark_breakdown(
    pairs: dict, groups: dict, cfg: dict, names=BREAKDOWN_GROUPS
) -> dict:
    """The full-benchmark final split by the registered task groups: the same paired
    statistic (paired_final) on each group's tasks. Descriptive: the headline is over all
    tasks."""
    out = {}
    for g, what in names:
        ts = [t for t in groups.get(g) or [] if t in pairs]
        if not groups.get(g):
            continue
        st = (
            paired_final(
                {t: pairs[t] for t in ts},
                n_boot=cfg["n_boot"],
                seed=cfg["seed"],
                level=cfg.get("ci_level", 0.95),
            )
            if ts
            else {}
        )
        out[g] = {"what": what, "tasks": ts, "n_tasks": len(ts), "final": st}
    return out


def breakdown_md(bd: dict | None) -> list[str]:
    if not bd:
        return []
    rows = [
        "",
        "Breakdown of the same final by registered task group (descriptive; the headline "
        "above is over all tasks):",
        "",
        "| group | tasks | H0 pass rate | H-PD pass rate | delta (pp) | 95% CI (pp) | reading |",
        "|---|---|---|---|---|---|---|",
    ]
    for g, v in bd.items():
        f = v.get("final") or {}
        rows.append(
            f"| {v['what']} | {v['n_tasks']} | {_pct((f.get('h0') or {}).get('pass_rate'))} "
            f"| {_pct((f.get('hpd') or {}).get('pass_rate'))} | {f.get('delta_pp', 'n/a')} | "
            f"{f.get('delta_ci_pp', 'n/a')} | {f.get('reading', 'n/a')} |"
        )
    return rows


def run_results(
    run_dir: Path,
    *,
    cfg: dict,
    state: dict,
    dataset: str,
    spent_usd: float,
    fake: bool,
) -> dict:
    """The per-run results block from the run dir's own files (runs.jsonl, ab_report.json)."""
    run_dir = Path(run_dir)
    raw = read_jsonl(run_dir / "runs.jsonl")
    runs = load_runs(run_dir)
    pairs, excluded = final_pairs_ex(runs)
    stats = paired_final(
        pairs, n_boot=cfg["n_boot"], seed=cfg["seed"], level=cfg.get("ci_level", 0.95)
    )
    fin = [r for r in effective(runs) if r.get("stage") == "final"]
    errs = [
        r.get("run_id")
        for r in fin
        if (r.get("error") or r.get("grade_error")) and not is_infra(r)
    ]
    ab = (
        json.loads((run_dir / "ab_report.json").read_text())
        if (run_dir / "ab_report.json").is_file()
        else {}
    )
    dec = ab.get("decision") or {}
    accepted = [
        {k: a.get(k) for k in ("name", "sha", "lower_bound", "round", "cand")}
        for a in state.get("accepted_changes") or []
    ]
    if state.get("accepted") and not accepted:  # runs from before accepted_changes
        accepted.append(
            {
                "name": (ab.get("candidate") or {}).get("name"),
                "sha": (ab.get("candidate") or {}).get("sha"),
                "lower_bound": (dec.get("bootstrap") or {}).get("lower_bound"),
            }
        )
    out = {
        "rule": stats.get("rule"),
        "generated_utc": now(),
        "dataset": dataset,
        "model": cfg.get("model"),
        "effort": cfg.get("effort"),
        "fake_model": fake,
        "smoke": is_smoke(cfg, stats.get("n_tasks", 0)),
        "label": None,
        "n_test_tasks": stats.get("n_tasks", 0),
        "k": stats.get("k_per_arm"),
        "arms": {
            "H0": "start harness H0",
            "H-PD": "last accepted harness (= H0 when none accepted)",
            "H-PD_is_H0": not state.get("accepted"),
        },
        "final": stats,
        "final_run_errors": errs,
        "n_excluded_infra": len(excluded),
        "excluded_infra": excluded,
        "duplicate_run_ids": duplicate_run_ids(raw),
        "cost_by_arm": {
            "H0": _arm_totals([r for r in fin if r["arm"] == H0_ARM]),
            "H-PD": _arm_totals([r for r in fin if r["arm"] == HPD_ARM]),
        },
        "cost_usd_run_total": round(float(spent_usd), 6),
        "accepted_changes": accepted,
        "n_accepted": len(accepted),
        "ab": {
            "decision": dec.get("accept"),
            "reason": dec.get("reason"),
            "infra": bool(dec.get("infra")),
            "candidate_not_in_context": bool(ab.get("candidate_not_in_context")),
            "candidate_context": {
                k: (ab.get("candidate_context") or {}).get(k)
                for k in ("applies", "n_runs", "n_scored", "n_in_context")
            },
            "lower_bound": (dec.get("bootstrap") or {}).get("lower_bound"),
            "permutation_p_gain": (dec.get("permutation") or {}).get("p_gain"),
            "protected": ab.get("protected"),
            "protected_source": ab.get("protected_source"),
            "protected_deltas": ab.get("protected_deltas")
            or dec.get("protected_deltas"),
            "non_inferiority_margin": ab.get("non_inferiority_margin")
            or (ab.get("criteria") or {}).get("tolerance"),
            "k_ab": ab.get("k_ab"),
            "val_tasks": ab.get("val_tasks"),
            "n_excluded_infra": ab.get("n_excluded_infra", 0),
            "excluded_infra": ab.get("excluded_infra") or [],
            "skipped": ab.get("skipped"),
        },
    }
    out["followed_change"] = followed_report(run_dir, runs)
    if state.get("search_stop"):
        out["search_stop"] = state["search_stop"]
    if state.get("rounds_log") is not None:
        out["rounds"] = [
            {
                "round": r.get("round"),
                "agreed": r.get("agreed"),
                "note": r.get("note"),
                "candidates": [
                    {k: x.get(k) for k in ("name", "category", "accept", "reason")}
                    for x in r.get("cands") or []
                ],
                "incumbent_after": r.get("incumbent_after"),
            }
            for r in state["rounds_log"]
        ]
    if state.get("budget_stop"):
        out["budget_stop"] = state["budget_stop"]
    if cfg.get("split_mode") == "full_benchmark":
        out["in_sample"] = True
        out["label"] = FULL_BENCHMARK_LABEL
        out["breakdown"] = full_benchmark_breakdown(
            pairs, state.get("split_groups") or {}, cfg
        )
    elif cfg.get("split_mode") == "held_out":
        out["in_sample"] = False
        out["breakdown"] = full_benchmark_breakdown(
            pairs, state.get("split_groups") or {}, cfg, names=HELD_OUT_GROUPS
        )
    if out["smoke"]:
        out["label"] = SMOKE_OVERLAP_LABEL if cfg.get("smoke") else SMOKE_LABEL
        out["smoke_overlap"] = bool(cfg.get("smoke"))
    return out


def _p(x) -> str:
    return f"{x:.4f}" if isinstance(x, (int, float)) else "n/a"


def _pct(x) -> str:
    return "n/a" if x is None else f"{100 * x:.1f}"


def _ci(ci) -> str:
    return "[n/a]" if not ci else f"[{100 * ci[0]:.1f}, {100 * ci[1]:.1f}]"


def dataset_label(dataset: str | None) -> tuple[str, str | None]:
    """(short table name, full pinned ref or None). A pinned ref such as
    ``tb:terminal-bench/terminal-bench-2-1@sha256:<digest>`` shows as ``tb:terminal-bench-2-1``
    in tables; the full ref goes to a footnote and the JSON ``dataset_pin`` field."""
    ds = dataset or "?"
    if "@" not in ds:
        return ds, None
    base = ds.split("@", 1)[0]
    kind, sep, path = base.partition(":")
    short = path.rstrip("/").rsplit("/", 1)[-1] if sep else base.rsplit("/", 1)[-1]
    return (f"{kind}:{short}" if sep else short), ds


def table_row(
    res: dict, *, cost: float | None = None, note_ref: str | None = None
) -> list[str]:
    f = res.get("final") or {}
    h0, hp = f.get("h0") or {}, f.get("hpd") or {}
    acc = res.get("accepted_changes") or []
    acc_s = (
        "0 (H-PD = H0)"
        if not acc
        else f"{len(acc)} ({', '.join(str(a.get('name')) for a in acc)})"
    )
    k = res.get("k")
    ds = dataset_label(res.get("dataset"))[0]
    if note_ref:
        ds += f" [^{note_ref}]"
    if res.get("fake_model"):
        ds += " (FAKE model)"
    return [
        ds,
        str(res.get("model")),
        str(res.get("effort")),
        f"{res.get('n_test_tasks', 0)} x {k}",
        f"{_pct(h0.get('pass_rate'))} {_ci(h0.get('ci'))}",
        f"{_pct(hp.get('pass_rate'))} {_ci(hp.get('ci'))}",
        ("n/a" if f.get("delta") is None else f"{100 * f['delta']:+.1f}")
        + f" {_ci(f.get('delta_ci'))}",
        str(f.get("reading")),
        acc_s,
        f"${(res.get('cost_usd_run_total') if cost is None else cost):.2f}",
    ]


def md_table(rows: list[list[str]], cols=COLUMNS) -> str:
    esc = [[c.replace("|", "\\|") for c in r] for r in rows]
    lines = ["| " + " | ".join(cols) + " |", "|" + "|".join("---" for _ in cols) + "|"]
    lines += ["| " + " | ".join(r) + " |" for r in esc]
    return "\n".join(lines)


def run_md(res: dict, run_id: str | None) -> str:
    f = res.get("final") or {}
    head = f"# PD-RL results: {dataset_label(res.get('dataset'))[0]} ({run_id})\n"
    if res.get("label"):
        head += f"\n**{res['label']}**\n"
    pin = dataset_label(res.get("dataset"))[1]
    body = [
        head,
        md_table([table_row(res, note_ref="pin" if pin else None)]),
        "",
    ]
    if pin:
        body += [f"[^pin]: dataset pin `{pin}`", ""]
    body += [
        f"Paired final on the test split: H0 vs H-PD, {res.get('n_test_tasks')} task(s) x k={res.get('k')} per arm. "
        f"Pass rates and the delta are means over tasks; 95% CIs from a hierarchical bootstrap (tasks, then runs; "
        f"seed {f.get('seed')}, {f.get('n_boot')} resamples), cross-checked by a paired sign-flip permutation test "
        f"(p_gain {_p((f.get('permutation') or {}).get('p_gain'))}, p_loss "
        f"{_p((f.get('permutation') or {}).get('p_loss'))}, {(f.get('permutation') or {}).get('method')}). "
        "Reading: 'proven gain' only when the whole delta CI is above 0 AND the permutation p_gain is below "
        "0.025; 'proven loss' likewise below 0; otherwise 'not proven' (both tests must agree).",
        "",
        "| arm | runs | cost | cost per run | input | cache read | cache write | output | thinking (part of output) |",
        "|---|---|---|---|---|---|---|---|---|",
    ]
    for arm, c in (res.get("cost_by_arm") or {}).items():
        t = c.get("tokens") or {}
        body.append(
            f"| {arm} | {c.get('n_runs')} | ${c.get('cost_usd', 0):.4f} | "
            + (
                f"${c['cost_usd_per_run']:.4f}"
                if c.get("cost_usd_per_run") is not None
                else "n/a"
            )
            + " | "
            + " | ".join(str(t.get(k, 0)) for k in TOKEN_CLASSES)
            + " |"
        )
    ab = res.get("ab") or {}
    if res.get("in_sample"):
        body += [
            "",
            f"**{FULL_BENCHMARK_LABEL}.** Every oracle-valid task is scored in the final, the "
            "tasks the search used and the check split included, so this is not a held-out "
            "estimate.",
        ]
        body += breakdown_md(res.get("breakdown"))
    if (res.get("arms") or {}).get("H-PD_is_H0"):
        body += [
            "",
            "No change was accepted, so H-PD is the same harness as H0: any delta here is "
            "run-to-run noise, not an effect.",
        ]
    if res.get("duplicate_run_ids"):
        body.append(
            f"runs.jsonl repeats {len(res['duplicate_run_ids'])} run id(s) (a resume before "
            "finished runs were reused); the first record of each counts."
        )
    body += [
        "",
        f"A/B on val: accepted={ab.get('decision')} lower bound={ab.get('lower_bound')} "
        f"permutation p_gain={_p(ab.get('permutation_p_gain'))} "
        f"k_ab={ab.get('k_ab')} protected={ab.get('protected')}"
        + (f" ({ab['reason']})" if ab.get("reason") else ""),
    ]
    if ab.get("candidate_not_in_context"):
        body.append(
            "**candidate_not_in_context**: the change never reached the agent (not in its "
            "system prompt, no edited file opened), so this A/B compared two identical "
            "setups. Counted as an infra failure of the loop, not as a rejected change."
        )
    if ab.get("protected_deltas"):
        body.append(
            f"Protected tasks ({ab.get('protected_source') or 'protected set'}), candidate minus "
            f"incumbent pass rate; each holds when >= -{ab.get('non_inferiority_margin')} "
            "(the non-inferiority margin: at k=5 a margin of 0.2 lets one run in five regress): "
            + ", ".join(
                f"{t} {d:+.2f}" if isinstance(d, (int, float)) else f"{t} not run"
                for t, d in ab["protected_deltas"].items()
            )
            + "."
        )
    body += followed_md(res.get("followed_change"))
    for where, n, lst in (
        ("A/B", ab.get("n_excluded_infra"), ab.get("excluded_infra")),
        ("final", res.get("n_excluded_infra"), res.get("excluded_infra")),
    ):
        if n:
            body.append(
                f"Excluded from the {where} as infra errors after retries (the whole "
                f"(task, rep) pair, both arms): {n}: "
                + ", ".join(f"{x['task']} r{x['rep']}" for x in lst or [])
                + "."
            )
    if res.get("search_stop"):
        body.append(
            f"Search stopped in round {res['search_stop'].get('round')}: "
            f"{res['search_stop'].get('note')}."
        )
    body += [
        f"Run total cost (cost guard): ${res.get('cost_usd_run_total', 0):.4f}.",
    ]
    for r in res.get("rounds") or []:
        cands = ", ".join(
            f"{x.get('name')} ({x.get('category')}): "
            + ("accepted" if x.get("accept") else x.get("reason") or "rejected")
            for x in r.get("candidates") or []
        )
        body.append(
            f"Round {r.get('round')}: agreed classes {r.get('agreed') or 'none'}; "
            f"candidates: {cands or 'none'}"
            + (f"; then: {r['note']}" if r.get("note") and cands else "")
            + (f" ({r['note']})" if r.get("note") and not cands else "")
            + f"; incumbent after: {r.get('incumbent_after')}."
        )
    if res.get("budget_stop"):
        bs = res["budget_stop"]
        body.append(
            f"Search stopped on budget in stage {bs.get('stage')} at ${bs.get('spent_usd', 0):.2f} "
            f"spent (final-stage reserve ${bs.get('floor_usd', 0):.2f}): {bs.get('reason')}. "
            "The final and results ran with the changes accepted before the stop."
        )
    if res.get("final_run_errors"):
        body.append(
            f"Final runs with a runner or grader error: {res['final_run_errors']}."
        )
    return "\n".join(body) + "\n"


def smoke_stop_md(res: dict, stop: dict) -> str:
    """results.md of a --smoke that stopped before the final (no_h0_failure, budget_stop):
    the status, the reason and every screened task, so the run dir is readable without
    results.json. No final, no claim."""
    name = dataset_label(res.get("dataset"))[0]
    body = [
        f"# PD-RL results: {name} ({res.get('run_id')})",
        "",
        "**smoke: pipeline check, no claim**",
        "",
        f"Status: **{res.get('status')}** ({stop.get('reason')}). No final ran.",
        "",
        str(stop.get("detail") or ""),
        "",
        "| screened task | H0 | run |",
        "|---|---|---|",
    ]
    for s in stop.get("screened") or []:
        h0 = (
            "infra error"
            if s.get("infra")
            else "pass"
            if s.get("passed")
            else "fail"
            if s.get("passed") is not None
            else "-"
        )
        body.append(f"| {s.get('task')} | {h0} | {s.get('run_id') or '-'} |")
    if not stop.get("screened"):
        body.append("| (none screened) | - | - |")
    spent = (res.get("guard") or {}).get("spent_usd")
    if spent is not None:
        body += ["", f"Spent: ${float(spent):.4f}."]
    return "\n".join(body) + "\n"


# ---- $0 rebuild of a finished run's results files ----------------------------------------------
_SUMMARY_DROP = ("grade_detail", "isolation_record", "driver_config")


def ledger_spent(path: Path) -> float | None:
    """Spend the cost guard would replay from ledger.jsonl (sum of settles)."""
    if not Path(path).is_file():
        return None
    return round(
        sum(
            float(e.get("actual_usd") or 0)
            for e in read_jsonl(Path(path))
            if e.get("event") == "settle"
        ),
        6,
    )


def rebuild_results(run_dir: Path, *, code_hash: str | None = None) -> dict:
    """Regenerate results.json, final_results.json and results.md of a run dir from its own
    runs.jsonl, calls.jsonl, ledger.jsonl and ab_report.json. No model call, no grader re-run,
    and runs.jsonl / calls.jsonl / ledger.jsonl are not changed. The rebuild is recorded in
    results.json and the manifest (``rebuilds``) and as a ``rebuild_results`` event."""
    from pdrl_loop.tracking import sum_calls

    run_dir = Path(run_dir)
    old = json.loads((run_dir / "results.json").read_text())
    mp = run_dir / "manifest.json"
    man = json.loads(mp.read_text()) if mp.is_file() else {}
    sp = run_dir / "state.json"
    state = (
        json.loads(sp.read_text())
        if sp.is_file()
        else {"done": list(old.get("stages_done") or [])}
    )
    cfg = old.get("config") or {}
    run_id = man.get("run_id") or old.get("run_id") or run_dir.name
    raw = read_jsonl(run_dir / "runs.jsonl")
    runs = [
        {k: v for k, v in r.items() if k not in _SUMMARY_DROP}
        for r in load_runs(run_dir)
    ]
    spent = ledger_spent(run_dir / "ledger.jsonl")
    if spent is None:
        spent = float((old.get("guard") or {}).get("spent_usd") or 0)
    rec = {
        "utc": now(),
        "by": "pdrl_loop rebuild-results",
        "code_hash": code_hash,
        "n_runs_jsonl": len(raw),
        "n_runs_used": len(runs),
        "duplicate_run_ids": duplicate_run_ids(raw),
        "thinking_backfilled": sum(1 for r in runs if r.get("thinking_source")),
        "spent_usd": spent,
        "model_calls": 0,
    }
    new = dict(old)
    new["runs"] = runs
    new["by_stage_arm"] = stage_arm_groups(runs)
    written = [str(run_dir / "results.json")]
    if "results" in (state.get("done") or []):
        dataset = old.get("dataset") or man.get("dataset")
        res = run_results(
            run_dir,
            cfg=cfg,
            state=state,
            dataset=dataset,
            spent_usd=spent,
            fake=bool(old.get("fake_model")),
        )
        res["calls_sum"] = sum_calls(run_dir / "calls.jsonl")
        res["rebuilt"] = rec
        write_json(run_dir / "final_results.json", res)
        (run_dir / "results.md").write_text(run_md(res, run_id))
        new["results"] = res
        written += [str(run_dir / "final_results.json"), str(run_dir / "results.md")]
    rec["written"] = written
    new["rebuilds"] = list(old.get("rebuilds") or []) + [rec]
    write_json(run_dir / "results.json", new)
    if man:
        man["rebuilds"] = list(man.get("rebuilds") or []) + [rec]
        if new.get("results"):
            f = new["results"]["final"]
            man["results"] = {
                **(man.get("results") or {}),
                "reading": f.get("reading"),
                "delta_pp": f.get("delta_pp"),
                "delta_ci_pp": f.get("delta_ci_pp"),
                "label": new["results"].get("label"),
            }
        write_json(mp, man)
    append_jsonl(
        run_dir / "events.jsonl",
        {
            "t": now(),
            "run_id": run_id,
            "stage": "rebuild_results",
            "phase": "end",
            "status": "ok",
            **{k: v for k, v in rec.items() if k != "utc"},
        },
    )
    return rec


# ---- cross-run summary ------------------------------------------------------------------------
def verify_run(run_dir: Path) -> tuple[bool, list[str], dict | None]:
    """Verified complete = manifest + results.json status complete, results stage done, the
    final numbers re-derived from runs.jsonl equal the stored ones, every pair has k runs."""
    run_dir = Path(run_dir)
    why = []
    try:
        res = json.loads((run_dir / "results.json").read_text())
        man = json.loads((run_dir / "manifest.json").read_text())
    except (OSError, ValueError) as exc:
        return False, [f"unreadable: {exc}"], None
    block = res.get("results")
    if res.get("status") != "complete":
        why.append(f"results status {res.get('status')}")
    if man.get("status") != "complete":
        why.append(f"manifest status {man.get('status')}")
    if "results" not in (res.get("stages_done") or []) or not block:
        why.append("results stage not done")
        return False, why, res
    cfg = res.get("config") or {}
    raw = read_jsonl(run_dir / "runs.jsonl")
    dup = duplicate_run_ids([r for r in raw if r.get("stage") == "final"])
    if dup:
        why.append(
            f"final run ids repeated in runs.jsonl ({len(dup)}): a resume re-ran finished runs "
            "and overwrote their transcript and grader files"
        )
    pairs, excluded = final_pairs_ex(unique_runs(raw))
    again = paired_final(
        pairs,
        n_boot=cfg.get("n_boot", 2000),
        seed=cfg.get("seed", 7),
        level=cfg.get("ci_level", 0.95),
    )
    st = block.get("final") or {}
    for k in ("delta", "delta_ci", "reading", "n_tasks"):
        if again.get(k) != st.get(k):
            why.append(f"{k} differs on re-derivation ({st.get(k)} vs {again.get(k)})")
    k = cfg.get("k_final")
    n_ex: dict[str, int] = {}
    for x in excluded:  # an infra-excluded pair is accounted for, not missing
        n_ex[x["task"]] = n_ex.get(x["task"], 0) + 1
    if not pairs or any(
        len(a) + n_ex.get(t, 0) != k or len(b) + n_ex.get(t, 0) != k
        for t, (a, b) in pairs.items()
    ):
        why.append(f"final pairs incomplete (k_final={k})")
    if block.get("final_run_errors"):
        why.append(f"final run errors {block['final_run_errors']}")
    return not why, why, res


HEADROOM_INTRO = (
    "Recomputed from each run's runs.jsonl. Search = the H0 screening runs on the search "
    "tasks; test = the final H0 / H-PD runs. When H0 already passes every test run, H-PD "
    "cannot score higher, so a 'not proven' there says nothing about whether PD-RL helps."
)


def _split_ids(run_dir: Path) -> dict:
    """The registered split (manifest ``split.ids``, else state.json ``split``)."""
    for path, key in ((run_dir / "manifest.json", "m"), (run_dir / "state.json", "s")):
        try:
            d = json.loads(path.read_text())
        except (OSError, ValueError):
            continue
        ids = (d.get("split") or {}).get("ids") if key == "m" else d.get("split")
        if ids:
            return ids
    return {}


def _rate(passed: int, n: int) -> float | None:
    return round(100.0 * passed / n, 1) if n else None


def headroom_row(run_dir: Path, results: dict, *, dataset: str, run_id: str) -> dict:
    """Can this run show a gain at all? H0 pass on the search tasks (screening runs), H0 and
    H-PD on test (final runs), recomputed from runs.jsonl, plus a plain note."""
    run_dir = Path(run_dir)
    runs = unique_runs(read_jsonl(run_dir / "runs.jsonl"))
    search = set(_split_ids(run_dir).get("search") or [])
    h0 = [r for r in runs if r.get("stage") == "h0" and r.get("arm") == H0_ARM]
    srch = [r for r in h0 if r.get("task") in search]
    s_pass = sum(int(bool(r["passed"])) for r in srch)
    sc_pass = sum(int(bool(r["passed"])) for r in h0)
    pairs = final_pairs(runs)
    t_a = [x for a, _ in pairs.values() for x in a]
    t_b = [x for _, b in pairs.values() for x in b]
    fin = results.get("final") or {}
    h0_test = (fin.get("h0") or {}).get("pass_rate")
    hpd_test = (fin.get("hpd") or {}).get("pass_rate")
    same = bool((results.get("arms") or {}).get("H-PD_is_H0"))
    if not t_a:
        status, note = "unknown", "No final H0 runs recorded."
    elif sum(t_a) < len(t_a):
        status = "test"
        note = (
            f"Headroom on test: H0 failed {len(t_a) - sum(t_a)} of {len(t_a)} test runs, "
            "so a gain can show."
        )
    elif srch and s_pass < len(srch):
        status = "search_only"
        note = (
            f"Headroom on search only: H0 failed {len(srch) - s_pass} of {len(srch)} search "
            f"run(s), but passed every test run ({len(t_a)}), so even a real gain could not "
            "show on test."
        )
    else:
        status = "none"
        note = (
            f"No headroom: H0 passed every search run ({s_pass}/{len(srch)}; "
            f"{sc_pass}/{len(h0)} screened) and every test run ({len(t_a)})."
        )
    if same and t_b and sum(t_b) < sum(t_a):
        note += (
            " H-PD is the same harness as H0, so its lower rate is run-to-run noise, "
            "not a loss."
        )
    label, pin = dataset_label(dataset)
    return {
        "dataset": dataset,
        "dataset_label": label,
        "dataset_pin": pin,
        "run_id": run_id,
        "h0_search_passed": s_pass,
        "h0_search_n": len(srch),
        "h0_search_pct": _rate(s_pass, len(srch)),
        "h0_screened_passed": sc_pass,
        "h0_screened_n": len(h0),
        "h0_test_passed_runs": sum(t_a),
        "h0_test_n_runs": len(t_a),
        "h0_test_pct": None if h0_test is None else round(100.0 * h0_test, 1),
        "hpd_test_passed_runs": sum(t_b),
        "hpd_test_n_runs": len(t_b),
        "hpd_test_pct": None if hpd_test is None else round(100.0 * hpd_test, 1),
        "n_test_tasks": results.get("n_test_tasks"),
        "k": results.get("k"),
        "hpd_is_h0": same,
        "headroom": status,
        "note": note,
    }


def headroom_md(h: dict) -> list[str]:
    def pct(v):
        return "n/a" if v is None else f"{v:.1f}%"

    rows = h.get("rows") or []
    out = [
        "## Headroom (can this smoke show a gain at all?)",
        "",
        h.get("intro") or HEADROOM_INTRO,
        "",
    ]
    out.append(
        md_table(
            [
                [
                    r["dataset_label"],
                    r["run_id"],
                    f"{pct(r['h0_search_pct'])} ({r['h0_search_passed']}/{r['h0_search_n']})",
                    f"{pct(r['h0_test_pct'])} ({r['n_test_tasks']} x {r['k']})",
                    pct(r["hpd_test_pct"]),
                    r["note"],
                ]
                for r in rows
            ],
            cols=(
                "dataset",
                "run",
                "H0 on search",
                "H0 on test",
                "H-PD on test",
                "note",
            ),
        )
    )
    full = [r for r in rows if r["headroom"] in ("none", "search_only")]
    if rows:
        out += [
            "",
            f"Plainly: in {len(full)} of {len(rows)} dataset(s) H0 already passed every test "
            "run, so those rows cannot show a PD-RL gain; they show the loop runs end to end, "
            "not whether it helps. A real measurement needs test tasks H0 fails at a useful rate.",
        ]
    out.append("")
    return out


def summarize(
    runs_dir: Path, *, include_fake: bool = False, citations: Path | None = None
) -> dict:
    """Latest verified-complete run per dataset (by end time, then attempt)."""
    runs_dir = Path(runs_dir)
    cands: dict[str, list[tuple]] = {}
    skipped = []
    for d in sorted(
        p for p in runs_dir.iterdir() if p.is_dir() and (p / "results.json").is_file()
    ):
        ok, why, res = verify_run(d)
        if res is None:
            skipped.append({"run": d.name, "why": why})
            continue
        if res.get("fake_model") and not include_fake:
            skipped.append({"run": d.name, "why": ["fake model"]})
            continue
        if not ok:
            skipped.append({"run": d.name, "why": why})
            continue
        man = json.loads((d / "manifest.json").read_text())
        m = re.fullmatch(r".+-(\d+)-[0-9a-f]{7}", d.name)
        key = (man.get("end_utc") or "", int(m.group(1)) if m else 0)
        cands.setdefault(res["dataset"], []).append((key, d.name, res))
    chosen, headroom = [], []
    for ds, xs in sorted(cands.items()):
        xs.sort(key=lambda x: x[0])
        _, name, res = xs[-1]
        label, pin = dataset_label(ds)
        chosen.append(
            {
                "dataset": ds,
                "dataset_label": label,
                "dataset_pin": pin,
                "run_id": name,
                "results": res["results"],
                "older_verified": [x[1] for x in xs[:-1]],
            }
        )
        headroom.append(
            headroom_row(runs_dir / name, res["results"], dataset=ds, run_id=name)
        )
    cites = load_citations(citations)
    smoke = any(c["results"].get("smoke") for c in chosen)
    return {
        "generated_utc": now(),
        "runs_dir": str(runs_dir),
        "label": SMOKE_LABEL if smoke else None,
        "in_sample_runs": [
            c["run_id"] for c in chosen if c["results"].get("in_sample")
        ],
        "include_fake": include_fake,
        "rows": chosen,
        "skipped": skipped,
        "citations": cites,
        "headroom": {
            "source": "recomputed from each run's runs.jsonl (summarize)",
            "intro": HEADROOM_INTRO,
            "rows": headroom,
        },
    }


def summary_md(s: dict) -> str:
    title = "# PD-RL cross-dataset comparison"
    if s.get("label"):
        title += f": {s['label']}"
    pins: list[str] = []
    rows = []
    for c in s["rows"]:
        pin = dataset_label(c["dataset"])[1]
        if pin:
            pins.append(pin)
        rows.append(table_row(c["results"], note_ref=str(len(pins)) if pin else None))
    out = [
        title,
        "",
        f"Latest verified-complete run per dataset (generated {s['generated_utc']}).",
        "",
        md_table(rows) if rows else "_No verified-complete run found._",
        "",
    ]
    ins = [c for c in s["rows"] if c["results"].get("in_sample")]
    if ins:  # never let a full-benchmark row read as a held-out result
        out += [
            f"**{FULL_BENCHMARK_LABEL}**: "
            + ", ".join(
                f"{dataset_label(c['dataset'])[0]} ({c['run_id']})" for c in ins
            )
            + ". Their search and check tasks are scored in the final too.",
            "",
        ]
    out += [f"[^{i}]: dataset pin `{p}`" for i, p in enumerate(pins, 1)]
    if pins:
        out.append("")
    out += [
        "Run ids: "
        + ", ".join(
            f"{dataset_label(c['dataset'])[0]} = {c['run_id']}" for c in s["rows"]
        ),
        "",
    ]
    if s.get("citations"):
        out += [
            "## Context rows (cited, not run by us)",
            "",
            "| benchmark | model | metric | method | value % | source | note |",
            "|---|---|---|---|---|---|---|",
        ]
        for c in s["citations"]:
            v = f"{c['value_pct']}" + (f" {c['spread']}" if c.get("spread") else "")
            out.append(
                f"| {c['benchmark']} | {c['model']} | {c['metric']} | {c['method']} | {v} | {c['source']} | "
                f"{c['label']} |"
            )
        out.append("")
    if s.get("skipped"):
        out += (
            ["## Not included", ""]
            + [f"- {x['run']}: {'; '.join(x['why'])}" for x in s["skipped"]]
            + [""]
        )
    if s.get("headroom"):
        out += headroom_md(s["headroom"])
    return "\n".join(out)


def write_summary(s: dict, out: Path) -> list[str]:
    """``out`` ending in .json writes JSON only; otherwise Markdown plus a .json sibling."""
    out = Path(out)
    out.parent.mkdir(parents=True, exist_ok=True)
    if out.suffix == ".json":
        write_json(out, s)
        return [str(out)]
    out.write_text(summary_md(s))
    js = out.with_suffix(".json")
    write_json(js, s)
    return [str(out), str(js)]
