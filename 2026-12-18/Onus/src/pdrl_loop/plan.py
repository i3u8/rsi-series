"""``run --dry-run``: the $0 plan of a run -- tasks, agent, model + effort, runs per stage, the
per-turn and total cost estimate against the cap. No agent run, no model call, no run dir.

The oracle pool is the dataset's real $0 oracle (``--oracle-run`` file, or the reference
solutions graded now). The model of a product agent is resolved by the product child's
``model`` mode ($0: reads the product's model registry, no API call).

Arithmetic (split mode screen; R rounds, C candidates per round, k values from the config):
  screen = n_screen x screen_k                                  (H0, stage h0)
  search = (R - 1) x n_search x k_search                        (incumbent, rounds 2..R)
  A/B    = candidates x 2 arms x (n_val + n_protected) x k_ab   (dispose)
  final  = 2 arms x n_test x k_final
  LLM    = R x 3 judges + candidates x fixer attempts           (x est_llm_usd)
"expected" counts one candidate per round, "worst" C per round.
Parallel tries (``parallel`` P, default 1): up to P runs of a stage are in flight at once and
each holds its own reservation (its ceiling + one call bound), so the final reserve holds one
call bound per final run in flight (min(P, final runs)) and the cap a row needs holds the last
min(P, search runs) search runs' full reservations. P = 1 gives the serial numbers exactly.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

from pdrl_loop.results import FULL_BENCHMARK_LABEL


def screen_k_used(cfg: dict) -> int | None:
    """The H0 screening k the run actually uses: 1 for a smoke (each candidate once, until
    the first H0 failure), screen_k (default 2) in split mode screen, None otherwise (no
    screen: H0 runs the search split at k_search)."""
    if cfg.get("split_mode") == "smoke":
        return 1
    if cfg.get("split_mode") == "screen":
        return int(cfg.get("screen_k") or 2)
    return None


def counts(cfg: dict, n_screen: int, *, candidates: int) -> dict:
    rounds = int(cfg.get("rounds") or 1)
    n_s, n_v, n_t = int(cfg["n_search"]), int(cfg["n_val"]), int(cfg["n_test"])
    # protected tasks run beside val in every A/B (screen: the protected split; prior: the
    # always_pass SEARCH tasks, the dry run passes their count as n_protected)
    n_p = (
        int(cfg.get("n_protected") or 0)
        if cfg.get("protected_mode") in ("screen", "prior", "full_benchmark", "held_out")
        else 0
    )
    if cfg.get("split_mode") == "screen":
        screen = n_screen * int(screen_k_used(cfg) or 2)
    elif cfg.get("split_mode") == "smoke":
        # the smoke screen: up to smoke_screen_max candidates at k=1 (worst case: the last one
        # is the first H0 failure), then the chosen task's other k_search - 1 search runs
        # (the loop screens only the candidates it has: min(smoke_screen_max, pool), which
        # the dry run passes as n_screen)
        n_cand = max(1, int(cfg.get("smoke_screen_max") or 3))
        if n_screen > 0:
            n_cand = min(n_cand, int(n_screen))
        screen = n_cand + int(cfg["k_search"]) - 1
    else:
        screen = n_s * int(cfg["k_search"])
    search = (rounds - 1) * n_s * int(cfg["k_search"])
    ab = candidates * 2 * (n_v + n_p) * int(cfg["k_ab"])
    final = 2 * n_t * int(cfg["k_final"])
    llm = rounds * 3 + candidates * int(cfg.get("fixer_attempts") or 1)
    return {
        "screen_or_h0": screen,
        "search_rounds_2plus": search,
        "ab": ab,
        "final": final,
        "agent_runs": screen + search + ab + final,
        "llm_calls_max": llm,
        "candidates": candidates,
    }


def estimate(cfg: dict, n_screen: int, lo: float, hi: float) -> dict:
    """``one_round``: round 1 with one candidate (what the final-stage reserve and the search
    pre-check always leave room for when it fits); ``expected``: one candidate in every round;
    ``worst``: max_candidates in every round."""
    rounds = int(cfg.get("rounds") or 1)
    llm = float(cfg.get("est_llm_usd") or 0.5)
    out = {}
    for label, r, cands in (
        ("one_round", 1, 1),
        ("expected", rounds, rounds),
        ("worst", rounds, rounds * int(cfg.get("max_candidates") or 1)),
    ):
        c = counts({**cfg, "rounds": r}, n_screen, candidates=cands)
        c["usd_low"] = round(c["agent_runs"] * lo + c["llm_calls_max"] * llm, 2)
        c["usd_high"] = round(c["agent_runs"] * hi + c["llm_calls_max"] * llm, 2)
        out[label] = c
    return out


def parallel_of(cfg: dict) -> int:
    """Tries in flight at once (config ``parallel``, default 1 = serial)."""
    v = cfg.get("parallel")
    n = 1 if v is None else int(v)
    if n < 1:
        raise ValueError(f"parallel must be >= 1, got {n}")
    return n


def final_reserve_usd(
    cfg: dict,
    call_bound: float,
    n_test: int | None = None,
    parallel: int | None = None,
) -> float:
    """What the search keeps back for the final stage, the ONE computation the dry run prints
    and Loop._final_reserve holds: every final run (2 arms x ``n_test`` (default the config's)
    x k_final) at the FIXED final per-run ceiling (final_reserve_run_usd, at most
    run_ceiling_usd) + one worst-case call past it for every final run in flight at once
    (min(parallel, final runs); serial: one). ``parallel`` defaults to the config's. 0 without
    final_reserve_run_usd."""
    per = cfg.get("final_reserve_run_usd")
    if not per:
        return 0.0
    f = min(float(per), float(cfg["run_ceiling_usd"]))
    n = int(cfg["n_test"] if n_test is None else n_test)
    n_runs = 2 * n * int(cfg["k_final"])
    p = parallel_of(cfg) if parallel is None else max(1, int(parallel))
    m = min(p, n_runs) if n_runs > 0 else 1
    return round(n_runs * f + m * float(call_bound), 6)


def cap_needed_usd(
    row: dict, usd: float, per_run: float, cfg: dict, call_bound: float, reserve: float
) -> float:
    """The cap a plan row (``usd`` = its spend at ``per_run`` USD per agent run) needs: the
    spend before the last runs that reserve, + their full reservations (each its ceiling + one
    worst-case call, cost.call_bound_usd: the CLI checks its budget only after a call
    returns). With parallel tries the last min(parallel, runs) runs are in flight together,
    each holding its own reservation. With a final-stage reserve the last reserving runs are
    the last search runs and the reserve (which already holds the final's call bounds) is kept
    on top; without one they are the last runs of all."""
    last = float(cfg["run_ceiling_usd"]) + float(call_bound)
    p = parallel_of(cfg)
    if reserve > 0:
        m = min(p, max(1, int(row["agent_runs"]) - int(row["final"])))
        return round(usd - row["final"] * per_run - m * per_run + m * last + reserve, 2)
    m = min(p, max(1, int(row["agent_runs"])))
    return round(usd - m * per_run + m * last, 2)


def acceptance_power(cfg: dict, val: list[str], by_task: dict) -> dict:
    """Can an A/B on this val split EVER accept? The best case under the pre-registered rule
    (stats.decide): every val task with a prior pass rate < 1 fixed perfectly (B passes all
    k_ab runs, A passes its prior rate x k_ab), every other val task (prior rate 1, or no
    prior record) equal in both arms. ``can_accept`` False means no change can be accepted
    on this split, however good: the hierarchical bootstrap resamples the val TASKS, so with
    too few headroom tasks its lower bound stays at 0."""
    from pdrl_loop.stats import criteria, decide

    k = int(cfg["k_ab"])
    pairs, headroom = {}, []
    for t in val:
        v = by_task.get(t) or {}
        n, p = int(v.get("n") or 0), int(v.get("passes") or 0)
        if n and p < n:
            a = round(k * p / n)
            headroom.append(t)
            pairs[t] = ([1] * a + [0] * (k - a), [1] * k)
        else:
            pairs[t] = ([1] * k, [1] * k)
    crit = criteria(
        cfg["alpha"],
        cfg["n_boot"],
        cfg["seed"],
        cfg["tolerance"],
        0.9,
        protected_mode="prior",
    )
    dec = decide(pairs, [], crit, gain_tasks=list(val))
    out = {
        "val_headroom_tasks": headroom,
        "best_case_lower_bound": (dec.get("bootstrap") or {}).get("lower_bound"),
        "best_case_p_gain": (dec.get("permutation") or {}).get("p_gain"),
        "can_accept": bool(dec.get("accept")),
    }
    if len(headroom) >= 3 and k >= 2:
        # a realistic fix: three headroom tasks fixed in k - 1 of k runs (the control at its
        # prior rate), every other check task equal in both arms
        three = dict(pairs)
        for t in headroom[3:]:
            three[t] = (pairs[t][0], list(pairs[t][0]))
        for t in headroom[:3]:
            three[t] = (pairs[t][0], [1] * (k - 1) + [0])
        d3 = decide(three, [], crit, gain_tasks=list(val))
        out["three_fixed_most_runs"] = {
            "tasks": headroom[:3],
            "lower_bound": (d3.get("bootstrap") or {}).get("lower_bound"),
            "p_gain": (d3.get("permutation") or {}).get("p_gain"),
            "accept": bool(d3.get("accept")),
        }
    return out


def rounds_fit(cfg: dict, lo: float, hi: float, call: float, reserve: float) -> list:
    """Per number of rounds r (1..rounds, one candidate each): the runs, the spend at the low /
    high per-run estimate and the cap it needs (every reservation included, cap_needed_usd);
    ``fits`` = both under the cap. The loop's search pre-check stops before the first round
    that does not fit, and the final still runs from the reserve."""
    out = []
    llm = float(cfg.get("est_llm_usd") or 0.5)
    for r in range(1, int(cfg.get("rounds") or 1) + 1):
        c = counts({**cfg, "rounds": r}, 0, candidates=r)
        row = {
            "rounds": r,
            "agent_runs": c["agent_runs"],
            "llm_calls": c["llm_calls_max"],
        }
        for tag, per in (("low", lo), ("high", hi)):
            usd = round(c["agent_runs"] * per + c["llm_calls_max"] * llm, 2)
            row[f"usd_{tag}"] = usd
            row[f"cap_needed_{tag}"] = cap_needed_usd(c, usd, per, cfg, call, reserve)
            row[f"fits_{tag}"] = max(usd, row[f"cap_needed_{tag}"]) <= float(
                cfg["cap_usd"]
            )
        out.append(row)
    return out


def resolve_model(a, cfg: dict) -> str:
    if cfg.get("expect_model") and cfg.get("model") in (None, "", "prod"):
        # pre-registered: the run's stage 0 halts at $0 unless prod resolves to it, so the
        # plan prices it without starting the product here
        return str(cfg["expect_model"])
    if (cfg.get("agent") or "bare") == "bare" or cfg.get("model") not in (
        None,
        "",
        "prod",
    ):
        return str(cfg["model"])
    if cfg.get("fake_model"):
        return "fake-prod-model (--fake-model)"
    try:
        from pdrl_loop.plugins import load

        plugin = load(cfg.get("agent"))
        AGENT, package_source, run_child = (
            plugin.AGENT,
            plugin.package_source,
            plugin.run_child,
        )
        work = Path(cfg["work_root"]).parent / "_dryrun_model"
        res = run_child(
            {
                "mode": "model",
                "agent_type": cfg.get("agent") or AGENT,
                "benchmark": a.adapter.split(":")[-1],
            },
            repo=Path(a.repo),
            tree=package_source(Path(a.repo)),
            work=work,
            timeout_s=300,
        )
        return (
            res.get("model")
            or f"<unresolved: {res.get('exception')}: {str(res.get('message'))[:200]}>"
        )
    except Exception as exc:  # noqa: BLE001
        return f"<unresolved: {type(exc).__name__}: {exc}>"


class OracleFileDataset:
    """The plan's stand-in when the dataset cannot load on this host (the grader venvs live
    on the EDA VM): the task pool and the recorded exclusions come from the ``--oracle-run``
    file the run itself would read. Plan only; a run always loads the real dataset."""

    kind = "ext"

    def __init__(self, name: str, oracle_run: str, why: str) -> None:
        self.name, self.why = name, why
        self._d = json.loads(Path(oracle_run).read_text())
        self.default_exclude = list(self._d.get("default_exclude") or [])

    def oracle_pool(self, *, exclude, pool=None, oracle_run=None, **_kw):
        excl = set(exclude) | set(self.default_exclude)
        att = self._d.get("attempts") or []
        ids = [x["task_ref"] for x in att if x.get("task_ref") not in excl]
        if pool:
            ids = [t for t in ids if t in set(pool)]
        ok = [
            t for t in ids if any(x["task_ref"] == t and x.get("passed") for x in att)
        ]
        return ok, {
            "source": "oracle_run (dataset not loadable here: " + self.why[:120] + ")",
            "path": str(oracle_run),
            "n_oracle_pass": len(ok),
        }


def dry_run(a, cfg: dict, pool: list[str] | None = None) -> int:
    from pdrl_loop.adapters import make_dataset
    from pdrl_loop.loop import screen_test_draw

    try:
        note = getattr(a, "harness_note", None)
        ds = make_dataset(a.adapter, Path(a.repo), **({"harness_note": note} if note else {}))
    except Exception as exc:  # noqa: BLE001 - no grader venv on this host
        if not cfg.get("oracle_run"):
            raise
        ds = OracleFileDataset(a.adapter, cfg["oracle_run"], f"{type(exc).__name__}")
    req = {"search": cfg["n_search"], "val": cfg["n_val"], "test": cfg["n_test"]}
    req["protected"] = cfg.get("n_protected")
    work = Path(cfg["out"]).parent / "_dryrun_plan" / cfg["run_id"]
    excl = list(cfg["exclude"]) + list(getattr(ds, "default_exclude", []) or [])
    ids, src = ds.oracle_pool(
        seed=cfg["seed"],
        need=10**9,
        exclude=excl,
        work=work,
        oracle_run=cfg.get("oracle_run"),
        pool=pool,
        fake=bool(cfg.get("fake_model")),
    )
    # a check failed when it says so, or (no ``passed`` field) when its task is not in the pool
    # the run uses: the pool is exactly the oracle-passing tasks
    valid = set(ids)
    failed = [
        {
            **c,
            "error": c.get("error")
            or (f"rc={c.get('rc')} reward={c.get('reward')}" if "rc" in c else None),
        }
        for c in (src.get("checked") or [])
        if not c.get("passed", c.get("task") in valid)
    ]
    if cfg.get(
        "oracle_run"
    ):  # an oracle file: its failing attempts (not excluded) are listed
        att = json.loads(Path(cfg["oracle_run"]).read_text()).get("attempts", [])
        failed = [
            {"task": x.get("task_ref"), "error": x.get("error")}
            for x in att
            if not x.get("passed") and x.get("task_ref") not in set(excl)
        ]
    cat = ds.category if (cfg.get("stratify") and hasattr(ds, "category")) else None
    prior_sp = fb_sp = ho_sp = None
    if (
        cfg.get("split_mode") == "smoke"
    ):  # the loop's _split_smoke rule, shown before any run
        import random

        pick = [t for t in dict.fromkeys(cfg.get("prefer_search") or []) if t in ids]
        others = sorted(t for t in ids if t not in set(pick))
        random.Random(cfg["seed"]).shuffle(others)
        cands = (pick + others)[: max(1, int(cfg.get("smoke_screen_max") or 3))]
        # the smoke task is the first H0 failure among these candidates (screened at k=1)
        test, rest = list(cands), list(cands)
        # the run (Loop._split_smoke) uses that ONE task as search, val and test with no
        # protected task: size the plan, the final reserve included, as it does
        cfg = {**cfg, "n_search": 1, "n_val": 1, "n_test": 1, "n_protected": 0}
    elif cfg.get("split_mode") == "screen":
        test, rest, _ = screen_test_draw(ids, int(cfg["n_test"]), cfg["seed"], cat)
    elif cfg.get("split_mode") == "prior":  # the loop's own split function, same inputs
        from pdrl_loop.loop import prior_split

        prior_sp = prior_split(
            ids,
            int(cfg["n_search"]),
            int(cfg["n_val"]),
            int(cfg["n_test"]),
            cfg["seed"],
            (cfg.get("prior_h0") or {}).get("by_task") or {},
        )
        test, rest = prior_sp["test"], prior_sp["search"] + prior_sp["val"]
        extra = [t for t in prior_sp["protected"] if t not in prior_sp["val"]]
        cfg = {**cfg, "n_protected": len(extra)}
    elif cfg.get("split_mode") == "full_benchmark":  # the loop's own split function
        from pdrl_loop.loop import full_benchmark_split

        fb_sp = full_benchmark_split(
            ids,
            int(cfg.get("n_protected") or 0),
            cfg["seed"],
            (cfg.get("prior_h0") or {}).get("by_task") or {},
        )
        test, rest = fb_sp["test"], fb_sp["search"]
    elif cfg.get("split_mode") == "held_out":  # the loop's own split function
        from pdrl_loop.loop import held_out_split, parse_held_out_test

        h, p = parse_held_out_test(cfg.get("held_out_test"))
        ho_sp = held_out_split(
            ids,
            int(cfg["n_val"]),
            h,
            p,
            int(cfg.get("n_protected") or 0),
            cfg["seed"],
            (cfg.get("prior_h0") or {}).get("by_task") or {},
        )
        test, rest = ho_sp["test"], ho_sp["search"]
    else:
        test, rest = ids[: int(cfg["n_test"])], ids[int(cfg["n_test"]) :]
    lo_hi = (a.est_run_usd_range or "").split(",")
    lo = float(lo_hi[0]) if lo_hi[0] else float(cfg.get("est_run_usd") or 0.0)
    hi = float(lo_hi[1]) if len(lo_hi) > 1 else lo
    est = estimate(cfg, len(rest), lo, hi)
    model = resolve_model(a, cfg)
    overshoot = None
    try:
        from pdrl_loop.adapters.ext import EXT_MAX_OUTPUT_TOKENS
        from pdrl_loop.cost import call_bound_usd

        default_mo = EXT_MAX_OUTPUT_TOKENS
        if (cfg.get("agent") or "bare") != "bare":
            from pdrl_loop.plugins import load

            default_mo = load(cfg.get("agent")).PRODUCT_MAX_OUTPUT_TOKENS
        mo = int(cfg.get("max_output_tokens") or default_mo)
        overshoot = round(call_bound_usd(model, mo), 4)
    except Exception as exc:  # noqa: BLE001 - unpriced model: shown, the real run fails closed
        overshoot = f"<unpriced: {type(exc).__name__}: {exc}>"
    call = overshoot if isinstance(overshoot, float) else 0.0
    if cfg.get("full_method"):  # the full method's own plan (plan_full.py)
        from pdrl_loop.plan_full import dry_run_full

        return dry_run_full(a, cfg, ds, ids, src, lo=lo, hi=hi, call=call, work=work)
    reserve = final_reserve_usd(cfg, call)
    for row in est.values():
        row["cap_needed_low"] = cap_needed_usd(
            row, row["usd_low"], lo, cfg, call, reserve
        )
        row["cap_needed_high"] = cap_needed_usd(
            row, row["usd_high"], hi, cfg, call, reserve
        )
    plan = {
        "dry_run": True,
        "spend_usd": 0.0,
        "dataset": a.adapter,
        "agent": cfg.get("agent") or "bare",
        "driver": "product (child process per run, AGENT_PACKAGES_DIR = harness tree copy)"
        if (cfg.get("agent") or "bare") != "bare"
        else "ext-bench bare claude -p",
        "model": model,
        "effort": cfg.get("effort"),
        "allow_execution": cfg.get("allow_execution"),
        "split_mode": cfg.get("split_mode"),
        "oracle": {
            "source": src.get("source"),
            "n_valid": len(ids),
            "failed": [{"task": c["task"], "error": c.get("error")} for c in failed],
            "excluded": sorted(set(excl)),
        },
        "tasks": {
            "test": test,
            "screen" if cfg.get("split_mode") == "screen" else "rest": rest,
            "sizes_requested": req,
            "sizes_planned": {
                "search": cfg["n_search"],
                "val": cfg["n_val"],
                "test": cfg["n_test"],
                "protected": cfg.get("n_protected"),
            },
        },
        "reps": {
            "screen_k": screen_k_used(cfg),
            "k_search": cfg["k_search"],
            "k_ab": cfg["k_ab"],
            "k_final": cfg["k_final"],
            "rounds": cfg.get("rounds"),
            "max_candidates": cfg.get("max_candidates"),
            "protected_mode": cfg.get("protected_mode"),
        },
        "per_turn_usd": {
            "low": lo,
            "high": hi,
            "ceiling": cfg["run_ceiling_usd"],
            "overshoot_reserved": overshoot,
        },
        "llm_call_usd": cfg.get("est_llm_usd"),
        "estimate": est,
        "parallel": parallel_of(cfg),
        "final_reserve_usd": round(reserve, 2),
        # reserve + the full reservations of the search runs in flight at once
        "min_cap_usd": round(
            reserve
            + min(
                parallel_of(cfg),
                max(
                    1,
                    est["one_round"]["agent_runs"] - est["one_round"]["final"],
                ),
            )
            * (
                float(cfg["run_ceiling_usd"])
                + (overshoot if isinstance(overshoot, float) else 0.0)
            ),
            2,
        ),
        "smoke": bool(cfg.get("smoke")),
        "cap_usd": cfg["cap_usd"],
        # the spend at the high estimate AND every reservation (ceiling + one worst-case
        # call per run, the final reserve) fit under the cap
        "fits_cap": {
            k: max(v["usd_high"], v["cap_needed_high"]) <= float(cfg["cap_usd"])
            for k, v in est.items()
        },
    }
    plan["rounds_fit"] = rounds_fit(cfg, lo, hi, call, reserve)
    plan["prereg"] = cfg.get("prereg")
    if prior_sp is not None:
        plan["prior_split"] = {
            "source": {
                k: v for k, v in (cfg.get("prior_h0") or {}).items() if k != "by_task"
            },
            **{
                k: {t: prior_sp["prior"][t] for t in prior_sp[k]}
                for k in ("search", "val", "test", "unused")
            },
            "protected": prior_sp["protected"],
            "protected_beside_val": int(cfg.get("n_protected") or 0),
            "strata": prior_sp["stratified"]["strata"],
            "counts": prior_sp["stratified"]["counts"],
            "power": acceptance_power(
                cfg, prior_sp["val"], (cfg.get("prior_h0") or {}).get("by_task") or {}
            ),
        }
    if fb_sp is not None:
        by_task = (cfg.get("prior_h0") or {}).get("by_task") or {}
        got = [len(fb_sp["search"]), len(fb_sp["val"]), len(fb_sp["test"])]
        want = [int(cfg["n_search"]), int(cfg["n_val"]), int(cfg["n_test"])]
        exp = cfg.get("expect_pool")
        plan["full_benchmark"] = {
            "label": FULL_BENCHMARK_LABEL,
            "groups": {
                g: {t: fb_sp["prior"][t] for t in ts}
                for g, ts in fb_sp["groups"].items()
            },
            "search_and_check": fb_sp["val"],
            "protected": fb_sp["protected"],
            "final": fb_sp["test"],
            "sizes_match": got == want,
            "sizes_got": got,
            "pool_matches": None if not exp else sorted(ids) == sorted(exp),
            "power": acceptance_power(cfg, fb_sp["val"], by_task),
        }
    if ho_sp is not None:
        by_task = (cfg.get("prior_h0") or {}).get("by_task") or {}
        exp = cfg.get("expect_pool")
        plan["held_out"] = {
            "check": {t: ho_sp["prior"][t] for t in ho_sp["val"]},
            "test_headroom": {t: ho_sp["prior"][t] for t in ho_sp["test_groups"]["headroom"]},
            "test_pass": {t: ho_sp["prior"][t] for t in ho_sp["test_groups"]["always_pass"]},
            "protected": ho_sp["protected"],
            "unused": ho_sp["unused"],
            "pool_matches": None if not exp else sorted(ids) == sorted(exp),
            "power": acceptance_power(cfg, ho_sp["val"], by_task),
        }
    _print(plan)
    write = Path(work) / "plan.json"
    write.parent.mkdir(parents=True, exist_ok=True)
    write.write_text(json.dumps(plan, indent=1))
    print(f"plan file: {write}", file=sys.stderr)
    return 0


def _prior_lines(ps: dict | None) -> list[str]:
    """Split mode prior: each split's tasks with their prior H0 passes/runs."""
    if not ps:
        return []

    def fmt(d: dict) -> str:
        return ", ".join(
            f"{t} {v['passes']}/{v['n']}" if v["n"] else f"{t} unknown"
            for t, v in d.items()
        )

    src = ps.get("source") or {}
    out = [
        f"prior H0 record: runs {src.get('only_runs') or src.get('runs_scanned')}; "
        f"identity {src.get('identity')}; strata {ps.get('strata')}",
    ]
    for k in ("search", "val", "test", "unused"):
        if ps.get(k) or k != "unused":
            out.append(f"  {k} ({len(ps.get(k) or {})}): {fmt(ps.get(k) or {})}")
    out.append(
        f"  protected (always_pass of search + val): {', '.join(ps['protected']) or 'none'}"
        f"; {ps['protected_beside_val']} of them run beside val in every A/B"
    )
    out += _power_line(ps.get("power") or {}, "val")
    return out


def _power_line(pw: dict, what: str) -> list[str]:
    if not pw:
        return []
    out = [
        f"  A/B power, best case (every {what} headroom task {pw['val_headroom_tasks']} fixed "
        f"in all k_ab runs, the other {what} tasks equal in both arms): lower bound "
        f"{pw['best_case_lower_bound']}, p_gain {pw['best_case_p_gain']}: "
        + (
            "a real fix CAN be accepted"
            if pw["can_accept"]
            else f"A REAL FIX CANNOT BE ACCEPTED on this {what} split (< 3 headroom tasks; "
            "only control-arm failures on prior-always-pass tasks could add gain)"
        )
    ]
    t3 = pw.get("three_fixed_most_runs")
    if t3:
        out.append(
            f"  A/B power, three fixed in k_ab-1 of k_ab runs ({', '.join(t3['tasks'])}; "
            f"control at its prior rate): lower bound {t3['lower_bound']}, p_gain "
            f"{t3['p_gain']}: " + ("accepted" if t3["accept"] else "NOT accepted")
        )
    return out


def _full_benchmark_lines(fb: dict | None) -> list[str]:
    """Split mode full_benchmark: the groups with their prior H0 passes/runs, power."""
    if not fb:
        return []

    def fmt(d: dict) -> str:
        return (
            ", ".join(
                f"{t} {v['passes']}/{v['n']}" if v["n"] else f"{t} no record"
                for t, v in d.items()
            )
            or "none"
        )

    g = fb["groups"]
    return [
        f"FULL BENCHMARK, {fb['label']}",
        f"  headroom = search = check ({len(g['headroom'])}): {fmt(g['headroom'])}",
        f"  always-pass ({len(g['always_pass'])}): {fmt(g['always_pass'])}",
        f"  no prior record, final only ({len(g['no_prior'])}): {fmt(g['no_prior'])}",
        f"  protected (fixed, distinct from check): {', '.join(fb['protected'])}",
        f"  final: all {len(fb['final'])} tasks; registered sizes match: "
        f"{fb['sizes_match']} {fb['sizes_got']}; registered pool matches: "
        f"{fb['pool_matches']}",
        *_power_line(fb.get("power") or {}, "check"),
    ]


def _held_out_lines(ho: dict | None) -> list[str]:
    """Split mode held_out: check / test groups with their prior H0 passes/runs, power."""
    if not ho:
        return []

    def fmt(d: dict) -> str:
        return ", ".join(f"{t} {v['passes']}/{v['n']}" for t, v in d.items()) or "none"

    return [
        "HELD OUT: the test split shares no task with search / check / protected",
        f"  check = search, headroom ({len(ho['check'])}): {fmt(ho['check'])}",
        f"  test headroom ({len(ho['test_headroom'])}): {fmt(ho['test_headroom'])}",
        f"  test always-pass ({len(ho['test_pass'])}): {fmt(ho['test_pass'])}",
        f"  protected (fixed, always-pass, not in test): {', '.join(ho['protected'])}",
        f"  unused: {len(ho['unused'])}; registered pool matches: {ho['pool_matches']}",
        *_power_line(ho.get("power") or {}, "check"),
    ]


def _print(p: dict) -> None:
    t, e = p["tasks"], p["estimate"]
    rest_key = "screen" if "screen" in t else "rest"
    lines = [
        f"DRY RUN ($0, no agent run, no model call)  dataset={p['dataset']}",
        f"agent={p['agent']}  driver={p['driver']}",
        f"model={p['model']}  effort={p['effort']}  allow_execution={p['allow_execution']}",
        f"oracle: {p['oracle']['n_valid']} valid ({p['oracle']['source']}); failed: "
        + (", ".join(f"{f['task']}" for f in p["oracle"]["failed"]) or "none")
        + f"; excluded: {', '.join(p['oracle']['excluded']) or 'none'}",
        f"split_mode={p['split_mode']}"
        + (
            " (SMOKE: the first H0 failure of these candidates = search = val = test; no claim)"
            if p["smoke"]
            else ""
        )
        + f"  test ({len(t['test'])}): {', '.join(t['test'])}",
        f"{rest_key} ({len(t[rest_key])}): {', '.join(t[rest_key])}",
        *_prior_lines(p.get("prior_split")),
        *_full_benchmark_lines(p.get("full_benchmark")),
        *_held_out_lines(p.get("held_out")),
        f"requested sizes: {t['sizes_requested']}; planned: {t['sizes_planned']}",
        f"reps: {p['reps']}",
        f"per turn: ${p['per_turn_usd']['low']:.2f}-${p['per_turn_usd']['high']:.2f} "
        f"(ceiling ${p['per_turn_usd']['ceiling']:.2f} + one worst-case call "
        f"{p['per_turn_usd']['overshoot_reserved']} reserved per run); judge/fixer call "
        f"${p['llm_call_usd']}",
    ]
    for k, v in e.items():
        lines.append(
            f"{k:9s}: screen {v['screen_or_h0']} + search {v['search_rounds_2plus']} + A/B {v['ab']} "
            f"+ final {v['final']} = {v['agent_runs']} runs; {v['llm_calls_max']} LLM calls; "
            f"${v['usd_low']:.2f}-${v['usd_high']:.2f}; cap needed "
            f"${v['cap_needed_low']:.2f}-${v['cap_needed_high']:.2f}"
        )
    for row in p.get("rounds_fit") or []:
        lines.append(
            f"rounds={row['rounds']}: {row['agent_runs']} runs + {row['llm_calls']} LLM calls; "
            f"${row['usd_low']:.2f}-${row['usd_high']:.2f}; cap needed "
            f"${row['cap_needed_low']:.2f}-${row['cap_needed_high']:.2f}; fits low/high: "
            f"{row['fits_low']}/{row['fits_high']}"
        )
    par = int(p.get("parallel") or 1)
    lines.append(
        f"final-stage reserve ${p['final_reserve_usd']:.2f}; smallest workable cap "
        f"${p['min_cap_usd']:.2f} ("
        + (
            "reserve + one run's ceiling + worst-case call"
            if par <= 1
            else f"reserve + the ceiling + worst-case call of each of {par} runs in flight"
        )
        + f"); parallel tries: {par}; "
        f"cap ${p['cap_usd']:.2f}; "
        f"fits at the high estimate: {p['fits_cap']}"
    )
    if p.get("prereg"):
        pr = p["prereg"]
        lines.append(
            f"pre-registration: {pr.get('path')} sha256 {str(pr.get('sha256'))[:16]} "
            f"(document verified: {pr.get('verified')})"
        )
    print("\n".join(lines))
