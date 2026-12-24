"""``run --dry-run`` of a full-method run (config ``full_method``, split mode functional): the
split the loop will draw (the same ``functional_split``), runs and model calls per stage
(``functional_counts``), expected spend, the cap the run needs (every reservation: the search
runs in flight at their ceiling + one worst-case call each, and the final reserve) and a wall
time band. $0: no agent run, no model call, no run dir.
"""

from __future__ import annotations

import json
import math
import sys
from pathlib import Path


def functional_plan(a, cfg: dict, ds, ids: list[str], src: dict, *, lo: float, hi: float,
                    call: float) -> dict:
    from pdrl_loop.full_loop import fm_get, fm_tasks, functional_counts, functional_split
    from pdrl_loop.plan import cap_needed_usd, final_reserve_usd, parallel_of

    by_task = (cfg.get("prior_h0") or {}).get("by_task") or {}
    tasks = fm_tasks(cfg)
    task = tasks[0] if len(tasks) == 1 else tasks
    n_cand = int(fm_get(cfg, "controls", "n_candidates", default=5))
    cal = fm_get(cfg, "calibration", "tasks", default=[]) or []
    note = None
    for t in tasks:  # the launch gate: a task that is not oracle-valid refuses here
        if t not in ids:
            raise PlanRefused(f"functional task {t!r} is not oracle-valid ({src.get('source')})")
    feats, err = (ds, None) if hasattr(ds, "control_features") else (
        None, ValueError(f"no plan-time task features for {a.adapter}"))
    if feats is not None:
        try:
            sp = functional_split(feats, ids, task, by_task, cal, n_cand,
                                  fm_get(cfg, "controls", "expect_candidates"))
        except ValueError as exc:
            raise PlanRefused(f"functional split: {exc}") from None
    else:
        exc = err
        note = (f"control candidates not listed ({type(exc).__name__}: {exc}); the run's split "
                "stage on the VM lists them and halts before any run if they are not "
                "controls.expect_candidates; counted at n_candidates")
        missing = [t for t in dict.fromkeys(cal) if t not in ids]
        both = [t for t in tasks if t in cal]
        if missing or both:
            why = ([f"not oracle-valid here: {missing}"] if missing else []) + (
                [f"includes the functional task(s) {both}"] if both else [])
            raise PlanRefused("functional split: registered calibration tasks " + "; ".join(why))
        sp = {"calib_tasks": list(dict.fromkeys(cal)), "control_candidates": []}
    cnt = functional_counts(cfg, n_cal=len(sp["calib_tasks"]),
                            n_ctrl_cand=len(sp["control_candidates"]) or n_cand)
    n_t = len(tasks)
    reserve = final_reserve_usd({**cfg, "n_test": n_t}, call)
    llm_usd = float(cfg.get("est_llm_usd") or 0.5)
    p = parallel_of(cfg)
    lo_min, hi_min = (float(x) for x in str(fm_get(cfg, "est_run_min_range") or "2,4").split(","))
    rows = {}
    for label, c in cnt.items():
        runs = c["n_agent_runs"]
        row = {"agent_runs": runs, "final": c["final_runs"]}
        usd_lo = round(runs * lo + c["n_llm_calls"] * llm_usd, 2)
        usd_hi = round(runs * hi + c["n_llm_calls"] * llm_usd, 2)
        # stages run one after another; within a stage up to `parallel` tries at once
        waves = sum(math.ceil(n / p) for n in c["agent_runs"].values() if n)
        rows[label] = {
            **c,
            "usd_low": usd_lo,
            "usd_high": usd_hi,
            "cap_needed_low": cap_needed_usd(row, usd_lo, lo, {**cfg, "n_test": n_t}, call, reserve),
            "cap_needed_high": cap_needed_usd(row, usd_hi, hi, {**cfg, "n_test": n_t}, call, reserve),
            "wall_hours": [round(waves * lo_min / 60 + 0.25, 1), round(waves * hi_min / 60 + 0.75, 1)],
            "waves": waves,
        }
    by = {t: by_task.get(t) for t in tasks + sp["calib_tasks"] + [x["task"] for x in sp["control_candidates"]]}
    return {
        "dry_run": True, "spend_usd": 0.0, "dataset": a.adapter,
        "mode": "full method, functional (one task)" if n_t == 1 else f"full method, functional ({n_t} tasks)",
        "task": task, "prior_record": by, "calib_tasks": sp["calib_tasks"],
        "control_candidates": sp["control_candidates"], "control_note": note, "oracle": {"source": src.get("source"), "n_valid": len(ids)},
        "per_run_usd": [lo, hi], "llm_call_usd": llm_usd, "call_bound_usd": call, "parallel": p,
        "final_reserve_usd": round(reserve, 2), "estimate": rows, "cap_usd": cfg["cap_usd"],
        "fits_cap": {k: max(v["usd_high"], v["cap_needed_high"]) <= float(cfg["cap_usd"]) for k, v in rows.items()},
        "prereg": cfg.get("prereg"), "full_method": cfg.get("full_method"),
    }


def print_plan(pl: dict) -> None:
    w = sys.stdout.write
    ts = pl["task"] if isinstance(pl["task"], list) else [pl["task"]]
    w(f"DRY RUN ($0, no agent run, no model call) dataset={pl['dataset']} {pl['mode']}: task{'' if len(ts) == 1 else 's'} "
      + ", ".join(f"{t} (prior H0 {pl['prior_record'].get(t)})" for t in ts) + "\n")
    if pl.get("control_note"):
        w(f"  NOTE {pl['control_note']}\n")
    w(f"  calibration tasks (held aside): {pl['calib_tasks']}\n")
    w("  control candidates (nearest first): " + ", ".join(
        f"{x['task']} ({x['family']}, {x['size']} dev)" for x in pl["control_candidates"]) + "\n")
    w(f"  per run ${pl['per_run_usd'][0]:.2f}-{pl['per_run_usd'][1]:.2f}, model call <= ${pl['llm_call_usd']:.2f}, "
      f"parallel {pl['parallel']}, final reserve ${pl['final_reserve_usd']:.2f}\n")
    for label, r in pl["estimate"].items():
        w(f"  [{label}: {r['candidates']} candidate(s)]\n")
        for k, v in r["agent_runs"].items():
            w(f"    {v:4d}  {k}\n")
        w(f"    {r['n_agent_runs']:4d}  agent runs in all; {r['n_llm_calls']} model calls (at most)\n")
        w(f"    spend ${r['usd_low']:.2f}-{r['usd_high']:.2f}; cap needed ${r['cap_needed_low']:.2f}-"
          f"{r['cap_needed_high']:.2f}; wall {r['wall_hours'][0]}-{r['wall_hours'][1]} h ({r['waves']} waves)\n")
    w(f"  cap ${pl['cap_usd']}: fits {pl['fits_cap']}\n")


class PlanRefused(ValueError):
    """The plan refuses the run (the CLI prints ``refused: ...`` and exits 2, as every refusal)."""


def dry_run_full(a, cfg: dict, ds, ids, src, *, lo, hi, call, work: Path) -> int:
    try:
        pl = functional_plan(a, cfg, ds, ids, src, lo=lo, hi=hi, call=call)
    except PlanRefused as exc:
        print(f"refused: {exc}", file=sys.stderr)
        return 2
    print_plan(pl)
    out = Path(work) / "plan.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(pl, indent=1, default=str))
    print(f"plan file: {out}", file=sys.stderr)
    return 0
