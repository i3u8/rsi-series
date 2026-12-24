"""Negative controls near the change (``full_method.controls``; agent-eval
suggest_controls, ported to benchmarks).

A control is nearby behaviour that is right today:

* select: tasks of the SAME category as the change's task (on SGAnalog: transcription vs
  sizing, the benchmark's own analysis types) from this agent's prior always-pass record,
  ranked by nearness: same circuit family first, then the smallest size difference (devices),
  ties by task id. ``n_candidates`` are drawn (calibration tasks and the change's own tasks
  excluded);
* replay + spread: the base harness (H0) runs each candidate ``k_base`` (>= 3) times; it
  qualifies only when it passes in EVERY rep and (scored tasks) its score SD is <= ``max_sd``;
* the first ``n`` qualifiers are the controls. Expert approval is ``pending`` (no expert in a
  benchmark run; reports say so).

The A/B's verdict per control is the paper's MOVED / HELD rule (fullstats.control_verdict).
"""

from __future__ import annotations

from pdrl_loop.fullstats import sd

DEFAULTS = {"n": 3, "n_candidates": 5, "k_base": 3, "max_sd": 0.10}


def _key(t: str):
    import re

    return [int(x) if x.isdigit() else x for x in re.split(r"(\d+)", str(t))]


def features(ds, ref: str) -> dict:
    f = getattr(ds, "control_features", None)
    if callable(f):
        return f(ref) or {}
    cat = ds.category(ref) if hasattr(ds, "category") else None
    return {"category": cat, "family": None, "size": None}


def nearby(ds, change_tasks: list[str], pool: list[str], *, n: int, exclude=()) -> list[dict]:
    """Candidates ranked by nearness to the change's task(s) (module docstring)."""
    src = [features(ds, t) for t in change_tasks]
    out = []
    for t in pool:
        if t in set(change_tasks) | set(exclude):
            continue
        f = features(ds, t)
        best = None
        for s in src:
            if f.get("category") != s.get("category"):
                continue
            fam = 0 if (f.get("family") and f.get("family") == s.get("family")) else 1
            size = abs(int(f.get("size") or 0) - int(s.get("size") or 0))
            d = (fam, size)
            best = d if best is None or d < best else best
        if best is None:
            continue
        out.append({"task": t, "category": f.get("category"), "family": f.get("family"),
                    "size": f.get("size"), "same_family": best[0] == 0, "size_diff": best[1]})
    out.sort(key=lambda x: (not x["same_family"], x["size_diff"], _key(x["task"])))
    return out[:n]


def qualify(runs: dict[str, list[dict]], *, k_base: int, max_sd: float, kind_of) -> dict:
    """``runs``: task -> its base (H0) qualification run records (infra errors excluded)."""
    out = {}
    for t, rs in runs.items():
        passes = [int(bool(r.get("passed"))) for r in rs]
        scores = [float(r["score"]) for r in rs if isinstance(r.get("score"), (int, float))]
        kind = kind_of(t)
        s = sd(scores) if kind == "scored" and len(scores) >= 2 else sd([float(x) for x in passes])
        why = []
        if len(rs) < k_base:
            why.append(f"{len(rs)} scored base run(s) < k_base {k_base}")
        if not all(passes):
            why.append(f"base failed {passes.count(0)} of {len(passes)}")
        if s > max_sd + 1e-9:
            why.append(f"base SD {s:.3f} > {max_sd}")
        out[t] = {"qualified": not why, "why": "; ".join(why) or None, "kind": kind,
                  "base_passes": passes, "base_scores": scores, "base_sd": round(s, 4),
                  "expert_status": "pending"}
    return out
