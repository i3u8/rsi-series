#!/usr/bin/env python3
"""Hybrid acceptance rules (RRSI noise band + controls / floor / bootstrap bound) on the
false-win study's nulls. Companion to rule_variants.py; analysis.py and rule_variants.py are
imported unchanged. The shared RNG stream of rule_variants.run is consumed in exactly the same
order (every new draw uses its own RNG), so all reference rows reproduce bit for bit; this is
checked against rule_variants.json at the end of the run.

Band (tolerance) designs
  fixed  : RRSI-adapted design. One band per experiment, measured ONCE from the experiment's REAL
           base arm (2,000 half-splits of each gain case's base reps, statistic = mean over cases
           of the per-case mean-over-reps difference between the two halves), before any null is
           drawn. Quantile variants q01 / q025 / q05 come from the same 2,000 values.
  in-cmp : leak check. The band is measured from the base arm OF THE COMPARISON BEING TESTED only
           (pseudo-incumbent in best-of-k, pseudo-base half in A/A, real base arm on real data,
           resampled base arm in replicates); the branch arm is never used.
Paired delta = mean over cases of mean over reps of (branch_i - base_i). With equal paired reps
per arm (always true here: exp_pairs keeps only complete pairs) it equals RRSI's aggregate.
Usage: python3 rule_hybrid.py [--quick] -> rule_hybrid.json
"""
from __future__ import annotations

import json
import os
import random
import sys
import time

import analysis as A
import rule_variants as RV
from analysis import EPS, SEED, N_BOOT, _mean

HERE = os.path.dirname(os.path.abspath(__file__))
QS = {"q01": 0.01, "q025": 0.025, "q05": 0.05}
ORIG_RULES = list(RV.RULES)
ORIG_EVAL = RV.evaluate
ORIG_RRSI_DELTA = A.rrsi_delta


class Tol(float):
    """float == the original RRSI delta (q01), carrying the other quantiles."""


def band_values(gain, rr, n=A.RRSI_NULL):
    vals = []
    for _ in range(n):
        tot = 0.0
        for t in sorted(gain):
            a = gain[t][0]
            idx = list(range(len(a)))
            rr.shuffle(idx)
            h = len(a) // 2
            tot += (_mean([a[i] for i in idx[h:2 * h]]) - _mean([a[i] for i in idx[:h]])) if h else 0.0
        vals.append(tot / len(gain))
    vals.sort()
    return {q: abs(vals[int(p * n)]) for q, p in QS.items()}


def patched_rrsi_delta(gain, seed, n=A.RRSI_NULL, pct=A.RRSI_PCT):
    qs = band_values(gain, random.Random(seed), n)  # same draws as analysis.rrsi_delta
    v = Tol(qs["q01"])
    assert float(v) == ORIG_RRSI_DELTA(gain, seed, n, pct)
    v.q = qs
    return v


_cache = {}


def incmp_band(gp):
    """Band from the compared base arm only (content-seeded own RNG; branch arm unused)."""
    key = tuple(tuple(gp[t][0]) for t in sorted(gp))
    if key not in _cache:
        if len(_cache) > 64:
            _cache.clear()
        _cache[key] = band_values({t: gp[t] for t in gp}, random.Random(hash(key) & 0xFFFFFFFF))
    return _cache[key]


def step_of(gp):
    """One discrete step of the statistic: one (case, rep) pair flipping 0 <-> 1."""
    n = len(gp)
    return max(1.0 / (n * len(b)) for a, b in gp.values())


HYB = ([f"H1_{q}" for q in QS] + [f"H2_{q}_T" for q in QS] + [f"H3_{q}_P" for q in QS]
       + ["H4_rrsi_T", "H4_rrsi_P"]
       + ["H5a_step", "H5a_step_T", "H5a_step_P", "H5b_nd3", "H5b_nd3_P"]
       + ["H6_T_hier", "H6_P_hier", "H6_P_flat"]
       + ["H1_q01_incmp", "H3_q01_P_incmp"])
STATS = {"floor_hit": 0, "floor_cmp": 0, "pd_max_abs": 0.0, "h1_rrsi_mismatch": 0}


def evaluate(gp, cp, kinds, seed, n_boot, rdelta):
    dec, dec0, st = ORIG_EVAL(gp, cp, kinds, seed, n_boot, rdelta)
    if isinstance(rdelta, Tol):
        qs = rdelta.q
    else:  # pooled suites: fixed band from the pooled clusters' real base reps, own seed
        qs = band_values(gp, random.Random(SEED + 777))
    d = _mean([_mean(b) - _mean(a) for a, b in gp.values()])  # RRSI statistic
    dp = _mean([_mean([b[i] - a[i] for i in range(len(a))]) for a, b in gp.values()])  # paired
    STATS["pd_max_abs"] = max(STATS["pd_max_abs"], abs(d - dp))
    pos = st["delta"] > EPS
    lazy = {}

    def cP():
        if "p" not in lazy:
            lazy["p"] = not RV.product_moved(cp, kinds, n_boot, seed)
        return lazy["p"]

    def flat():
        if "f" not in lazy:
            lazy["f"] = RV._boot_mean(RV._deltas(gp), n_boot, seed ^ 0x2B2B2B)[0] > EPS
        return lazy["f"]

    cT = not A.controls_hold(cp)
    hier = st["ci95"][0] > EPS
    step = step_of(gp)
    nd = RV.n_differing(gp)
    h = {}
    for q in QS:
        h[f"H1_{q}"] = pos and d > qs[q] + EPS
    STATS["h1_rrsi_mismatch"] += isinstance(rdelta, Tol) and h["H1_q01"] != dec["rrsi"]
    for q in QS:
        h[f"H2_{q}_T"] = h[f"H1_{q}"] and cT
        h[f"H3_{q}_P"] = h[f"H1_{q}"] and cP()
    h["H4_rrsi_T"] = pos and dec["rrsi"] and cT
    h["H4_rrsi_P"] = pos and dec["rrsi"] and cP()
    STATS["floor_cmp"] += 1
    STATS["floor_hit"] += qs["q01"] < step - EPS
    tol5 = max(qs["q01"], step)
    h["H5a_step"] = pos and d > tol5 + EPS
    h["H5a_step_T"] = h["H5a_step"] and cT
    h["H5a_step_P"] = h["H5a_step"] and cP()
    h["H5b_nd3"] = h["H1_q01"] and nd >= 3
    h["H5b_nd3_P"] = h["H5b_nd3"] and cP()
    h["H6_T_hier"] = h["H1_q01"] and cT and hier
    h["H6_P_hier"] = h["H1_q01"] and cP() and hier
    h["H6_P_flat"] = h["H1_q01"] and cP() and pos and flat()
    if pos:
        ib = incmp_band(gp)["q01"]
        h["H1_q01_incmp"] = d > ib + EPS
        h["H3_q01_P_incmp"] = h["H1_q01_incmp"] and cP()
    else:
        h["H1_q01_incmp"] = h["H3_q01_P_incmp"] = False
    h = {k: bool(v) for k, v in h.items()}
    # controls-ignored variant: controls T and P both treated as holding
    h0 = dict(h)
    for k in h0:
        if k.endswith("_T") or k.endswith("_P") or "_P_" in k or "_T_" in k:
            base = {"H2": "H1", "H3": "H1"}.get(k[:2])
            if base:
                h0[k] = h[f"H1_{k.split('_')[1]}" + ("_incmp" if k.endswith("incmp") else "")]
            elif k.startswith("H4"):
                h0[k] = bool(pos and dec["rrsi"])
            elif k.startswith("H5a"):
                h0[k] = h["H5a_step"]
            elif k.startswith("H5b"):
                h0[k] = h["H5b_nd3"]
            elif k.startswith("H6"):
                h0[k] = h["H1_q01"] and pos and (hier if "hier" in k else flat())
    return {**dec, **h}, {**dec0, **h0}, st


def per_exp_bands(recs, by):
    out = []
    i = 0
    for r in recs:
        if r["provenance"] != "raw" or not r["included"]:
            continue
        g, _, _ = A.gain_and_controls(by[r["experiment_id"]])
        g = {t: v for t, v in g.items() if len(v[0]) >= 2}
        if not g:
            continue
        qs = band_values(g, random.Random(SEED + 101 * i))
        out.append({"experiment_id": r["experiment_id"], "n_cases": len(g),
                    "reps": sorted({len(v[0]) for v in g.values()}), "step": step_of(g),
                    **qs, "floor_hit": qs["q01"] < step_of(g) - EPS,
                    "proven_gain": r["verdict"]["class"] == "proven gain"})
        i += 1
    return out


if __name__ == "__main__":
    quick = "--quick" in sys.argv
    t0 = time.time()
    A.rrsi_delta = patched_rrsi_delta
    RV.evaluate = evaluate
    RV.RULES = ORIG_RULES + HYB
    recs, by = A.load()
    n_sim, n_boot = (60, 300) if quick else (400, 1000)
    O = RV.run(recs, by, n_sim=n_sim, n_boot=n_boot)
    O["pooled_suites"] = RV.pooled_suites(recs, by, n_boot=2000 if quick else N_BOOT)
    O["bands_per_experiment"] = per_exp_bands(recs, by)
    O["stats"] = dict(STATS)
    if not quick:
        ref = json.load(open(os.path.join(HERE, "rule_variants.json")))
        bad = [x for x in ORIG_RULES if json.loads(json.dumps(O["by_rule"][x])) != ref["by_rule"][x]]
        badp = [s for s in ref["pooled_suites"] if
                [x for x in O["pooled_suites"][s]["accepted_by"] if x in ORIG_RULES] != ref["pooled_suites"][s]["accepted_by"]]
        O["reproduces_rule_variants"] = {"by_rule_mismatches": bad, "pooled_mismatches": badp}
        print("reproduce:", O["reproduces_rule_variants"])
    O["runtime_s"] = time.time() - t0
    path = os.path.join(HERE, "rule_hybrid_quick.json" if quick else "rule_hybrid.json")
    json.dump(O, open(path, "w"), indent=1)
    print("wrote", path, "stats", STATS, "runtime", round(O["runtime_s"]))
