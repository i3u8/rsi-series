#!/usr/bin/env python3
"""Acceptance-rule variants on the false-win study's nulls (companion to analysis.py).

Re-runs analysis.false_win_study's three measures with the SAME nulls, seeds and bootstrap
counts (the shared RNG stream is consumed in exactly the same order, so the existing naive, PD,
CI-only and RRSI numbers reproduce bit for bit), and evaluates extra rules on every comparison:

  V1h  CI-only, hierarchical bootstrap (cases, then reps within case and arm) lower bound > 0
       (= analysis.py's "ci_only"; bound = 2.5th percentile, i.e. one-sided 97.5%)
  V1f  CI-only, flat bootstrap of the per-(case, rep) paired deltas (product tooling, paired.py)
  V2*  V1 + controls hold. Controls T = analysis.py rule (no control mean down by > 0.2);
       controls P = product rule (negative_controls.py: pass/fail control MOVED if any rep that
       passes (>= 0.6) on base fails on branch; scored control MOVED if its flat bootstrap 95% CI
       of the per-rep delta excludes 0 or |mean delta| > 2 x base SD; both directions)
  V3*  V2 + point delta >= m, m in {0.05, 0.10} (score units: scores in [0, 1], so 0.05 = 5
       percentage points of pass rate or 0.05 of the judge-panel mean)
  V5*  hierarchical bound > 0 AND sign-flip p_gain < 0.05 AND controls hold
Usage: python3 rule_variants.py [--quick]   -> rule_variants.json
"""
from __future__ import annotations

import json
import os
import random
import statistics
import sys
from collections import defaultdict

import analysis as A
from analysis import EPS, SEED, N_BOOT, _mean, wilson, quartiles

HERE = os.path.dirname(os.path.abspath(__file__))
PASS = 0.6
SD_FACTOR = 2.0
MS = (0.05, 0.10)
BINS = ("<6", "6-10", ">10")


def _bin(n):
    return "<6" if n < 6 else "6-10" if n <= 10 else ">10"


def _deltas(pairs):
    out = []
    for t, (a, b) in sorted(pairs.items()):
        for i in range(min(len(a), len(b))):
            out.append(b[i] - a[i])
    return out


def n_differing(pairs):
    return sum(1 for d in _deltas(pairs) if abs(d) > EPS)


def _boot_mean(xs, n_boot, seed):
    rng = random.Random(seed)
    ms = sorted(_mean([rng.choice(xs) for _ in xs]) for _ in range(n_boot))
    return ms[int(0.025 * n_boot)], ms[min(n_boot - 1, int(0.975 * n_boot))]


def product_moved(ctrl, kinds, n_boot, seed):
    moved = []
    for j, (t, (a, b)) in enumerate(sorted(ctrl.items())):
        m = min(len(a), len(b))
        if m == 0:
            continue
        if kinds.get(t) == "pf":
            if any(a[i] >= PASS and b[i] < PASS for i in range(m)):
                moved.append(t)
            continue
        d = [b[i] - a[i] for i in range(m)]
        lo, hi = _boot_mean(d, n_boot, seed + 7919 * (j + 1))
        sd = statistics.stdev(a) if len(a) >= 2 else None
        if lo > EPS or hi < -EPS or (sd is not None and abs(_mean(d)) > SD_FACTOR * sd + EPS):
            moved.append(t)
    return moved


RULES = (["naive", "pd", "rrsi", "V1h", "V1f", "V2h_T", "V2h_P", "V2f_T", "V2f_P"]
         + [f"V3{f}_{c}_m{m:.2f}" for f in "hf" for c in "TP" for m in MS]
         + ["V5h_T", "V5h_P", "V5f_P"])


def _decide(st, hier, flat, cT, cP, rr):
    d = st["delta"]
    p05 = st["p_gain"] < 0.05
    o = {"naive": d > EPS, "pd": st["reading"] == "proven gain" and cT, "rrsi": rr,
         "V1h": hier, "V1f": flat,
         "V2h_T": hier and cT, "V2h_P": hier and cP, "V2f_T": flat and cT, "V2f_P": flat and cP,
         "V5h_T": hier and p05 and cT, "V5h_P": hier and p05 and cP, "V5f_P": flat and p05 and cP}
    for f in "hf":
        for c in "TP":
            for m in MS:
                o[f"V3{f}_{c}_m{m:.2f}"] = o[f"V2{f}_{c}"] and d >= m - EPS
    return {k: bool(v) for k, v in o.items()}


def evaluate(gp, cp, kinds, seed, n_boot, rdelta):
    """All rules on one comparison; returns (with controls, controls ignored, stats).
    paired_stats is called exactly as analysis.py calls it (same seed, same n_boot)."""
    st = A.paired_stats(gp, n_boot=n_boot, seed=seed)
    hier = st["ci95"][0] > EPS
    flat = _boot_mean(_deltas(gp), n_boot, seed ^ 0x2B2B2B)[0] > EPS if st["delta"] > EPS else False
    cT = not A.controls_hold(cp)
    cP = (not product_moved(cp, kinds, n_boot, seed)) if (hier or flat) else True
    rr = A.rrsi_accept(gp, rdelta)
    return _decide(st, hier, flat, cT, cP, rr), _decide(st, hier, flat, True, True, rr), st


class Tally:
    def __init__(self):
        self.acc = defaultdict(int)
        self.n = 0
        self.bin_acc = defaultdict(lambda: defaultdict(int))
        self.bin_n = defaultdict(int)

    def add(self, dec, nd):
        self.n += 1
        b = _bin(nd)
        self.bin_n[b] += 1
        for k, v in dec.items():
            self.acc[k] += v
            self.bin_acc[k][b] += v


def control_kinds(cases):
    return {c: ("pf" if rs[0]["score_kind"] == "deterministic" else "scored")
            for c, rs in cases.items() if rs[0]["case_role"] == "control"}


def run(recs, by, n_sim=400, n_boot=1000, ks=(1, 4, 8), seed=SEED):
    rng = random.Random(seed)
    crng = random.Random(seed + 424242)  # A/A control splits: own RNG, existing draws unchanged
    elig = []
    for r in recs:
        if r["provenance"] != "raw" or not r["included"]:
            continue
        cases = by[r["experiment_id"]]
        gain, ctrl, _ = A.gain_and_controls(cases)
        gain = {t: v for t, v in gain.items() if len(v[0]) >= 2}
        if gain:
            elig.append((r, gain, ctrl, control_kinds(cases)))
    rdelta = {r["experiment_id"]: A.rrsi_delta(g, seed=seed + 101 * i) for i, (r, g, _, _) in enumerate(elig)}
    out = {"n_experiments": len(elig), "n_sim": n_sim, "n_boot": n_boot, "rules": RULES}

    # (a1) split-half A/A; gain cases exactly as analysis.py, controls split the same way (own RNG)
    a1 = Tally()
    a1_noctl = Tally()
    for r, gain, ctrl, kinds in elig:
        sims = max(20, n_sim // 4)
        for s in range(sims):
            pp = {}
            for t, (a, _) in gain.items():
                idx = list(range(len(a)))
                rng.shuffle(idx)
                h = len(a) // 2
                pp[t] = ([a[i] for i in idx[:h]], [a[i] for i in idx[h:2 * h]])
            cp = {}
            for t, (a, _) in ctrl.items():
                if len(a) < 2:
                    continue
                idx = list(range(len(a)))
                crng.shuffle(idx)
                h = len(a) // 2
                cp[t] = ([a[i] for i in idx[:h]], [a[i] for i in idx[h:2 * h]])
            sd = rng.randrange(1 << 30)
            nd = n_differing(pp)
            dec, dec0, _ = evaluate(pp, cp, kinds, sd, 300, rdelta[r["experiment_id"]])
            a1.add(dec, nd)
            a1_noctl.add(dec0, nd)

    # (b) best-of-k nulls, identical draws; controls: shared pseudo-incumbent + per-candidate
    # resample of each control's base reps (same cc that PD sees)
    bk = {k: Tally() for k in ks}
    per_exp = {k: defaultdict(list) for k in ks}
    for r, gain, ctrl, kinds in elig:
        cnt = {k: defaultdict(int) for k in ks}
        for s in range(n_sim):
            inc = {t: A._resample_arm(a, rng) for t, (a, _) in gain.items()}
            inc_c = {t: A._resample_arm(a, rng) for t, (a, _) in ctrl.items()}
            cands = []
            for j in range(max(ks)):
                cg = {t: (inc[t], A._resample_arm(a, rng)) for t, (a, _) in gain.items()}
                cc = {t: (inc_c[t], A._resample_arm(a, rng)) for t, (a, _) in ctrl.items()}
                d = _mean([_mean(b) - _mean(a) for a, b in cg.values()])
                cands.append((d, cg, cc))
            for k in ks:
                d, cg, cc = max(cands[:k], key=lambda x: x[0])
                if d > EPS:
                    dec, _, _ = evaluate(cg, cc, kinds, rng.randrange(1 << 30), n_boot, rdelta[r["experiment_id"]])
                else:
                    dec = {x: False for x in RULES}
                bk[k].add(dec, n_differing(cg))
                for x, v in dec.items():
                    cnt[k][x] += v
        for k in ks:
            for x in RULES:
                per_exp[k][x].append(cnt[k][x] / n_sim)

    # (c) power on the 28 reported proven gains, real data + replicates, identical draws
    pg = [(r, g, c, kd) for r, g, c, kd in elig if r["verdict"]["class"] == "proven gain"]
    real = defaultdict(int)
    real_bins = defaultdict(lambda: defaultdict(int))
    real_bin_n = defaultdict(int)
    rep = defaultdict(list)
    sims = max(50, n_sim // 2)
    per_exp_real = []
    for r, gain, ctrl, kinds in pg:
        dl = rdelta[r["experiment_id"]]
        dec, _, st = evaluate(gain, ctrl, kinds, SEED, N_BOOT, dl)
        nd = n_differing(gain)
        real_bin_n[_bin(nd)] += 1
        for x, v in dec.items():
            real[x] += v
            real_bins[x][_bin(nd)] += v
        per_exp_real.append({"experiment_id": r["experiment_id"], "n_differing": nd, "delta": st["delta"],
                             "ci95_hier": st["ci95"], "p_gain": st["p_gain"],
                             "accepted_by": [x for x in RULES if dec[x]]})
        c = defaultdict(int)
        for s in range(sims):
            g2 = {t: (A._resample_arm(a, rng), A._resample_arm(b, rng)) for t, (a, b) in gain.items()}
            c2 = {t: (A._resample_arm(a, rng), A._resample_arm(b, rng)) for t, (a, b) in ctrl.items()}
            d2, _, _ = evaluate(g2, c2, kinds, rng.randrange(1 << 30), n_boot // 2, dl)
            for x, v in d2.items():
                c[x] += v
        for x in RULES:
            rep[x].append(c[x] / sims)

    def boot(xs, k):
        rr = random.Random(seed + k)
        ms = sorted(_mean([rr.choice(xs) for _ in xs]) for _ in range(4000))
        return [ms[100], ms[3899]]

    res = {}
    for x in RULES:
        row = {}
        for k in ks:
            t = bk[k]
            row[f"null_k{k}"] = {"rate": t.acc[x] / t.n, "ci95_over_experiments": boot(per_exp[k][x], k),
                                 "experiments_ever_accepting": sum(1 for v in per_exp[k][x] if v > 0),
                                 "by_n_differing": {b: {"accepts": t.bin_acc[x][b], "n": t.bin_n[b],
                                                        "rate": (t.bin_acc[x][b] / t.bin_n[b]) if t.bin_n[b] else None}
                                                    for b in BINS}}
        row["aa_split_half_with_controls"] = {"rate": a1.acc[x] / a1.n, "wilson95": wilson(a1.acc[x], a1.n),
                                              "by_n_differing": {b: {"accepts": a1.bin_acc[x][b], "n": a1.bin_n[b]} for b in BINS}}
        row["aa_split_half_no_controls"] = {"rate": a1_noctl.acc[x] / a1_noctl.n, "wilson95": wilson(a1_noctl.acc[x], a1_noctl.n)}
        row["power_real"] = {"accepts": real[x], "n": len(pg), "wilson95": wilson(real[x], len(pg)),
                             "by_n_differing": {b: {"accepts": real_bins[x][b], "n": real_bin_n[b]} for b in BINS}}
        row["power_replicate_mean"] = _mean(rep[x]) if rep[x] else None
        res[x] = row
    out["by_rule"] = res
    out["power_per_experiment"] = per_exp_real
    return out


def pooled_suites(recs, by, n_boot=N_BOOT):
    """Each rule on the uniform rule's pooled suites (finding clusters vs pooled controls)."""
    stored = A.suite_tables(recs, by, n_boot=n_boot)
    suites = defaultdict(list)
    for r in recs:
        if r["included"] and r["provenance"] == "raw":
            suites[r["suite"]].append(r)
    out = {}
    for s, rs in sorted(suites.items()):
        rs.sort(key=lambda r: (r["date"] or "", r["experiment_id"]))
        last = {}
        for r in rs:
            last[r["change_id"]] = r["experiment_id"]
        fin, ctl, kinds = {}, {}, {}
        for eid in sorted(set(last.values())):
            for c, rws in by[eid].items():
                role = rws[0]["case_role"]
                p = A.exp_pairs({c: rws})
                if c not in p:
                    continue
                key = eid + "/" + c
                if role == "control":
                    ctl[key] = p[c]
                    kinds[key] = "pf" if rws[0]["score_kind"] == "deterministic" else "scored"
                elif role == "finding" and rws[0]["case_preexisting"] != "yes":
                    fin[key] = p[c]
        if not fin:
            continue
        dec, _, st = evaluate(fin, ctl, kinds, SEED, n_boot, rdelta=float("inf"))
        sp = (stored[s]["pooled"] or {}).get("finding") or {}
        out[s] = {"clusters": len(fin), "controls": len(ctl), "delta": st["delta"], "ci95": st["ci95"],
                  "p_gain": st["p_gain"], "n_differing": n_differing(fin),
                  "matches_suite_tables": bool(sp) and abs(sp["delta"] - st["delta"]) < 1e-9 and abs(sp["ci95"][0] - st["ci95"][0]) < 1e-9,
                  "accepted_by": [x for x in RULES if x != "rrsi" and dec[x]]}
    return out


if __name__ == "__main__":
    quick = "--quick" in sys.argv
    recs, by = A.load()
    n_sim, n_boot = (60, 300) if quick else (400, 1000)
    O = run(recs, by, n_sim=n_sim, n_boot=n_boot)
    O["pooled_suites"] = pooled_suites(recs, by, n_boot=2000 if quick else N_BOOT)
    path = os.path.join(HERE, "rule_variants_quick.json" if quick else "rule_variants.json")
    json.dump(O, open(path, "w"), indent=1)
    print("wrote", path)
