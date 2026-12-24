#!/usr/bin/env python3
"""Field study of pre-registered paired A/B experiments (base harness vs changed harness).

Regenerates every number in summary.md from two files in this directory:
  ab_dataset.jsonl  one record per A/B experiment (metadata, reported numbers, verdicts)
  pairs.csv         one row per (experiment, case, rep): base and branch outcome of that pair
Pure Python standard library. Usage:  python3 analysis.py [--quick] [--out summary_numbers.json]

Statistics (same method as the PD-RL repo, pdrl_loop/stats.py):
  * delta = mean over cases of (mean_rep(branch) - mean_rep(base))
  * 95% CI: hierarchical percentile bootstrap (resample cases with replacement, then reps
    within each case and arm with replacement), fixed seed
  * paired sign-flip permutation test on the (case, rep) differences, one-sided p for a gain
    and for a loss; exact up to 14 differing pairs, else 20,000 seeded Monte Carlo flips
  * reading: "proven gain" only if the CI lies above 0 AND p_gain < 0.025; "proven loss"
    only if the CI lies below 0 AND p_loss < 0.025; otherwise "not proven"
  * propose-dispose (PD) accept rule used in the false-win study: proven gain on the gain
    cases AND every control case holds (branch mean - base mean >= -0.2)
Scores are in [0, 1]: 1/0 for a deterministic pass/fail checker, or the judge-panel mean.
"""
from __future__ import annotations

import csv
import json
import math
import os
import random
import re
import statistics
import sys
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
SEED = 20261118
N_BOOT = 10000
EXACT_MAX = 14
N_PERM = 20000
EPS = 1e-9
ALPHA_SIDE = 0.025
TOL = 0.2


# ---------------------------------------------------------------- statistics
def _mean(x):
    return sum(x) / len(x)


def sign_flip(pairs, seed=SEED, n_perm=N_PERM, exact_max=EXACT_MAX):
    """pairs: {case: (base_scores, branch_scores)} paired by rep index."""
    tasks = [t for t, (a, b) in sorted(pairs.items()) if a and b]
    terms = []
    n_pairs = 0
    for t in tasks:
        a, b = pairs[t]
        m = min(len(a), len(b))
        n_pairs += m
        for i in range(m):
            d = b[i] - a[i]
            if abs(d) > EPS:
                terms.append((1.0 / (len(tasks) * m)) * d)
    obs = sum(terms)
    out = {"n_cases": len(tasks), "n_pairs": n_pairs, "n_differing": len(terms)}
    if not terms:
        return {**out, "p_gain": 1.0, "p_loss": 1.0, "method": "exact"}
    m = len(terms)
    hi = lo = 0
    if m <= exact_max:
        n = 1 << m
        for mask in range(n):
            v = sum(w if mask >> i & 1 else -w for i, w in enumerate(terms))
            hi += v >= obs - EPS
            lo += v <= obs + EPS
        return {**out, "p_gain": hi / n, "p_loss": lo / n, "method": "exact"}
    rng = random.Random(seed)
    for _ in range(n_perm):
        bits = rng.getrandbits(m)
        v = sum(w if bits >> i & 1 else -w for i, w in enumerate(terms))
        hi += v >= obs - EPS
        lo += v <= obs + EPS
    return {**out, "p_gain": (1 + hi) / (1 + n_perm), "p_loss": (1 + lo) / (1 + n_perm), "method": "monte_carlo"}


def paired_stats(pairs, n_boot=N_BOOT, seed=SEED):
    tasks = [t for t, (a, b) in sorted(pairs.items()) if a and b]
    if not tasks:
        return None
    pa = _mean([_mean(pairs[t][0]) for t in tasks])
    pb = _mean([_mean(pairs[t][1]) for t in tasks])
    rng = random.Random(seed)
    sd = []
    for _ in range(n_boot):
        tot = 0.0
        for _t in tasks:
            a, b = pairs[rng.choice(tasks)]
            tot += _mean([rng.choice(b) for _ in b]) - _mean([rng.choice(a) for _ in a])
        sd.append(tot / len(tasks))
    sd.sort()
    ci = [sd[int(0.025 * n_boot)], sd[min(n_boot - 1, int(0.975 * n_boot))]]
    perm = sign_flip(pairs, seed=seed)
    boot = "gain" if ci[0] > EPS else "loss" if ci[1] < -EPS else None
    pm = "gain" if perm["p_gain"] < ALPHA_SIDE else "loss" if perm["p_loss"] < ALPHA_SIDE else None
    reading = f"proven {boot}" if boot and boot == pm else "not proven"
    return {
        "n_cases": len(tasks), "n_pairs": perm["n_pairs"], "base": pa, "branch": pb, "delta": pb - pa,
        "ci95": ci, "p_gain": perm["p_gain"], "p_loss": perm["p_loss"], "perm_method": perm["method"],
        "n_differing": perm["n_differing"], "reading": reading,
        "ci_only_reading": "proven gain" if boot == "gain" else "proven loss" if boot == "loss" else "not proven",
    }


def controls_hold(ctrl_pairs, tol=TOL):
    moved = []
    for t, (a, b) in sorted(ctrl_pairs.items()):
        if a and b and _mean(b) - _mean(a) < -tol - EPS:
            moved.append(t)
    return moved


def pd_accept(gain_pairs, ctrl_pairs, n_boot=N_BOOT, seed=SEED):
    st = paired_stats(gain_pairs, n_boot=n_boot, seed=seed)
    if st is None:
        return False, None
    return (st["reading"] == "proven gain" and not controls_hold(ctrl_pairs)), st


def wilson(k, n, z=1.96):
    if n == 0:
        return [None, None]
    p = k / n
    den = 1 + z * z / n
    c = p + z * z / (2 * n)
    adj = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n))
    return [max(0.0, (c - adj) / den), min(1.0, (c + adj) / den)]


def quartiles(xs):
    xs = sorted(xs)
    if not xs:
        return None
    if len(xs) == 1:
        return [xs[0], xs[0], xs[0]]
    q = statistics.quantiles(xs, n=4, method="inclusive")
    return [q[0], statistics.median(xs), q[2]]


# ---------------------------------------------------------------- loading
def load():
    recs = [json.loads(l) for l in open(os.path.join(HERE, "ab_dataset.jsonl")) if l.strip()]
    rows = list(csv.DictReader(open(os.path.join(HERE, "pairs.csv"))))
    by = defaultdict(lambda: defaultdict(list))
    for r in rows:
        by[r["experiment_id"]][r["case_id"]].append(r)
    return recs, by


def fnum(x):
    return None if x in ("", None) else float(x)


def exp_pairs(cases, roles=None, col="score"):
    """{case: (base list, branch list)} for the cases whose role is in `roles`."""
    out = {}
    for c, rs in cases.items():
        if roles and rs[0]["case_role"] not in roles:
            continue
        rs = sorted(rs, key=lambda r: int(r["rep"]))
        a = [fnum(r["base_" + col]) for r in rs]
        b = [fnum(r["branch_" + col]) for r in rs]
        keep = [(x, y) for x, y in zip(a, b) if x is not None and y is not None]
        if keep:
            out[c] = ([x for x, _ in keep], [y for _, y in keep])
    return out


def gain_and_controls(cases):
    ctrl = exp_pairs(cases, {"control"})
    gain = exp_pairs(cases, {"finding"})
    basis = "finding cases"
    if not gain:
        gain = exp_pairs(cases, {"finding", "other"})
        basis = "all non-control cases (no case marked as finding)"
    return gain, ctrl, basis


# ---------------------------------------------------------------- recompute per experiment
def recompute(cases, n_boot=N_BOOT):
    gain, ctrl, basis = gain_and_controls(cases)
    allp = exp_pairs(cases)
    out = {"gain_basis": basis}
    out["gain"] = paired_stats(gain, n_boot=n_boot) if gain else None
    out["all_cases"] = paired_stats(allp, n_boot=n_boot) if allp else None
    out["controls"] = {
        "n": len(ctrl),
        "moved_down": controls_hold(ctrl),
        "per_control_delta": {t: _mean(b) - _mean(a) for t, (a, b) in sorted(ctrl.items())},
    }
    g = out["gain"]
    out["pd_rule_accept"] = bool(g and g["reading"] == "proven gain" and not out["controls"]["moved_down"])
    return out


# ---------------------------------------------------------------- false-win study
def _resample_arm(xs, rng, k=None):
    k = k or len(xs)
    return [rng.choice(xs) for _ in range(k)]


# RRSI arm (Xia et al., arXiv 2609.24972, Sec. 3.3 Eq. 5-7, App. D.3, App. E.1), adapted to
# paired per-case data. RRSI admits a candidate on score only when its evolve-set score gain over
# the incumbent exceeds a noise tolerance delta; delta is "measured, not chosen": the spread of
# repeated evaluations of the unchanged base harness, on its engineering-design domain "read off
# the first percentile of a null built by half-splitting the base evaluation's own trials".
# Adaptation (assumptions, stated in the paper):
#   * delta per experiment (RRSI: per benchmark), measured once from the experiment's REAL base
#     arm: RRSI_NULL random half-splits of each gain case's base reps (floor(k/2) reps per half),
#     statistic = RRSI's score (mean over cases of the mean over reps) of one half minus the
#     other; delta = |1st percentile| of that null. Own RNG, so the other arms' draws are unchanged.
#   * accept iff delta_S > delta (strict). RRSI's floor S' >= S* - delta is implied (one
#     comparison, S* = incumbent). Within the band RRSI admits only on cost/novelty credit; with
#     binary outcomes its coding setting puts no weight on score inside the band (w_s = 0), and our
#     data carry no structural-novelty or token terms, so a gain within the band is not accepted.
#   * the token-cost cap for gains above the band is not applied (not in the nulls; on real
#     gains it can only reject more). No controls, no significance test: RRSI's gate has neither.
RRSI_NULL = 2000
RRSI_PCT = 0.01


def rrsi_delta(gain, seed, n=RRSI_NULL, pct=RRSI_PCT):
    rr = random.Random(seed)
    vals = []
    for _ in range(n):
        tot = 0.0
        for t in sorted(gain):
            a = gain[t][0]
            idx = list(range(len(a)))
            rr.shuffle(idx)
            h = len(a) // 2
            tot += _mean([a[i] for i in idx[h:2 * h]]) - _mean([a[i] for i in idx[:h]])
        vals.append(tot / len(gain))
    vals.sort()
    return abs(vals[int(pct * n)])


def rrsi_accept(pairs, delta):
    return _mean([_mean(b) - _mean(a) for a, b in pairs.values()]) > delta + EPS


def false_win_study(recs, by, n_sim=400, n_boot=1000, ks=(1, 4, 8), seed=SEED):
    """Null comparisons built from the BASE arm only.

    (a1) split-half A/A: each case's base reps are split at random into two halves
         (floor(k/2) reps each, no rep used twice) -> pseudo base vs pseudo branch.
    (a2) resampled A/A at the experiment's own size: both pseudo-arms draw k reps per case
         with replacement from that case's base reps (assumes reps are iid within a case).
    (a3) natural nulls: the real base vs branch comparison restricted to control cases.
    (b)  k pseudo-candidates per experiment (a2 design, one shared pseudo-incumbent):
         naive = keep the best candidate if its mean beats the incumbent's on the scoring set;
         PD = the best candidate must also pass CI + permutation + controls-hold.
    (c)  power on the experiments recorded as proven gains: each rule on the real data and on
         bootstrap replicates of the real data (reps resampled within case and arm).
    """
    rng = random.Random(seed)
    elig = []
    for r in recs:
        if r["provenance"] != "raw" or not r["included"]:
            continue
        cases = by[r["experiment_id"]]
        gain, ctrl, _ = gain_and_controls(cases)
        gain = {t: v for t, v in gain.items() if len(v[0]) >= 2}
        if gain:
            elig.append((r, gain, ctrl))
    res = {"n_experiments": len(elig), "n_sim_per_experiment": n_sim, "n_boot": n_boot}
    # RRSI noise tolerance per experiment, from its real base arm (own RNG: no other draw changes)
    rdelta = {r["experiment_id"]: rrsi_delta(gain, seed=seed + 101 * i) for i, (r, gain, _) in enumerate(elig)}
    res["rrsi"] = {
        "rule": "accept iff mean_case(mean_rep(branch) - mean_rep(base)) > delta; delta = |1st percentile| "
                "of a half-split null of the experiment's own base reps (RRSI, arXiv 2609.24972, App. E.1)",
        "n_null_splits": RRSI_NULL, "percentile": RRSI_PCT,
        "delta_quartiles": quartiles(list(rdelta.values())),
        "delta_zero_experiments": sum(1 for v in rdelta.values() if v <= EPS),
    }

    # (a1) split-half
    a1 = {"naive_pos": 0, "ci_only": 0, "pd": 0, "rrsi": 0, "n": 0}
    per_exp_a1 = []
    for r, gain, ctrl in elig:
        pos = 0
        sims = max(20, n_sim // 4)
        for s in range(sims):
            pp = {}
            for t, (a, _) in gain.items():
                idx = list(range(len(a)))
                rng.shuffle(idx)
                h = len(a) // 2
                pp[t] = ([a[i] for i in idx[:h]], [a[i] for i in idx[h:2 * h]])
            st = paired_stats(pp, n_boot=300, seed=rng.randrange(1 << 30))
            a1["n"] += 1
            a1["naive_pos"] += st["delta"] > EPS
            a1["ci_only"] += st["ci_only_reading"] == "proven gain"
            a1["pd"] += st["reading"] == "proven gain"
            a1["rrsi"] += rrsi_accept(pp, rdelta[r["experiment_id"]])
            pos += st["delta"] > EPS
        per_exp_a1.append(pos / sims)
    res["a1_split_half"] = {
        "comparisons": a1["n"],
        "naive_positive_delta_rate": a1["naive_pos"] / a1["n"],
        "ci_only_accept_rate": a1["ci_only"] / a1["n"],
        "pd_accept_rate": a1["pd"] / a1["n"],
        "pd_accept_wilson95": wilson(a1["pd"], a1["n"]),
        "rrsi_accept_rate": a1["rrsi"] / a1["n"],
        "rrsi_accept_wilson95": wilson(a1["rrsi"], a1["n"]),
        "naive_rate_across_experiments_quartiles": quartiles(per_exp_a1),
    }

    # (a2)+(b) resampled nulls with k candidates
    bk = {k: {"naive": 0, "ci_only": 0, "pd": 0, "rrsi": 0, "n": 0, "per_exp_naive": [], "per_exp_pd": [], "per_exp_rrsi": []} for k in ks}
    for r, gain, ctrl in elig:
        cnt = {k: [0, 0, 0, 0] for k in ks}
        for s in range(n_sim):
            inc = {t: _resample_arm(a, rng) for t, (a, _) in gain.items()}
            inc_c = {t: _resample_arm(a, rng) for t, (a, _) in ctrl.items()}
            cands = []
            for j in range(max(ks)):
                cg = {t: (inc[t], _resample_arm(a, rng)) for t, (a, _) in gain.items()}
                cc = {t: (inc_c[t], _resample_arm(a, rng)) for t, (a, _) in ctrl.items()}
                d = _mean([_mean(b) - _mean(a) for a, b in cg.values()])
                cands.append((d, cg, cc))
            for k in ks:
                d, cg, cc = max(cands[:k], key=lambda x: x[0])
                naive = d > EPS
                ci_only = pd = False
                if naive:
                    st = paired_stats(cg, n_boot=n_boot, seed=rng.randrange(1 << 30))
                    ci_only = st["ci_only_reading"] == "proven gain"
                    pd = st["reading"] == "proven gain" and not controls_hold(cc)
                cnt[k][0] += naive
                cnt[k][1] += ci_only
                cnt[k][2] += pd
                cnt[k][3] += naive and rrsi_accept(cg, rdelta[r["experiment_id"]])
        for k in ks:
            bk[k]["n"] += n_sim
            bk[k]["naive"] += cnt[k][0]
            bk[k]["ci_only"] += cnt[k][1]
            bk[k]["pd"] += cnt[k][2]
            bk[k]["per_exp_naive"].append(cnt[k][0] / n_sim)
            bk[k]["per_exp_pd"].append(cnt[k][2] / n_sim)
            bk[k]["rrsi"] += cnt[k][3]
            bk[k]["per_exp_rrsi"].append(cnt[k][3] / n_sim)
    res["b_best_of_k_null"] = {}
    for k in ks:
        d = bk[k]
        # CI over experiments (the independent unit), by bootstrap of per-experiment rates
        def boot(xs):
            rr = random.Random(seed + k)
            ms = sorted(_mean([rr.choice(xs) for _ in xs]) for _ in range(4000))
            return [ms[100], ms[3899]]
        res["b_best_of_k_null"][str(k)] = {
            "naive_keep_best_false_win_rate": d["naive"] / d["n"],
            "naive_ci95_over_experiments": boot(d["per_exp_naive"]),
            "ci_only_false_win_rate": d["ci_only"] / d["n"],
            "pd_false_win_rate": d["pd"] / d["n"],
            "pd_ci95_over_experiments": boot(d["per_exp_pd"]),
            "experiments_where_pd_ever_accepts_noise": sum(1 for x in d["per_exp_pd"] if x > 0),
            "rrsi_false_win_rate": d["rrsi"] / d["n"],
            "rrsi_ci95_over_experiments": boot(d["per_exp_rrsi"]),
            "experiments_where_rrsi_ever_accepts_noise": sum(1 for x in d["per_exp_rrsi"] if x > 0),
        }

    # (a3) natural nulls: controls
    n_ctrl = moved_down = moved_up = proven = 0
    exps_with_ctrl = exps_ctrl_moved = 0
    for r in recs:
        if r["provenance"] != "raw" or not r["included"]:
            continue
        ctrl = exp_pairs(by[r["experiment_id"]], {"control"})
        if not ctrl:
            continue
        exps_with_ctrl += 1
        any_moved = False
        for t, (a, b) in ctrl.items():
            n_ctrl += 1
            d = _mean(b) - _mean(a)
            st = paired_stats({t: (a, b)}, n_boot=2000)
            if d < -TOL - EPS:
                moved_down += 1
                any_moved = True
            if d > TOL + EPS:
                moved_up += 1
            if st["reading"] != "not proven":
                proven += 1
        exps_ctrl_moved += any_moved
    res["a3_controls_as_nulls"] = {
        "experiments_with_controls": exps_with_ctrl, "control_case_comparisons": n_ctrl,
        "control_delta_below_minus_0.2": moved_down, "control_delta_above_plus_0.2": moved_up,
        "single_control_reads_proven_gain_or_loss": proven,
        "experiments_with_a_control_down": exps_ctrl_moved,
        "rate_control_down": (moved_down / n_ctrl) if n_ctrl else None,
        "rate_control_down_wilson95": wilson(moved_down, n_ctrl),
    }

    # (c) power on reported proven gains
    pg = [(r, g, c) for r, g, c in elig if r["verdict"]["class"] == "proven gain"]
    real_naive = real_pd = real_ci = real_rrsi = lt6 = 0
    rep_naive, rep_pd, rep_rrsi = [], [], []
    sims = max(50, n_sim // 2)
    for r, gain, ctrl in pg:
        ok, st = pd_accept(gain, ctrl)
        real_naive += st["delta"] > EPS
        real_ci += st["ci_only_reading"] == "proven gain" and not controls_hold(ctrl)
        real_pd += ok
        dl = rdelta[r["experiment_id"]]
        real_rrsi += rrsi_accept(gain, dl)
        lt6 += sign_flip(gain)["n_differing"] < 6
        cn = cp = cr = 0
        for s in range(sims):
            g2 = {t: (_resample_arm(a, rng), _resample_arm(b, rng)) for t, (a, b) in gain.items()}
            c2 = {t: (_resample_arm(a, rng), _resample_arm(b, rng)) for t, (a, b) in ctrl.items()}
            st2 = paired_stats(g2, n_boot=n_boot // 2, seed=rng.randrange(1 << 30))
            cn += st2["delta"] > EPS
            cp += st2["reading"] == "proven gain" and not controls_hold(c2)
            cr += rrsi_accept(g2, dl)
        rep_naive.append(cn / sims)
        rep_pd.append(cp / sims)
        rep_rrsi.append(cr / sims)
    n = len(pg)
    res["c_power_on_reported_proven_gains"] = {
        "n_experiments": n,
        "naive_accepts_real_data": real_naive, "naive_wilson95": wilson(real_naive, n),
        "ci_plus_controls_accepts_real_data": real_ci, "ci_plus_controls_wilson95": wilson(real_ci, n),
        "pd_accepts_real_data": real_pd, "pd_wilson95": wilson(real_pd, n),
        "replicate_naive_accept_rate_mean": _mean(rep_naive) if rep_naive else None,
        "replicate_pd_accept_rate_mean": _mean(rep_pd) if rep_pd else None,
        "replicate_pd_accept_rate_quartiles": quartiles(rep_pd),
        "rrsi_accepts_real_data": real_rrsi, "rrsi_wilson95": wilson(real_rrsi, n),
        "replicate_rrsi_accept_rate_mean": _mean(rep_rrsi) if rep_rrsi else None,
        "experiments_lt6_differing_pairs": lt6,
    }
    return res


# ---------------------------------------------------------------- benchmark suites
def suite_tables(recs, by, n_boot=N_BOOT):
    """One row per experiment and one pooled row per suite and case class.

    Pooling rule: only the LAST included raw experiment of each change (change_id) enters the
    pool, so a re-run of the same change never counts twice; each (experiment, case) is one
    cluster; delta = mean over clusters; CI = the same hierarchical bootstrap with clusters
    in place of cases. Runs are never shared between two experiments (duplicates and
    re-scored copies of the same runs are excluded when the dataset is built).
    """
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
        final = set(last.values())
        rows = []
        pools = {"finding": {}, "control": {}, "preexisting": {}}
        cost = 0.0
        ctrl_moved = ctrl_n = 0
        case_ids = {"finding": set(), "control": set(), "preexisting": set()}
        reps = []
        for r in rs:
            cases = by[r["experiment_id"]]
            rc = r["recomputed"]
            rows.append({
                "experiment_id": r["experiment_id"], "change_id": r["change_id"], "final_round": r["experiment_id"] in final,
                "n_cases": r["design"]["n_cases"], "reps": r["design"]["reps_per_arm"],
                "gain": rc.get("gain"), "controls_n": rc["controls"]["n"], "controls_moved_down": len(rc["controls"]["moved_down"]),
                "cost_usd": r["cost_usd"].get("agents_recorded"), "verdict": r["verdict"]["class"],
            })
            if r["experiment_id"] not in final:
                continue
            cost += (r["cost_usd"].get("agents_recorded") or 0) + (r["cost_usd"].get("judges_recorded") or 0)
            reps.append(r["design"]["reps_per_arm"])
            for c, rws in cases.items():
                role = rws[0]["case_role"]
                cls = "control" if role == "control" else ("preexisting" if rws[0]["case_preexisting"] == "yes" else "finding" if role == "finding" else None)
                if cls is None:
                    continue
                p = exp_pairs({c: rws})
                if c in p:
                    pools[cls][r["experiment_id"] + "/" + c] = p[c]
                    case_ids[cls].add(c)
            ctrl_n += rc["controls"]["n"]
            ctrl_moved += len(rc["controls"]["moved_down"])
        pooled = {}
        for cls, pp in pools.items():
            pooled[cls] = None
            if pp:
                st = paired_stats(pp, n_boot=n_boot)
                st["distinct_cases"] = len(case_ids[cls])
                st["clusters"] = len(pp)
                pooled[cls] = st
        out[s] = {"experiments": rows, "n_changes": len(final), "pooled": pooled, "cost_usd_final_rounds": cost,
                  "controls_n": ctrl_n, "controls_moved_down": ctrl_moved, "reps": sorted(set(x for x in reps if x))}
    return out


def heldout_plan(recs, by, reps=5):
    """Clean held-out re-run: original harness commit vs current harness, every distinct case
    of the suite, `reps` reps per arm. Cost from the recorded per-run costs of that suite."""
    per = defaultdict(lambda: {"cases": set(), "costs": []})
    for r in recs:
        if not (r["included"] and r["provenance"] == "raw"):
            continue
        for c, rws in by[r["experiment_id"]].items():
            per[r["suite"]]["cases"].add(c)
            for x in rws:
                for col in ("base_cost_usd", "branch_cost_usd"):
                    v = fnum(x[col])
                    if v is not None:
                        per[r["suite"]]["costs"].append(v)
    out = {}
    for s, d in sorted(per.items()):
        n = len(d["cases"])
        med = statistics.median(d["costs"]) if d["costs"] else None
        mean = _mean(d["costs"]) if d["costs"] else None
        runs = n * reps * 2
        out[s] = {"distinct_cases": n, "reps_per_arm": reps, "runs": runs, "median_cost_per_run": med,
                  "mean_cost_per_run": mean, "est_agent_cost_usd": (runs * mean) if mean else None}
    return out


# ---------------------------------------------------------------- main summary numbers
def summarise(recs, by, quick=False):
    S = {}
    flow = Counter()
    for r in recs:
        flow[("included" if r["included"] else "excluded: " + r["exclusion_reason"])] += 1
    S["flow"] = dict(flow)
    S["candidates"] = len(recs)
    inc = [r for r in recs if r["included"]]
    S["included"] = len(inc)
    S["by_provenance"] = dict(Counter(r["provenance"] for r in inc))
    S["by_verdict"] = dict(Counter(r["verdict"]["class"] for r in inc))
    S["by_verdict_and_provenance"] = {f"{k[0]} | {k[1]}": v for k, v in Counter((r["verdict"]["class"], r["provenance"]) for r in inc).items()}
    S["changes"] = len({r["change_id"] for r in inc})
    last = {}
    for r in sorted(inc, key=lambda r: (r["date"] or "", r["experiment_id"])):
        last[r["change_id"]] = r
    S["final_round_verdicts"] = dict(Counter(r["verdict"]["class"] for r in last.values()))
    S["final_round_outcomes"] = dict(Counter(r["outcome"] or "unknown" for r in last.values()))
    S["prereg"] = dict(Counter(str(r["prereg"]["present"]) + " / predates run: " + str(r["prereg"]["predates_run"]) for r in inc))
    S["by_role"] = {k: dict(v) for k, v in _cross(inc, "agent_role").items()}
    S["by_change_type"] = {k: dict(v) for k, v in _cross(inc, "change_type").items()}
    S["by_checker"] = {k: dict(v) for k, v in _cross(inc, "checker_type").items()}
    S["judge_calibration"] = dict(Counter(r["judge_calibration"] or "not stated" for r in inc))
    # effect sizes among proven gains
    def eff(r):
        """Effect on the 0-1 score scale: the recomputed gain (raw), else branch - base when both reported values
        are on the 0-1 scale, else the reported delta when its unit is a 0-1 judge score or a pass rate. Deltas in
        other units (points of a count, characters, calls per run) are not comparable and are left out."""
        g = (r.get("recomputed") or {}).get("gain")
        if r["provenance"] == "raw" and g:
            return g["delta"]
        rp = r["reported"] or {}
        b, c = rp.get("base"), rp.get("branch")
        if b is not None and c is not None and 0 <= b <= 1 and 0 <= c <= 1:
            return c - b
        if rp.get("delta") is not None and re.match(r"(judge (score 0-1|panel)|pass rate)", rp.get("unit") or ""):
            return rp["delta"]
        return None
    pg = [r for r in inc if r["verdict"]["class"] == "proven gain"]
    _eff = [e for e in map(eff, pg) if e is not None]
    S["proven_gain_effect_quartiles_all"] = quartiles(_eff)
    S["proven_gain_effect_n_all"] = len(_eff)
    S["proven_gain_effect_quartiles_raw_recomputed"] = quartiles(
        [r["recomputed"]["gain"]["delta"] for r in pg if r["provenance"] == "raw" and r["recomputed"].get("gain")])
    S["proven_gain_n"] = len(pg)
    # of the reported proven gains with raw data, how many does the uniform rule confirm
    raw_pg = [r for r in pg if r["provenance"] == "raw"]
    S["reported_proven_gain_raw_n"] = len(raw_pg)
    S["reported_proven_gain_confirmed_by_uniform_rule"] = sum(1 for r in raw_pg if r["recomputed"]["pd_rule_accept"])
    S["uniform_rule_reading_by_reported_verdict"] = {
        f"{k[0]} -> {k[1]}": v for k, v in Counter(
            (r["verdict"]["class"], "accept" if r["recomputed"]["pd_rule_accept"] else (r["recomputed"]["gain"] or {}).get("reading", "n/a"))
            for r in inc if r["provenance"] == "raw").items()}
    # cost
    def tot(r):
        c = r["cost_usd"]
        a = c.get("agents_recorded") if c.get("agents_recorded") is not None else c.get("agents_reported")
        j = c.get("judges_recorded") if c.get("judges_recorded") is not None else c.get("judges_reported")
        if a is not None and j is not None:
            return a + j
        if c.get("total_reported") is not None:
            return c["total_reported"]
        if a is None and j is None:
            return None
        return (a or 0) + (j or 0)

    def partial(r):
        c = r["cost_usd"]
        a = c.get("agents_recorded") if c.get("agents_recorded") is not None else c.get("agents_reported")
        j = c.get("judges_recorded") if c.get("judges_recorded") is not None else c.get("judges_reported")
        return (a is None) != (j is None) and c.get("total_reported") is None
    costs = [t for t in map(tot, inc) if t is not None]
    S["cost_partial_n"] = sum(1 for r in inc if partial(r))
    S["cost_per_experiment_quartiles_usd"] = quartiles(costs)
    S["cost_total_usd"] = sum(costs)
    S["cost_known_n"] = len(costs)
    # controls
    wc = [r for r in inc if (r["controls"]["n"] or 0) > 0]
    moved = [r for r in wc if r["controls"]["any_moved"]]
    S["controls"] = {
        "experiments_with_controls": len(wc), "experiments_without_controls": len(inc) - len(wc),
        "experiments_where_a_control_moved": len(moved),
        "moved_then_verdict": dict(Counter(r["verdict"]["class"] for r in moved)),
        "moved_then_outcome": dict(Counter(r["outcome"] or "unknown" for r in moved)),
        "moved_ids": [r["experiment_id"] for r in moved],
    }
    S["amendments"] = {"experiments_with_amendments": sum(1 for r in inc if r["amendments"]["count"]),
                       "total": sum(r["amendments"]["count"] or 0 for r in inc)}
    # reported vs recomputed
    dis = []
    agree = n_cmp = 0
    for r in inc:
        if r["provenance"] != "raw":
            continue
        cmpd = r.get("reported_vs_recomputed")
        if not cmpd or cmpd.get("abs_diff") is None:
            continue
        n_cmp += 1
        if cmpd["abs_diff"] <= 0.02:
            agree += 1
        else:
            dis.append((r["experiment_id"], cmpd))
    S["reported_vs_recomputed"] = {"compared": n_cmp, "agree_within_0.02": agree,
                                   "disagreements": sorted(dis, key=lambda x: -x[1]["abs_diff"])}
    S["suites"] = suite_tables(recs, by, n_boot=2000 if quick else N_BOOT)
    S["heldout_plan"] = heldout_plan(recs, by)
    S["false_win"] = false_win_study(recs, by, n_sim=60 if quick else 400, n_boot=300 if quick else 1000)
    return S


def _cross(inc, key):
    out = defaultdict(Counter)
    for r in inc:
        out[r.get(key) or "unknown"][r["verdict"]["class"]] += 1
        out[r.get(key) or "unknown"]["_n"] += 1
    return out


def verify_recomputed(recs, by, n_boot=N_BOOT):
    """Recompute every raw experiment from pairs.csv and compare with the stored numbers."""
    bad = []
    for r in recs:
        if r["provenance"] != "raw" or not r["included"]:
            continue
        rc = recompute(by[r["experiment_id"]], n_boot=n_boot)
        a, b = rc.get("gain"), r["recomputed"].get("gain")
        if (a is None) != (b is None) or (a and (abs(a["delta"] - b["delta"]) > 1e-9 or abs(a["ci95"][0] - b["ci95"][0]) > 1e-9)):
            bad.append(r["experiment_id"])
    return bad


if __name__ == "__main__":
    quick = "--quick" in sys.argv
    recs, by = load()
    bad = verify_recomputed(recs, by)
    S = summarise(recs, by, quick=quick)
    S["stored_recomputed_numbers_reproduce"] = not bad
    S["stored_recomputed_mismatch_ids"] = bad
    out = os.path.join(HERE, "summary_numbers.json")
    if "--out" in sys.argv:
        out = sys.argv[sys.argv.index("--out") + 1]
    json.dump(S, open(out, "w"), indent=1, default=str)
    if not quick:
        from render_summary import render
        open(os.path.join(HERE, "summary.md"), "w").write(render(json.loads(json.dumps(S, default=str)), recs))
    print(json.dumps({k: v for k, v in S.items() if k not in ("suites", "heldout_plan", "false_win", "reported_vs_recomputed")}, indent=1, default=str))
    print("wrote", out)
