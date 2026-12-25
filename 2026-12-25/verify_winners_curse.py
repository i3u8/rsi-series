#!/usr/bin/env python3
"""Independent CPU reproduction of the winner's-curse acceptance gates.

Reference: Darzi & Demir, "The Winner's Curse in Recursive Self-Improvement",
arXiv:2612.35155 (2026-12-21). No official code was released, so this script
re-implements the four acceptance rules from the paper's definitions and
checks them on the paper's independent Gaussian score model, on a 15-step
self-evolution simulation with binary pass/fail outcomes, and on a
sensitivity test with a shared evaluation shortcut.

Usage: python3 verify_winners_curse.py [--trials N]
Requires: Python 3.9+, numpy. No network, no API calls.
"""
import argparse
import json
import math
import sys

import numpy as np

SEED = 20261225
GOOD_SHARE = 0.25
BAD_MEAN = -0.03
KS = (2, 4, 8, 16)
M = 64            # validation tasks per step (paper default)
SIGMA = 1.0       # per-task paired-gain noise scale in the Gaussian model
RULES = ("greedy", "split", "cf_argmax", "cf_consensus")
LABEL = {
    "greedy": "Pooled Greedy",
    "split": "Single-Split Holdout",
    "cf_argmax": "Double-CF Argmax",
    "cf_consensus": "Double-CF Consensus",
}


# ---------------------------------------------------------------- rules
def argmax_rand(scores, rng):
    """Row-wise argmax with ties broken by an independent uniform permutation."""
    jitter = rng.random(scores.shape) * 1e-12
    return np.argmax(scores + jitter, axis=1)


def apply_rules(A, B, tau, rng):
    """A, B: half-sample empirical gains, shape (n, K).

    Returns, per rule, the pre-gate confirmation statistic S, the target true
    gain index/indices, and the committed index (0 = keep parent).
    Indices returned for winners are 0-based candidate indices; commits are
    1-based with 0 meaning the parent is kept.
    """
    n, K = A.shape
    pooled = 0.5 * (A + B)
    out = {}

    kG = argmax_rand(pooled, rng)
    SG = pooled[np.arange(n), kG]
    out["greedy"] = dict(S=SG, win=(kG,), commit=np.where(SG >= tau, kG + 1, 0))

    kA = argmax_rand(A, rng)
    SA = B[np.arange(n), kA]
    out["split"] = dict(S=SA, win=(kA,), commit=np.where(SA >= tau, kA + 1, 0))

    kB = argmax_rand(B, rng)
    SB = A[np.arange(n), kB]
    SCF = 0.5 * (SA + SB)
    pick_A = SA >= SB  # ties favour kA
    kCF = np.where(pick_A, kA, kB)
    ok_arg = (SCF >= tau) & (np.minimum(SA, SB) >= 0)
    ok_con = (kA == kB) & (SCF >= tau)
    out["cf_argmax"] = dict(S=SCF, win=(kA, kB), commit=np.where(ok_arg, kCF + 1, 0))
    out["cf_consensus"] = dict(S=SCF, win=(kA, kB), commit=np.where(ok_con, kA + 1, 0))
    return out


def target_gain(res, delta_true):
    """delta_true: (n, K) true gains. Target per Definition 3."""
    n = delta_true.shape[0]
    wins = res["win"]
    if len(wins) == 1:
        return delta_true[np.arange(n), wins[0]]
    return 0.5 * (delta_true[np.arange(n), wins[0]] + delta_true[np.arange(n), wins[1]])


def committed_true_gain(commit, delta_true):
    n = delta_true.shape[0]
    g = np.zeros(n)
    idx = commit > 0
    g[idx] = delta_true[np.arange(n)[idx], commit[idx] - 1]
    return g


# ---------------------------------------------------- exact Gaussian values
def expected_max_std_normal(K, grid=2_000_001, lo=-12.0, hi=12.0):
    """c_K = E[max of K i.i.d. N(0,1)] by numerical integration."""
    x = np.linspace(lo, hi, grid)
    phi = np.exp(-0.5 * x * x) / math.sqrt(2 * math.pi)
    # normal CDF via erf
    Phi = 0.5 * (1 + np.vectorize(math.erf)(x / math.sqrt(2)))
    dens = K * phi * Phi ** (K - 1)
    return float(np.trapezoid(x * dens, x))


# ---------------------------------------------------- part 1: Gaussian model
def gaussian_half_scores(rng, n, delta):
    sH = SIGMA * math.sqrt(2.0 / M)
    A = delta + rng.normal(0, sH, size=(n, len(delta)))
    B = delta + rng.normal(0, sH, size=(n, len(delta)))
    return A, B


def part1(rng, n_null, n_mixed):
    print("=" * 78)
    print("PART 1  Independent Gaussian score model (m = %d, sigma = %.1f)" % (M, SIGMA))
    print("=" * 78)
    rows = []
    print("\n[1a] Global null: every candidate has true gain 0. Pre-gate statistics.")
    print("%3s | %-22s | %10s %10s | %10s | %10s" % ("K", "rule", "bias", "exact", "MSE", "MSE/split"))
    for K in KS:
        delta = np.zeros(K)
        A, B = gaussian_half_scores(rng, n_null, delta)
        res = apply_rules(A, B, tau=0.0, rng=rng)
        cK = expected_max_std_normal(K)
        exact_bias = SIGMA * cK / math.sqrt(M)
        mse_split = float(np.mean(res["split"]["S"] ** 2))
        for r in RULES:
            S = res[r]["S"]
            bias = float(np.mean(S))
            mse = float(np.mean(S ** 2))
            ex = exact_bias if r == "greedy" else 0.0
            se = float(np.std(S) / math.sqrt(n_null))
            print("%3d | %-22s | %+10.5f %10s | %10.6f | %10.3f   (bias s.e. %.5f)" % (
                K, LABEL[r], bias, "%+.5f" % ex, mse, mse / mse_split, se))
            rows.append(dict(part="null", K=K, rule=r, bias=bias, exact_bias=ex, mse=mse,
                             mse_ratio_split=mse / mse_split))
        # theory: Var(S_split) = 2 sigma^2 / m ; Var(S_greedy) = sigma^2/m * Var(max)
        print("      theory: MSE_split = 2 sigma^2/m = %.6f ; c_%d = %.4f" % (2 * SIGMA ** 2 / M, K, cK))

    print("\n[1b] Mixed pool: true gains ~ N(0, 0.03^2), fresh pool each trial; tau = 1/m = %.5f" % (1 / M))
    print("%3s | %-22s | %10s | %10s | %10s | %8s | %8s" % (
        "K", "rule", "conf.bias", "conf.MSE", "MSE/split", "keep-prec", "commit%"))
    for K in KS:
        delta = rng.normal(0, 0.03, size=(n_mixed, K))
        sH = SIGMA * math.sqrt(2.0 / M)
        A = delta + rng.normal(0, sH, size=(n_mixed, K))
        B = delta + rng.normal(0, sH, size=(n_mixed, K))
        res = apply_rules(A, B, tau=1 / M, rng=rng)
        errs = {}
        for r in RULES:
            tgt = target_gain(res[r], delta)
            errs[r] = res[r]["S"] - tgt
        mse_split = float(np.mean(errs["split"] ** 2))
        for r in RULES:
            e = errs[r]
            commit = res[r]["commit"]
            g = committed_true_gain(commit, delta)
            committed = commit > 0
            kp = float(np.mean(g[committed] > 0)) if committed.any() else float("nan")
            mse = float(np.mean(e ** 2))
            print("%3d | %-22s | %+10.5f | %10.6f | %10.3f | %8.1f%% | %7.1f%%" % (
                K, LABEL[r], float(np.mean(e)), mse, mse / mse_split, 100 * kp, 100 * committed.mean()))
            rows.append(dict(part="mixed", K=K, rule=r, bias=float(np.mean(e)), mse=mse,
                             mse_ratio_split=mse / mse_split, keep_precision=kp,
                             commit_rate=float(committed.mean())))
    return rows


# ------------------------------------------- part 2: 15-step binary evolution
def paired_diffs(rng, runs, K, p_parent, delta, m, bonus=None):
    """Binary pass/fail outcomes drawn independently for the parent and each candidate.

    Parent passes a task with probability p_parent; candidate k passes with
    probability p_parent + delta_k (+ bonus_k on validation only). Independent
    draws mean a truly harmful candidate can still look better on a finite batch,
    which is the noise the winner's curse feeds on.
    Returns d = y_candidate - y_parent in {-1, 0, +1}, shape (runs, K, m).
    """
    p = p_parent[:, None]
    pc = p + (delta if bonus is None else delta + bonus)
    pc = np.clip(pc, 0.001, 0.999)
    y_parent = rng.random((runs, 1, m)) < p_parent[:, None, None]
    y_cand = rng.random((runs, K, m)) < pc[:, :, None]
    return y_cand.astype(np.int8) - y_parent.astype(np.int8)


def draw_pool(rng, runs, K):
    """Sparse improvements: 15% of candidates are genuine improvements
    N(+0.02, 0.01^2); the rest are neutral or harmful N(BAD_MEAN, 0.015^2)."""
    good = rng.random((runs, K)) < GOOD_SHARE
    return np.where(good, rng.normal(0.02, 0.01, size=(runs, K)), rng.normal(BAD_MEAN, 0.015, size=(runs, K)))


def evolve(rng, runs=4000, steps=15, K=8, shortcut_share=0.0, shortcut_strength=0.0,
           tau=1 / M, m=M, record_bias=True):
    p = np.full(runs, 0.50)
    p0 = p.copy()
    stats = {r: dict(commits=0, harmful=0, beneficial=0, abstain=0, bias_sum=0.0, bias_n=0,
                     shortcut_commits=0) for r in RULES}
    traj = {r: p.copy() for r in RULES}
    # each rule runs its own trajectory (its parent differs after the first commit)
    for r in RULES:
        p = np.full(runs, 0.50)
        for t in range(steps):
            # candidate pool: true gains centred slightly below zero, spread 0.03
            delta = draw_pool(rng, runs, K)
            is_short = np.zeros((runs, K), dtype=bool)
            if shortcut_share > 0:
                is_short = rng.random((runs, K)) < shortcut_share
                # shortcut candidates are truly harmful on held-out tasks
                delta = np.where(is_short, -np.abs(rng.normal(0.01, 0.01, size=(runs, K))), delta)
            bonus = np.where(is_short, shortcut_strength, 0.0)
            d = paired_diffs(rng, runs, K, p, delta, m, bonus)
            half = m // 2
            A = d[:, :, :half].mean(axis=2)
            B = d[:, :, half:].mean(axis=2)
            res = apply_rules(A, B, tau=tau, rng=rng)[r]
            commit = res["commit"]
            g = committed_true_gain(commit, delta)
            committed = commit > 0
            stats[r]["commits"] += int(committed.sum())
            stats[r]["harmful"] += int((committed & (g < 0)).sum())
            stats[r]["beneficial"] += int((committed & (g > 0)).sum())
            stats[r]["abstain"] += int((~committed).sum())
            if shortcut_share > 0:
                sc = np.zeros(runs, dtype=bool)
                idx = committed
                sc[idx] = is_short[np.arange(runs)[idx], commit[idx] - 1]
                stats[r]["shortcut_commits"] += int(sc.sum())
            if record_bias:
                tgt = target_gain(res, delta)
                stats[r]["bias_sum"] += float(np.sum(res["S"] - tgt))
                stats[r]["bias_n"] += runs
            p = np.clip(p + g, 0.001, 0.999)
        traj[r] = p.copy()
    out = {}
    for r in RULES:
        s = stats[r]
        out[r] = dict(
            heldout_gain_pp=100 * float(np.mean(traj[r] - p0)),
            heldout_se_pp=100 * float(np.std(traj[r] - p0) / math.sqrt(runs)),
            harmful_commit_rate=s["harmful"] / max(s["commits"], 1),
            commits_per_run=s["commits"] / runs,
            abstention_rate=s["abstain"] / (runs * steps),
            shortcut_commit_share=(s["shortcut_commits"] / max(s["commits"], 1)) if shortcut_share > 0 else None,
            confirmation_bias_pp=100 * s["bias_sum"] / max(s["bias_n"], 1),
        )
    return out


def print_evolve(out, title, shortcut=False):
    print("\n" + title)
    hdr = "%-22s | %14s | %10s | %9s | %9s | %10s" % (
        "rule", "held-out gain", "harmful%", "commits", "abstain%", "conf.bias")
    if shortcut:
        hdr += " | %10s" % "shortcut%"
    print(hdr)
    for r in RULES:
        o = out[r]
        line = "%-22s | %+8.2f ± %.2f pp | %9.1f%% | %9.2f | %8.1f%% | %+8.2f pp" % (
            LABEL[r], o["heldout_gain_pp"], o["heldout_se_pp"], 100 * o["harmful_commit_rate"],
            o["commits_per_run"], 100 * o["abstention_rate"], o["confirmation_bias_pp"])
        if shortcut:
            line += " | %9.1f%%" % (100 * o["shortcut_commit_share"])
        print(line)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--trials", type=int, default=200_000)
    ap.add_argument("--runs", type=int, default=4000)
    ap.add_argument("--json", default="results.json")
    args = ap.parse_args()
    rng = np.random.default_rng(SEED)
    print("verify_winners_curse.py  seed=%d  numpy=%s  python=%s" % (SEED, np.__version__, sys.version.split()[0]))
    print("Independent re-implementation; arXiv:2612.35155 released no official code.")
    results = {"seed": SEED}

    results["part1"] = part1(rng, args.trials, args.trials)

    print("\n" + "=" * 78)
    print("PART 2  15-step self-evolution, binary pass/fail, m = %d, tau = 1/m" % M)
    print("        candidate pool: 25% genuine improvements N(+0.02, 0.01), 75% neutral/harmful N(-0.03, 0.015); parent starts at 50% solve rate")
    print("        %d independent runs per rule" % args.runs)
    print("=" * 78)
    results["part2"] = {}
    for K in KS:
        out = evolve(rng, runs=args.runs, K=K)
        print_evolve(out, "[2] K = %d" % K)
        results["part2"][str(K)] = out

    print("\n" + "=" * 78)
    print("PART 3  Sensitivity: shared evaluation shortcut")
    print("        25% of candidates exploit a shortcut visible on BOTH validation halves")
    print("        (+0.15 validation pass probability) but truly harmful on held-out tasks")
    print("=" * 78)
    results["part3"] = {}
    for K in (8, 16):
        clean = evolve(rng, runs=args.runs, K=K)
        dirty = evolve(rng, runs=args.runs, K=K, shortcut_share=0.25, shortcut_strength=0.15)
        print_evolve(clean, "[3] K = %d, no shortcut (reference)" % K)
        print_evolve(dirty, "[3] K = %d, shared shortcut" % K, shortcut=True)
        results["part3"][str(K)] = dict(clean=clean, shortcut=dirty)

    with open(args.json, "w") as f:
        json.dump(results, f, indent=1)
    print("\nSaved", args.json)


if __name__ == "__main__":
    main()
