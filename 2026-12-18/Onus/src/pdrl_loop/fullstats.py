"""Full-method acceptance statistics (config ``full_method``; the pinned configs never reach
this module, so their rule ``stats.decide`` is unchanged).

Two things differ from ``stats.decide``:

* **Clusters.** The check set of a full-method A/B is made of synthesized variants of the
  candidate's confirmed finding(s). Variants of one finding are correlated (one author, one
  failure shape), so they are never counted as independent samples: every check task carries
  a cluster (its finding, or for a benchmark task itself), the statistic is the mean over
  clusters of the mean over that cluster's tasks of the per-task pass-rate difference, the
  bootstrap resamples clusters, then tasks within a cluster, then runs within task and arm,
  and the sign-flip test weights each pair by 1 / (clusters x tasks in its cluster x reps).
  The report's ``effective_n`` is the number of clusters.
* **Negative controls (paper rule).** No non-inferiority margin. A pass/fail control is MOVED
  when any rep that passed on the incumbent (arm A) fails on the candidate (arm B), paired by
  rep. A scored control is MOVED when the 95% interval of its paired score delta excludes 0
  or |delta| > 2 x its base SD (the SD of its qualification runs). Every control must be HELD.
"""

from __future__ import annotations

import math
import random

from pdrl_loop.stats import EPS, EXACT_MAX, N_PERM

RULE_ID = "pdrl-full-dispose-v1"


def _mean(x):
    return sum(x) / len(x)


def _cluster_map(tasks: list[str], clusters: dict | None) -> dict[str, list[str]]:
    out: dict[str, list[str]] = {}
    for t in tasks:
        out.setdefault(str((clusters or {}).get(t, t)), []).append(t)
    return out


def clustered_bootstrap_lb(
    pairs: dict[str, tuple[list[int], list[int]]],
    clusters: dict | None,
    *,
    alpha: float,
    n_boot: int,
    seed: int,
) -> dict:
    """One-sided (1 - alpha) lower bound of mean_cluster(mean_task(pass_B - pass_A)) from a
    three-level bootstrap: clusters, tasks within cluster, runs within task and arm."""
    tasks = [t for t, (a, b) in sorted(pairs.items()) if a and b]
    if not tasks:
        return {"point": None, "lower_bound": None, "n_tasks": 0, "n_clusters": 0,
                "effective_n": 0, "note": "no paired task"}
    cm = _cluster_map(tasks, clusters)
    keys = sorted(cm)

    def delta(t, a, b):
        return _mean(b) - _mean(a)

    point = _mean([_mean([delta(t, *pairs[t]) for t in cm[k]]) for k in keys])
    rng = random.Random(seed)
    stats = []
    for _ in range(n_boot):
        tot = 0.0
        for _c in keys:
            k = rng.choice(keys)
            ts = [rng.choice(cm[k]) for _ in cm[k]]
            sub = 0.0
            for t in ts:
                a, b = pairs[t]
                sub += _mean([rng.choice(b) for _ in b]) - _mean([rng.choice(a) for _ in a])
            tot += sub / len(ts)
        stats.append(tot / len(keys))
    stats.sort()
    idx = max(0, min(len(stats) - 1, int(math.floor(alpha * len(stats)))))
    return {
        "point": point,
        "lower_bound": stats[idx],
        "n_tasks": len(tasks),
        "n_clusters": len(keys),
        "effective_n": len(keys),
        "clusters": {k: cm[k] for k in keys},
        "n_runs_a": sum(len(pairs[t][0]) for t in tasks),
        "n_runs_b": sum(len(pairs[t][1]) for t in tasks),
    }


def clustered_sign_flip(
    pairs: dict[str, tuple[list[int], list[int]]],
    clusters: dict | None,
    *,
    seed: int,
    n_perm: int = N_PERM,
    exact_max: int = EXACT_MAX,
) -> dict:
    """Paired sign-flip test of the clustered statistic: under the null the arm labels are
    exchangeable within each (task, rep) pair, so each pair's difference flips sign; a pair's
    weight is 1 / (clusters x tasks in its cluster x reps of its task). With every task its
    own cluster this is ``stats.sign_flip_test`` exactly."""
    tasks = [t for t, (a, b) in sorted(pairs.items()) if a and b]
    cm = _cluster_map(tasks, clusters)
    n_c = len(cm)
    terms: list[tuple[float, int]] = []
    n_pairs = 0
    for k in sorted(cm):
        for t in cm[k]:
            a, b = pairs[t]
            m = min(len(a), len(b))
            n_pairs += m
            for i in range(m):
                d = int(b[i]) - int(a[i])
                if d:
                    terms.append((1.0 / (n_c * len(cm[k]) * m), d))
    obs = sum(w * d for w, d in terms)
    out = {"test": "paired sign-flip permutation, cluster-weighted", "statistic": obs,
           "n_tasks": len(tasks), "n_clusters": n_c, "n_pairs": n_pairs,
           "n_differing": len(terms)}
    if not terms:
        return {**out, "p_gain": 1.0, "p_loss": 1.0, "method": "exact", "n_perm": 1}
    m = len(terms)
    hi = lo = 0
    if m <= exact_max:
        n = 1 << m
        for mask in range(n):
            v = sum(w * d if mask >> i & 1 else -w * d for i, (w, d) in enumerate(terms))
            hi += v >= obs - EPS
            lo += v <= obs + EPS
        return {**out, "p_gain": hi / n, "p_loss": lo / n, "method": "exact", "n_perm": n}
    rng = random.Random(seed)
    for _ in range(n_perm):
        bits = rng.getrandbits(m)
        v = sum(w * d if bits >> i & 1 else -w * d for i, (w, d) in enumerate(terms))
        hi += v >= obs - EPS
        lo += v <= obs + EPS
    return {**out, "p_gain": (1 + hi) / (1 + n_perm), "p_loss": (1 + lo) / (1 + n_perm),
            "method": "monte_carlo", "n_perm": n_perm, "seed": seed}


def sd(xs: list[float]) -> float:
    """Sample SD (n - 1); 0 for fewer than 2 values."""
    if len(xs) < 2:
        return 0.0
    m = _mean(xs)
    return math.sqrt(sum((x - m) ** 2 for x in xs) / (len(xs) - 1))


def control_verdict(
    kind: str,
    a: list[int],
    b: list[int],
    *,
    a_scores: list[float] | None = None,
    b_scores: list[float] | None = None,
    base_sd: float | None = None,
    n_boot: int = 2000,
    seed: int = 0,
) -> dict:
    """HELD or MOVED for one control (module docstring). ``a`` / ``b``: pass bits paired by
    rep; scores for a scored control."""
    if not a or not b:
        return {"verdict": "MOVED", "kind": kind, "reason": "not run (an unmeasured control "
                "cannot be HELD)"}
    if kind == "pass_fail":
        moved = [i for i in range(min(len(a), len(b))) if a[i] and not b[i]]
        return {
            "verdict": "MOVED" if moved else "HELD",
            "kind": kind,
            "rule": "any rep that passed on A and fails on B",
            "moved_reps": moved,
            "a": list(a),
            "b": list(b),
        }
    xa = [float(x) for x in (a_scores or []) if x is not None]
    xb = [float(x) for x in (b_scores or []) if x is not None]
    if not xa or not xb:
        return {"verdict": "MOVED", "kind": kind, "reason": "no scores"}
    m = min(len(xa), len(xb))
    d = [xb[i] - xa[i] for i in range(m)]
    rng = random.Random(seed)
    boots = sorted(_mean([rng.choice(d) for _ in d]) for _ in range(n_boot))
    lo = boots[int(0.025 * len(boots))]
    hi = boots[min(len(boots) - 1, int(0.975 * len(boots)))]
    delta = _mean(d)
    s = float(base_sd if base_sd is not None else sd(xa))
    ci_moved = lo > EPS or hi < -EPS
    sd_moved = abs(delta) > 2 * s + EPS
    return {
        "verdict": "MOVED" if (ci_moved or sd_moved) else "HELD",
        "kind": kind,
        "rule": "95% CI of the paired delta excludes 0, or |delta| > 2 x base SD",
        "delta": delta,
        "ci95": [lo, hi],
        "base_sd": s,
        "ci_moved": ci_moved,
        "sd_moved": sd_moved,
    }


def full_criteria(alpha: float, n_boot: int, seed: int, *, controls: dict) -> dict:
    return {
        "rule": RULE_ID,
        "statistic": "mean over clusters of mean over the cluster's check tasks of "
        "(pass_rate_B - pass_rate_A); a cluster = the confirmed finding a synthesized "
        "variant was built from (a benchmark task is its own cluster)",
        "bootstrap": "clusters, then tasks within cluster, then runs within task and arm",
        "effective_n": "number of clusters (variants of one finding are never independent)",
        "sided": "one-sided lower",
        "alpha": alpha,
        "n_boot": n_boot,
        "seed": seed,
        "accept_if": "lower_bound > 0 AND cluster-weighted sign-flip p_gain < alpha AND every "
        "negative control HELD AND the candidate's test fails on the incumbent and passes on "
        "the candidate (re-checked at acceptance)",
        "controls": controls,
        "control_rule": "pass/fail: MOVED iff any rep that passed on A fails on B; scored: MOVED "
        "iff the 95% CI of the paired delta excludes 0 or |delta| > 2 x base SD; no margin",
    }


def decide_full(
    pairs: dict[str, tuple[list[int], list[int]]],
    *,
    check_tasks: list[str],
    clusters: dict | None,
    controls: list[str],
    control_kinds: dict,
    control_scores: dict | None,
    control_base_sd: dict | None,
    crit: dict,
) -> dict:
    gain_pairs = {t: v for t, v in pairs.items() if t in set(check_tasks)}
    bs = clustered_bootstrap_lb(
        gain_pairs, clusters, alpha=crit["alpha"], n_boot=crit["n_boot"], seed=crit["seed"]
    )
    perm = clustered_sign_flip(gain_pairs, clusters, seed=crit["seed"])
    verdicts = {}
    for t in controls:
        a, b = pairs.get(t, ([], []))
        sc = (control_scores or {}).get(t) or {}
        verdicts[t] = control_verdict(
            control_kinds.get(t, "pass_fail"),
            a,
            b,
            a_scores=sc.get("A"),
            b_scores=sc.get("B"),
            base_sd=(control_base_sd or {}).get(t),
            n_boot=crit["n_boot"],
            seed=crit["seed"],
        )
    lb_ok = bs.get("lower_bound") is not None and bs["lower_bound"] > EPS
    perm_ok = perm["p_gain"] < crit["alpha"]
    ctrl_ok = bool(controls) and all(v["verdict"] == "HELD" for v in verdicts.values())
    return {
        "accept": bool(lb_ok and perm_ok and ctrl_ok),
        "lower_bound_ok": lb_ok,
        "permutation_ok": perm_ok,
        "protected_ok": ctrl_ok,
        "controls_ok": ctrl_ok,
        "controls_present": bool(controls),
        "bootstrap": bs,
        "permutation": perm,
        "controls": verdicts,
        "moved": sorted(t for t, v in verdicts.items() if v["verdict"] == "MOVED"),
        "effective_n": bs.get("effective_n"),
    }
