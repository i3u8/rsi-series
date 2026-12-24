"""Pre-registered acceptance rule for the dispose step.

Accept the candidate B over the incumbent A iff ALL of:
  (1) the one-sided (1 - alpha) lower bound of mean_task(pass_B - pass_A) > 0, from a
      HIERARCHICAL bootstrap (resample tasks with replacement, then runs within each
      task and arm with replacement), with a fixed seed and n_boot;
  (2) the cross-check agrees: the one-sided paired sign-flip permutation p-value for a gain
      (``sign_flip_test``: the same statistic, the sign of each paired (task, rep) difference
      flipped at random; exact when few pairs differ, else seeded Monte Carlo) is < alpha;
  (3) every protected task holds: mean_B - mean_A >= -tolerance on that task. The
      tolerance is a NON-INFERIORITY MARGIN, not a test: 0.2 at k=5 lets a protected task
      lose one run in five and still hold; the per-task deltas are reported.
The percentile bootstrap is anti-conservative with few tasks (two tasks that both gain give
a [1, 1] interval); the permutation test is exact under the paired null, so a gain or loss is
called only when both agree.
Protected tasks come from separate H0 runs: Wilson lower bound of the H0 pass rate
>= protected_lcb (plan: k >= 5, LCB >= 0.9). With fewer runs no task qualifies, and
that is recorded rather than faked.
The rule's parameters are hashed (criteria_hash) and written before the A/B runs.
"""

from __future__ import annotations

import math
import random

from pdrl_loop.util import sha256_obj

RULE_ID = "pdrl-dispose-v2"
#: Float noise margin for the rule's comparisons: pass-rate means are sums of k-ths, so an
#: exact 0 gain can come out as 1e-17 and an exact -0.2 delta as -0.20000000000000007.
EPS = 1e-9
#: Sign-flip cross-check: exact enumeration up to this many differing pairs, else N_PERM
#: seeded Monte Carlo sign vectors (p = (1 + hits) / (1 + N_PERM)).
EXACT_MAX = 14
N_PERM = 20000


def sign_flip_test(
    pairs: dict[str, tuple[list[int], list[int]]],
    *,
    seed: int,
    n_perm: int = N_PERM,
    exact_max: int = EXACT_MAX,
) -> dict:
    """Paired sign-flip permutation test of mean_task(mean_rep(pass_B - pass_A)).

    The runs of a task are paired by index (the same rep of both arms; infra.pair_runs keeps
    them aligned). Under the null (the arm labels are exchangeable within each pair) every
    pair's difference is equally likely to have either sign. ``p_gain`` = P(T* >= T),
    ``p_loss`` = P(T* <= T), one-sided each.

    Outcomes are pass bits (0 / 1) in the loop; a score in [0, 1] per run (a judge-panel mean,
    ``pdrl_analysis``) is tested the same way, and pass bits give the numbers they always did."""
    tasks = [t for t, (a, b) in sorted(pairs.items()) if a and b]
    terms: list[tuple[float, float]] = []
    n_pairs = 0
    for t in tasks:
        a, b = pairs[t]
        m = min(len(a), len(b))
        n_pairs += m
        for i in range(m):
            d = b[i] - a[i]
            if abs(d) > EPS:
                terms.append((1.0 / (len(tasks) * m), d))
    obs = sum(w * d for w, d in terms)
    out = {
        "test": "paired sign-flip permutation",
        "statistic": obs,
        "n_tasks": len(tasks),
        "n_pairs": n_pairs,
        "n_differing": len(terms),
    }
    if not terms:
        return {**out, "p_gain": 1.0, "p_loss": 1.0, "method": "exact", "n_perm": 1}
    m = len(terms)
    hi = lo = 0
    if m <= exact_max:
        n = 1 << m
        for mask in range(n):
            v = sum(
                w * d if mask >> i & 1 else -w * d for i, (w, d) in enumerate(terms)
            )
            hi += v >= obs - EPS
            lo += v <= obs + EPS
        return {
            **out,
            "p_gain": hi / n,
            "p_loss": lo / n,
            "method": "exact",
            "n_perm": n,
        }
    rng = random.Random(seed)
    for _ in range(n_perm):
        bits = rng.getrandbits(m)
        v = sum(w * d if bits >> i & 1 else -w * d for i, (w, d) in enumerate(terms))
        hi += v >= obs - EPS
        lo += v <= obs + EPS
    return {
        **out,
        "p_gain": (1 + hi) / (1 + n_perm),
        "p_loss": (1 + lo) / (1 + n_perm),
        "method": "monte_carlo",
        "n_perm": n_perm,
        "seed": seed,
    }


def criteria(
    alpha: float,
    n_boot: int,
    seed: int,
    tolerance: float,
    protected_lcb: float,
    protected_z: float = 1.645,
    protected_mode: str = "wilson",
    protected_min_passes: int | None = None,
    k_ab: int | None = None,
    protected_distinct: bool = False,
) -> dict:
    c = {
        "rule": RULE_ID,
        "statistic": "mean over tasks of (pass_rate_B - pass_rate_A)",
        "bootstrap": "hierarchical: tasks, then runs within task and arm",
        "sided": "one-sided lower",
        "alpha": alpha,
        "n_boot": n_boot,
        "seed": seed,
        "accept_if": "lower_bound > 0 AND sign-flip p_gain < alpha AND protected hold",
        "cross_check": "paired sign-flip permutation on (task, rep) pairs, one-sided; "
        f"exact up to {EXACT_MAX} differing pairs, else {N_PERM} seeded Monte Carlo flips",
        "protected_rule": "Wilson LCB of H0 pass rate >= protected_lcb",
        "protected_lcb": protected_lcb,
        "protected_z": protected_z,
        "protected_holds_if": "mean_B - mean_A >= -tolerance",
        "tolerance": tolerance,
        "tolerance_is": "non-inferiority margin per protected task (not a test)",
    }
    if protected_mode == "control":
        c["protected_mode"] = protected_mode
        c["protected_rule"] = (
            "protected-split tasks (distinct from val) the incumbent passes in >= "
            "protected_min_passes of its k_ab fresh control runs of this A/B"
            if protected_distinct
            else "val tasks the incumbent passes in >= protected_min_passes of its k_ab "
            "fresh control runs of this A/B (no protected split configured: the same runs "
            "the gain is measured on)"
        )
        c["protected_min_passes"] = protected_min_passes
        c["k_ab"] = k_ab
        c.pop("protected_lcb")
        c.pop("protected_z")
    elif protected_mode == "screen":
        c["protected_mode"] = protected_mode
        c["protected_rule"] = (
            "tasks H0 passed in every one of its screen_k screening runs (saturated: no "
            "headroom to show a gain, so they only guard against regressions); both arms "
            "run them at k_ab in every A/B"
        )
        c.pop("protected_lcb")
        c.pop("protected_z")
    elif protected_mode == "prior":
        c["protected_mode"] = protected_mode
        c["protected_rule"] = (
            "search and val tasks this agent's H0 passed in every run of its "
            "pre-registered prior H0 record (always_pass); both arms run them at k_ab in "
            "every A/B"
        )
        c.pop("protected_lcb")
        c.pop("protected_z")
    elif protected_mode == "full_benchmark":
        c["protected_mode"] = protected_mode
        c["protected_rule"] = (
            "a pre-registered fixed subset of the always-pass tasks (every run of this "
            "agent's prior H0 record passed), distinct from the check split; both arms run "
            "them at k_ab in every A/B"
        )
        c.pop("protected_lcb")
        c.pop("protected_z")
    elif protected_mode == "held_out":
        c["protected_mode"] = protected_mode
        c["protected_rule"] = (
            "a pre-registered fixed subset of the always-pass tasks (every run of this "
            "agent's prior H0 record passed), distinct from the check split and from the "
            "held-out test split; both arms run them at k_ab in every A/B"
        )
        c.pop("protected_lcb")
        c.pop("protected_z")
    elif protected_mode != "wilson":  # the plan rule hashes exactly as before
        c["protected_mode"] = protected_mode
        c["protected_rule"] = (
            "SMOKE relaxation: every H0 protect run passed (not the plan's Wilson rule)"
        )
    return c


def criteria_hash(c: dict) -> str:
    return sha256_obj(c)


def wilson_lcb(k: int, n: int, z: float = 1.645) -> float:
    if n == 0:
        return 0.0
    p = k / n
    denom = 1 + z * z / n
    centre = p + z * z / (2 * n)
    adj = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n))
    return max(0.0, (centre - adj) / denom)


def hierarchical_bootstrap_lb(
    pairs: dict[str, tuple[list[int], list[int]]],
    *,
    alpha: float,
    n_boot: int,
    seed: int,
) -> dict:
    tasks = [t for t, (a, b) in sorted(pairs.items()) if a and b]
    if not tasks:
        return {
            "point": None,
            "lower_bound": None,
            "n_tasks": 0,
            "note": "no paired task",
        }

    def m(x):
        return sum(x) / len(x)

    point = sum(m(pairs[t][1]) - m(pairs[t][0]) for t in tasks) / len(tasks)
    rng = random.Random(seed)
    stats = []
    for _ in range(n_boot):
        ts = [rng.choice(tasks) for _ in tasks]
        tot = 0.0
        for t in ts:
            a, b = pairs[t]
            ra = [rng.choice(a) for _ in a]
            rb = [rng.choice(b) for _ in b]
            tot += m(rb) - m(ra)
        stats.append(tot / len(ts))
    stats.sort()
    idx = max(0, min(len(stats) - 1, int(math.floor(alpha * len(stats)))))
    return {
        "point": point,
        "lower_bound": stats[idx],
        "n_tasks": len(tasks),
        "n_runs_a": sum(len(pairs[t][0]) for t in tasks),
        "n_runs_b": sum(len(pairs[t][1]) for t in tasks),
    }


def protected_tasks(
    h0_runs: dict[str, list[int]], lcb: float, z: float = 1.645, mode: str = "wilson"
) -> dict:
    """mode "wilson" (plan): Wilson LCB of the H0 pass rate >= lcb. mode "all_pass" (smoke
    only, recorded as such in the criteria): every one of the k H0 runs passed."""
    if mode not in ("wilson", "all_pass"):
        raise ValueError(f"protected mode {mode!r}: wilson | all_pass")
    out = {}
    for t, xs in sorted(h0_runs.items()):
        w = wilson_lcb(sum(xs), len(xs), z)
        ok = (w >= lcb) if mode == "wilson" else (bool(xs) and all(xs))
        out[t] = {
            "k": len(xs),
            "passes": sum(xs),
            "wilson_lcb": round(w, 4),
            "protected": ok,
            "mode": mode,
        }
    return out


def control_protected(
    pairs: dict[str, tuple[list[int], list[int]]],
    tasks: list[str],
    min_passes: int,
) -> dict:
    """Protected tasks of mode "control": the val tasks the incumbent (arm A) passes in at
    least ``min_passes`` of its fresh control runs in this A/B (plan: >= 4 of 5)."""
    out = {}
    for t in tasks:
        a = list((pairs.get(t) or ([], []))[0])
        out[t] = {
            "k": len(a),
            "passes": sum(a),
            "min_passes": min_passes,
            "protected": bool(a) and sum(a) >= min_passes,
            "mode": "control",
        }
    return out


def decide(
    pairs: dict[str, tuple[list[int], list[int]]],
    protected: list[str],
    crit: dict,
    gain_tasks: list[str] | None = None,
) -> dict:
    """``gain_tasks``: the tasks the lower bound is computed on (the val split); protected
    tasks outside it are checked for non-inferiority only. Default: every paired task."""
    boot_pairs = (
        pairs
        if gain_tasks is None
        else {t: v for t, v in pairs.items() if t in set(gain_tasks)}
    )
    bs = hierarchical_bootstrap_lb(
        boot_pairs, alpha=crit["alpha"], n_boot=crit["n_boot"], seed=crit["seed"]
    )
    holds = {}
    for t in protected:
        a, b = pairs.get(t, ([], []))
        if not a or not b:
            holds[t] = {"holds": False, "reason": "not run"}
            continue
        d = sum(b) / len(b) - sum(a) / len(a)
        holds[t] = {
            "delta": d,
            "margin": crit["tolerance"],
            "holds": d >= -crit["tolerance"] - EPS,
        }
    lb_ok = bs.get("lower_bound") is not None and bs["lower_bound"] > EPS
    perm = sign_flip_test(boot_pairs, seed=crit["seed"])
    perm_ok = perm["p_gain"] < crit["alpha"]
    prot_ok = all(h["holds"] for h in holds.values())
    return {
        "accept": bool(lb_ok and perm_ok and prot_ok),
        "lower_bound_ok": lb_ok,
        "permutation_ok": perm_ok,
        "protected_ok": prot_ok,
        "bootstrap": bs,
        "permutation": perm,
        "protected": holds,
        "protected_deltas": {t: h.get("delta") for t, h in holds.items()},
    }


# ---- final evaluation (results stage) --------------------------------------------------
RESULTS_RULE_ID = "pdrl-final-v2"
READINGS = ("proven gain", "not proven", "proven loss")


def _mean(x):
    return sum(x) / len(x)


def _pct(stats: list[float], q: float) -> float:
    """Percentile by nearest rank on a sorted list (q in [0, 1])."""
    i = max(0, min(len(stats) - 1, int(math.floor(q * len(stats)))))
    return stats[i]


def paired_final(
    pairs: dict[str, tuple[list[int], list[int]]],
    *,
    n_boot: int,
    seed: int,
    level: float = 0.95,
) -> dict:
    """The paired H0 (A) vs H-PD (B) final on the test tasks.

    Point estimates: pass rate per arm = mean over tasks of the task's pass rate; delta =
    mean over tasks of (rate_B - rate_A). CIs: two-sided ``level`` percentile intervals of a
    HIERARCHICAL bootstrap (resample tasks with replacement, then runs within each task and
    arm with replacement), one seeded RNG, the same resampled tasks for both arms (paired).
    Cross-check: the paired sign-flip permutation test (``sign_flip_test``), one-sided at
    (1 - level) / 2 per direction. Reading: "proven gain" only if the delta CI lies above 0
    AND p_gain < (1 - level) / 2; "proven loss" only if the CI lies below 0 AND
    p_loss < (1 - level) / 2; else "not proven" (``reading_basis`` says which test held).
    All numbers are in [0, 1]; ``*_pp`` / ``*_pct`` give percent units."""
    tasks = [t for t, (a, b) in sorted(pairs.items()) if a and b]
    if not tasks:
        return {
            "n_tasks": 0,
            "reading": "not proven",
            "note": "no paired test task",
            "rule": RESULTS_RULE_ID,
        }
    pa = _mean([_mean(pairs[t][0]) for t in tasks])
    pb = _mean([_mean(pairs[t][1]) for t in tasks])
    rng = random.Random(seed)
    sa, sb, sd = [], [], []
    for _ in range(n_boot):
        ts = [rng.choice(tasks) for _ in tasks]
        ma = mb = 0.0
        for t in ts:
            a, b = pairs[t]
            ma += _mean([rng.choice(a) for _ in a])
            mb += _mean([rng.choice(b) for _ in b])
        ma, mb = ma / len(ts), mb / len(ts)
        sa.append(ma)
        sb.append(mb)
        sd.append(mb - ma)
    lo_q, hi_q = (1 - level) / 2, 1 - (1 - level) / 2
    for s in (sa, sb, sd):
        s.sort()
    ci_d = [_pct(sd, lo_q), _pct(sd, hi_q)]
    perm = sign_flip_test(pairs, seed=seed)
    side = (1 - level) / 2
    boot_says = "gain" if ci_d[0] > EPS else "loss" if ci_d[1] < -EPS else None
    perm_says = (
        "gain" if perm["p_gain"] < side else "loss" if perm["p_loss"] < side else None
    )
    reading = (
        f"proven {boot_says}" if boot_says and boot_says == perm_says else "not proven"
    )
    k = sorted({len(pairs[t][0]) for t in tasks} | {len(pairs[t][1]) for t in tasks})
    return {
        "rule": RESULTS_RULE_ID,
        "n_tasks": len(tasks),
        "k_per_arm": k[0] if len(k) == 1 else k,
        "tasks": tasks,
        "level": level,
        "n_boot": n_boot,
        "seed": seed,
        "bootstrap": "hierarchical: tasks, then runs within task and arm; percentile CI",
        "h0": {
            "pass_rate": pa,
            "ci": [_pct(sa, lo_q), _pct(sa, hi_q)],
            "n_runs": sum(len(pairs[t][0]) for t in tasks),
        },
        "hpd": {
            "pass_rate": pb,
            "ci": [_pct(sb, lo_q), _pct(sb, hi_q)],
            "n_runs": sum(len(pairs[t][1]) for t in tasks),
        },
        "delta": pb - pa,
        "delta_ci": ci_d,
        "delta_pp": round(100 * (pb - pa), 2),
        "delta_ci_pp": [round(100 * x, 2) for x in ci_d],
        "permutation": perm,
        "reading_basis": {"bootstrap": boot_says, "permutation": perm_says},
        "reading": reading,
    }
