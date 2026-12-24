"""Change-level (cluster) suite reading: is a suite's mean gain real, counting each change once?

The experiments of one suite are not independent: one harness change is often A/B-tested over
several rounds. This reading takes the CHANGE as the unit. Input: one record per experiment
with its suite, its change id and its paired gain (for example ``analyse(...)``'s
``gain.delta``), in round order. Per suite:

* each change contributes one gain: by default the gain of its LAST experiment in input order
  (the change's final round, as the paper reads it), or the mean of its experiments
  (``per_change="mean"``);
* suite mean gain = mean over changes;
* 95% interval: percentile bootstrap over changes (nearest-rank 2.5th and 97.5th
  percentiles of ``n_boot`` resampled means);
* one-sided sign-flip permutation test over changes: under the null each change's gain is
  equally likely to have either sign; p_gain = P(mean* >= mean). Exact (all 2^n sign vectors,
  the observed one included) when n changes <= ``exact_max``, else ``n_perm`` seeded Monte
  Carlo vectors with p = (1 + hits) / (1 + n_perm).

**The p floor.** With n changes the exact test has 2^n equally likely sign vectors and the
observed one always counts, so the smallest attainable p is 1 / 2^n: a suite with 5 changes
cannot go below 1/32 = 0.031, so it can never reach p < 0.025 however large its gain; 6 changes
(1/64) are the minimum for that level.

``holds`` = interval lower bound > 0 AND p_gain < ``alpha`` (0.025, one-sided).

One RNG (``seed``) is shared by all suites in sorted suite order, so a suite's numbers depend on
the suites before it; the default seed is the one the paper's suite readings used.
"""

from __future__ import annotations

import itertools
import math
import random
from collections.abc import Iterable

from pdrl_analysis.paired import ALPHA_SIDE
from pdrl_loop.stats import EPS

#: Seed of the paper's change-level suite readings.
CLUSTER_SEED = 20261209
N_BOOT = 10000
EXACT_MAX = 16
N_PERM = 20000


def _mean(x):
    return sum(x) / len(x)


def _nearest_rank(xs: list[float], q: float) -> float:
    """Nearest-rank percentile of a sorted list: the ceil(q * n)-th smallest value."""
    return xs[max(0, min(len(xs) - 1, math.ceil(q * len(xs)) - 1))]


def sign_flip_over_changes(
    gains: list[float], *, rng: random.Random, exact_max: int = EXACT_MAX, n_perm: int = N_PERM
) -> dict:
    """One-sided sign-flip p for a gain of the mean of ``gains`` (one value per change)."""
    n = len(gains)
    obs = _mean(gains)
    if n <= exact_max:
        hits = sum(
            sum(g * s for g, s in zip(gains, signs)) / n >= obs - EPS
            for signs in itertools.product((1, -1), repeat=n)
        )
        return {"p_gain": hits / 2**n, "method": "exact", "n_perm": 2**n, "p_floor": 1 / 2**n}
    hits = sum(
        sum(g * rng.choice((1, -1)) for g in gains) / n >= obs - EPS for _ in range(n_perm)
    )
    return {
        "p_gain": (1 + hits) / (1 + n_perm),
        "method": "monte_carlo",
        "n_perm": n_perm,
        "p_floor": max(1 / 2**n, 1 / (1 + n_perm)),
    }


def suite_cluster_reading(
    experiments: Iterable[dict],
    *,
    per_change: str = "last",
    n_boot: int = N_BOOT,
    seed: int = CLUSTER_SEED,
    exact_max: int = EXACT_MAX,
    n_perm: int = N_PERM,
    alpha: float = ALPHA_SIDE,
) -> dict:
    """``experiments``: records with ``suite``, ``change_id``, ``gain`` (a number) and optionally
    ``experiment_id``, in round order. A record with ``gain`` None is skipped (no gain case).
    Returns ``{suite: reading}`` in sorted suite order; see the module docstring."""
    if per_change not in ("last", "mean"):
        raise ValueError(f"per_change {per_change!r}: last | mean")
    if n_boot < 1 or n_perm < 1:
        raise ValueError("n_boot and n_perm must be >= 1")
    by_suite: dict[str, dict[str, list[float]]] = {}
    n_exp: dict[str, int] = {}
    for i, r in enumerate(experiments):
        try:
            s, c, g = str(r["suite"]), str(r["change_id"]), r["gain"]
        except KeyError as err:
            raise ValueError(f"record {i}: missing {err}") from None
        if g is None:
            continue
        g = float(g)
        if math.isnan(g):
            raise ValueError(f"record {i}: gain is nan")
        by_suite.setdefault(s, {}).setdefault(c, []).append(g)
        n_exp[s] = n_exp.get(s, 0) + 1
    rng = random.Random(seed)
    out = {}
    for s in sorted(by_suite):
        changes = by_suite[s]
        gains = [v[-1] if per_change == "last" else _mean(v) for v in changes.values()]
        n = len(gains)
        m = _mean(gains)
        boots = sorted(_mean([rng.choice(gains) for _ in gains]) for _ in range(n_boot))
        lo, hi = _nearest_rank(boots, 0.025), _nearest_rank(boots, 0.975)
        perm = sign_flip_over_changes(gains, rng=rng, exact_max=exact_max, n_perm=n_perm)
        out[s] = {
            "n_changes": n,
            "n_experiments": n_exp[s],
            "experiments_per_change": n_exp[s] / n,
            "per_change": per_change,
            "mean_gain": m,
            "ci95_over_changes": [lo, hi],
            "p_gain": perm["p_gain"],
            "p_floor": perm["p_floor"],
            "perm_method": perm["method"],
            "n_perm": perm["n_perm"],
            "holds": lo > EPS and perm["p_gain"] < alpha,
            "can_reach_alpha": perm["p_floor"] < alpha,
        }
    return out
