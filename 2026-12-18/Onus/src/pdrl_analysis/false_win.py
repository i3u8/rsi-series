"""False-win simulator: how often does noise get kept as an improvement?

Every comparison here is a NULL: both arms are drawn from the BASE arm of a real experiment, so
any "gain" is noise. The keep rules are compared on the same draws:

* naive keep-best-of-k: of k candidates, keep the best when its mean beats the incumbent's;
* CI only: the one-sided 97.5% hierarchical bootstrap lower bound of the paired gain is above
  0 (``paired.accept``'s ``ci_ok``); controls are ignored;
* CI + controls: CI only AND every control holds under rule T (no control case's mean falls by
  more than ``tolerance``, 0.2 by default);
* adapted RRSI: accept when the mean gain exceeds the experiment's noise tolerance, the |1st
  percentile| of 2000 random half-splits of that experiment's own base reps (``rrsi_delta``);
  no significance test and no control check (RRSI's gate has neither);
* propose / dispose: the best candidate must also pass the accept rule (bootstrap lower bound
  above 0, sign-flip p_gain < 0.025, every control holds under rule T; ``paired.accept``).

Parts (all from the reps of each experiment's cases):

  split_half   each gain case's base reps are split at random into two halves (no rep used
               twice): pseudo base vs pseudo branch. Needs no assumption beyond exchangeable
               reps; one candidate only. Controls are NOT split, so no rule here sees a
               control: its ``pd_*`` column is the interval + permutation reading only, and CI
               + controls would equal CI only (not reported).
  best_of_k    one shared pseudo-incumbent and k pseudo-candidates per simulation, each arm
               drawing a case's reps with replacement from its base reps (assumes the reps of
               a case are independent draws). Reported for every k in ``ks``. Its ``ci_only``
               column ignores the controls; ``ci_controls`` and ``pd`` apply rule T to the
               candidate's resampled controls.
  controls     the real base vs branch comparison on the control cases: a change is not meant
               to move them, so they are natural nulls.
  power        every rule on the REAL base vs branch data of the experiments named in
               ``power_on`` and on bootstrap replicates of it: what each rule costs in true
               gains kept (the paper's Table XIV power columns).
  rrsi         the noise tolerance of each experiment (own seeded RNG per experiment, so no
               other draw changes).

Simulation counts: the top-level ``n_sim_per_experiment`` and ``n_boot`` are the ``best_of_k``
part's. ``split_half`` and ``power`` run their own counts (derived from ``n_sim`` and
``n_boot``) and report them in their own blocks; the real-data accept of ``power`` uses
``power_n_boot`` draws (default: the analysis's ``paired.N_BOOT``), the count that chose the
accepted experiments.
"""

from __future__ import annotations

import random

from pdrl_analysis.paired import N_BOOT, SEED, TOLERANCE, accept, paired_reading, split_roles
from pdrl_loop.stats import EPS, wilson_lcb

#: Adapted RRSI: half-splits of the base reps per experiment, and the percentile read off them.
RRSI_NULL = 2000
RRSI_PCT = 0.01


def _mean(x):
    return sum(x) / len(x)


def _draw(xs, rng):
    return [rng.choice(xs) for _ in xs]


def _delta(pairs) -> float:
    return _mean([_mean(b) - _mean(a) for a, b in pairs.values()])


def _wilson(k: int, n: int, z: float = 1.96) -> list:
    """Two-sided Wilson interval from the loop's lower bound (upper = 1 - lower of the rest)."""
    if n == 0:
        return [None, None]
    return [wilson_lcb(k, n, z), 1.0 - wilson_lcb(n - k, n, z)]


def rrsi_delta(gain: dict, seed: int, n: int = RRSI_NULL, pct: float = RRSI_PCT) -> float:
    """Adapted RRSI noise tolerance of one experiment: |``pct`` percentile| of ``n`` random
    half-splits of each gain case's base reps (floor(k/2) reps per half), the statistic being the
    mean over cases of (mean of one half - mean of the other). Own RNG seeded with ``seed``."""
    rr = random.Random(seed)
    vals = []
    for _ in range(n):
        tot = 0.0
        for t in sorted(gain):
            a = gain[t][0]
            idx = list(range(len(a)))
            rr.shuffle(idx)
            h = len(a) // 2
            tot += _mean([a[i] for i in idx[h : 2 * h]]) - _mean([a[i] for i in idx[:h]])
        vals.append(tot / len(gain))
    vals.sort()
    return abs(vals[int(pct * n)])


def rrsi_accept(pairs: dict, delta: float) -> bool:
    """Adapted RRSI gate: the mean over cases of the paired gain exceeds ``delta`` (strictly)."""
    return _delta(pairs) > delta + EPS


def _over_experiments(xs: list[float], seed: int, n: int = 4000) -> list[float]:
    """95% percentile interval of the mean rate over experiments (the independent unit)."""
    rng = random.Random(seed)
    ms = sorted(_mean([rng.choice(xs) for _ in xs]) for _ in range(n))
    return [ms[int(0.025 * n)], ms[min(n - 1, int(0.975 * n))]]


def false_win_study(
    data: dict[str, dict[str, dict]],
    *,
    n_sim: int = 400,
    n_boot: int = 1000,
    ks: tuple[int, ...] = (1, 4, 8),
    seed: int = SEED,
    tolerance: float = TOLERANCE,
    power_on: list[str] | None = None,
    power_n_boot: int = N_BOOT,
) -> dict:
    """``data``: the output of ``paired.load_pairs``. An experiment enters when at least one
    gain case has two or more base reps. ``power_on``: experiment ids for the power part
    (default: none, the part is skipped). ``power_n_boot``: bootstrap draws of the real-data
    accept in the power part; pass the count the experiments were selected with."""
    if not ks or min(ks) < 1:
        raise ValueError("ks: one or more candidate counts >= 1")
    if n_sim < 1 or n_boot < 1 or power_n_boot < 1:
        raise ValueError("n_sim, n_boot and power_n_boot must be >= 1")
    rng = random.Random(seed)
    elig = []
    for e, cases in sorted(data.items()):
        gain, ctrl, _ = split_roles(cases)
        gain = {t: v for t, v in gain.items() if len(v[0]) >= 2}
        if gain:
            elig.append((e, gain, ctrl))
    res: dict = {
        "n_experiments": len(elig),
        "n_sim_per_experiment": n_sim,
        "n_boot": n_boot,
        "seed": seed,
        "control_tolerance": tolerance,
    }
    if not elig:
        return {**res, "note": "no experiment with a gain case of two or more base reps"}
    # adapted RRSI tolerance per experiment, from its real base arm (own RNG per experiment)
    rdelta = {e: rrsi_delta(gain, seed=seed + 101 * i) for i, (e, gain, _c) in enumerate(elig)}
    res["rrsi"] = {
        "rule": "accept iff mean_case(mean_rep(branch) - mean_rep(base)) > noise_tolerance; no "
        "significance test, no control check",
        "noise_tolerance": "|1st percentile| of random half-splits of the experiment's own base reps",
        "n_null_splits": RRSI_NULL,
        "percentile": RRSI_PCT,
        "noise_tolerance_by_experiment": rdelta,
    }

    # split-half A/A
    tot = {"naive": 0, "ci_only": 0, "pd": 0, "rrsi": 0, "n": 0}
    sims = max(20, n_sim // 4)
    sh_boot = max(100, n_boot // 3)
    for e, gain, _ctrl in elig:
        for _ in range(sims):
            pp = {}
            for t, (a, _b) in gain.items():
                idx = list(range(len(a)))
                rng.shuffle(idx)
                h = len(a) // 2
                pp[t] = ([a[i] for i in idx[:h]], [a[i] for i in idx[h : 2 * h]])
            st = paired_reading(pp, n_boot=sh_boot, seed=rng.randrange(1 << 30))
            tot["n"] += 1
            tot["naive"] += st["delta"] > EPS
            tot["ci_only"] += st["ci_only_reading"] == "proven gain"
            tot["pd"] += st["reading"] == "proven gain"
            tot["rrsi"] += rrsi_accept(pp, rdelta[e])
    res["split_half"] = {
        "n_sim_per_experiment": sims,
        "n_boot": sh_boot,
        "comparisons": tot["n"],
        "naive_positive_delta_rate": tot["naive"] / tot["n"],
        "ci_only_accept_rate": tot["ci_only"] / tot["n"],
        "pd_accept_rate": tot["pd"] / tot["n"],
        "pd_accept_wilson95": _wilson(tot["pd"], tot["n"]),
        "rrsi_accept_rate": tot["rrsi"] / tot["n"],
        "rrsi_accept_wilson95": _wilson(tot["rrsi"], tot["n"]),
        "columns": {
            "ci_only": "hierarchical bootstrap lower bound > 0",
            "pd": "interval + permutation only: split-half has no controls",
            "rrsi": "mean gain > the experiment's noise tolerance",
        },
    }

    # best of k on resampled nulls, one shared pseudo-incumbent
    names = ("naive", "ci_only", "pd", "ci_controls", "rrsi")
    per = {k: {n: [] for n in names} for k in ks}
    for e, gain, ctrl in elig:
        cnt = {k: [0] * len(names) for k in ks}
        for _ in range(n_sim):
            inc = {t: _draw(a, rng) for t, (a, _b) in gain.items()}
            inc_c = {t: _draw(a, rng) for t, (a, _b) in ctrl.items()}
            cands = []
            for _j in range(max(ks)):
                cg = {t: (inc[t], _draw(a, rng)) for t, (a, _b) in gain.items()}
                cc = {t: (inc_c[t], _draw(a, rng)) for t, (a, _b) in ctrl.items()}
                cands.append((_delta(cg), cg, cc))
            for k in ks:
                d, cg, cc = max(cands[:k], key=lambda x: x[0])
                if d > EPS:  # the naive rule keeps it; propose / dispose tests it first
                    r = accept(cg, cc, n_boot=n_boot, seed=rng.randrange(1 << 30), tolerance=tolerance)
                    cnt[k][0] += 1
                    cnt[k][1] += r["ci_ok"]
                    cnt[k][2] += r["accept"]
                    cnt[k][3] += r["ci_ok"] and r["controls_ok"]
                    cnt[k][4] += rrsi_accept(cg, rdelta[e])
        for k in ks:
            for i, name in enumerate(names):
                per[k][name].append(cnt[k][i] / n_sim)
    res["best_of_k"] = {}
    for k in ks:
        p = per[k]
        res["best_of_k"][str(k)] = {
            "naive_keep_best_false_win_rate": _mean(p["naive"]),
            "naive_ci95_over_experiments": _over_experiments(p["naive"], seed + k),
            "ci_only_false_win_rate": _mean(p["ci_only"]),
            "pd_false_win_rate": _mean(p["pd"]),
            "pd_ci95_over_experiments": _over_experiments(p["pd"], seed + k),
            "experiments_where_pd_ever_accepts_noise": sum(1 for x in p["pd"] if x > 0),
            "ci_controls_false_win_rate": _mean(p["ci_controls"]),
            "rrsi_false_win_rate": _mean(p["rrsi"]),
            "rrsi_ci95_over_experiments": _over_experiments(p["rrsi"], seed + k),
        }
    res["best_of_k_columns"] = {
        "ci_only": "hierarchical bootstrap lower bound > 0; controls ignored",
        "ci_controls": "ci_only AND every control holds under rule T",
        "pd": "lower bound > 0 AND sign-flip p_gain < 0.025 AND controls hold under rule T",
        "rrsi": "mean gain > the experiment's noise tolerance; no control check",
    }

    # controls as natural nulls
    n_ctrl = down = up = proven = with_ctrl = exps_down = 0
    for _e, cases in sorted(data.items()):
        _g, ctrl, _ = split_roles(cases)
        if not ctrl:
            continue
        with_ctrl += 1
        any_down = False
        for t, (a, b) in ctrl.items():
            n_ctrl += 1
            d = _mean(b) - _mean(a)
            down += d < -tolerance - EPS
            up += d > tolerance + EPS
            any_down = any_down or d < -tolerance - EPS
            st = paired_reading({t: (a, b)}, n_boot=max(100, n_boot), seed=seed)
            proven += st["reading"] != "not proven"
        exps_down += any_down
    res["controls"] = {
        "experiments_with_controls": with_ctrl,
        "control_case_comparisons": n_ctrl,
        "control_delta_below_minus_tolerance": down,
        "control_delta_above_plus_tolerance": up,
        "single_control_reads_proven_gain_or_loss": proven,
        "experiments_with_a_control_down": exps_down,
        "rate_control_down": (down / n_ctrl) if n_ctrl else None,
        "rate_control_down_wilson95": _wilson(down, n_ctrl),
    }

    # power: every rule on real gains (naive, CI only, CI + controls, adapted RRSI, PD)
    chosen = [x for x in elig if x[0] in set(power_on or [])]
    if chosen:
        real_naive = real_pd = 0
        rep_naive, rep_pd = [], []
        extra = ("ci_only", "ci_controls", "rrsi")
        real_x = dict.fromkeys(extra, 0)
        rep_x: dict[str, list[float]] = {x: [] for x in extra}

        def _rules(g, r, e):  # the rules that read only what ``accept`` already computed
            return {
                "ci_only": bool(r["ci_ok"]),
                "ci_controls": bool(r["ci_ok"] and r["controls_ok"]),
                "rrsi": rrsi_accept(g, rdelta[e]),
            }

        sims = max(50, n_sim // 2)
        rep_boot = max(100, n_boot // 2)
        for e, gain, ctrl in chosen:
            real_naive += _delta(gain) > EPS
            r = accept(gain, ctrl, n_boot=power_n_boot, seed=seed, tolerance=tolerance)
            real_pd += r["accept"]
            for x, v in _rules(gain, r, e).items():
                real_x[x] += v
            cn = cp = 0
            cx = dict.fromkeys(extra, 0)
            for _ in range(sims):
                g2 = {t: (_draw(a, rng), _draw(b, rng)) for t, (a, b) in gain.items()}
                c2 = {t: (_draw(a, rng), _draw(b, rng)) for t, (a, b) in ctrl.items()}
                cn += _delta(g2) > EPS
                r = accept(g2, c2, n_boot=rep_boot, seed=rng.randrange(1 << 30), tolerance=tolerance)
                cp += r["accept"]
                for x, v in _rules(g2, r, e).items():
                    cx[x] += v
            rep_naive.append(cn / sims)
            rep_pd.append(cp / sims)
            for x in extra:
                rep_x[x].append(cx[x] / sims)
        n = len(chosen)
        res["power"] = {
            "n_experiments": n,
            "n_boot_real_data": power_n_boot,
            "n_sim_per_experiment": sims,
            "n_boot_replicates": rep_boot,
            "naive_accepts_real_data": real_naive,
            "naive_wilson95": _wilson(real_naive, n),
            "pd_accepts_real_data": real_pd,
            "pd_wilson95": _wilson(real_pd, n),
            "replicate_naive_accept_rate_mean": _mean(rep_naive),
            "replicate_pd_accept_rate_mean": _mean(rep_pd),
        }
        for x in extra:
            res["power"][f"{x}_accepts_real_data"] = real_x[x]
            res["power"][f"{x}_wilson95"] = _wilson(real_x[x], n)
            res["power"][f"replicate_{x}_accept_rate_mean"] = _mean(rep_x[x])
    return res
