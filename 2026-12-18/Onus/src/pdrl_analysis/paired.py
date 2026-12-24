"""Per-experiment paired statistics and the accept rule, on per-case x rep paired outcomes.

Everything statistical is ``pdrl_loop.stats``:

* delta = mean over cases of (mean_rep(branch) - mean_rep(base));
* 95% interval: hierarchical percentile bootstrap (cases with replacement, then reps within
  each case and arm with replacement), fixed seed (``stats.paired_final``);
* paired sign-flip permutation test on the (case, rep) differences, one-sided p for a gain and
  for a loss (``stats.sign_flip_test``);
* reading: "proven gain" only when the interval lies above 0 AND p_gain < 0.025; "proven loss"
  only when it lies below 0 AND p_loss < 0.025; otherwise "not proven";
* accept rule (``stats.decide`` at one-sided alpha 0.025): proven gain on the gain cases AND
  every control case holds (branch mean - base mean >= -tolerance, 0.2 by default).

Outcomes are scores in [0, 1]: 1 / 0 for a pass / fail checker, or a judge-panel mean.
"""

from __future__ import annotations

import csv
from pathlib import Path

from pdrl_loop import stats

SEED = 20261118
N_BOOT = 10000
#: One-sided level of each direction (a two-sided 95% interval).
ALPHA_SIDE = 0.025
#: Non-inferiority margin of a control case.
TOLERANCE = 0.2

REQUIRED = ("experiment_id", "case_id", "case_role", "rep", "base_score", "branch_score")
ROLES = ("finding", "control", "other")

Pairs = dict[str, tuple[list[float], list[float]]]


def _num(x) -> float | None:
    if x is None or str(x).strip() == "":
        return None
    v = float(x)
    if not 0.0 <= v <= 1.0:  # also refuses nan
        raise ValueError(f"score {x!r} is outside [0, 1]")
    return v


def load_pairs(path: str | Path) -> dict[str, dict[str, dict]]:
    """Read a pairs CSV (README.md, "Input schema").

    Returns ``{experiment_id: {case_id: {"role": ..., "base": [...], "branch": [...]}}}`` with
    the two lists paired by rep (sorted by ``rep``). A row with an empty score on either side
    is an incomplete pair and is dropped from both arms; a case left with no pair is dropped."""
    with open(path, newline="") as fh:
        rd = csv.DictReader(fh)
        missing = [c for c in REQUIRED if c not in (rd.fieldnames or [])]
        if missing:
            raise ValueError(f"{path}: missing column(s) {', '.join(missing)}")
        rows = list(rd)
    raw: dict[str, dict[str, list]] = {}
    roles: dict[tuple[str, str], str] = {}
    seen: set[tuple[str, str, int]] = set()
    for n, r in enumerate(rows, start=2):
        e, c = (r["experiment_id"] or "").strip(), (r["case_id"] or "").strip()
        role = (r["case_role"] or "").strip()
        if not e or not c:
            raise ValueError(f"{path}:{n}: empty experiment_id or case_id")
        if role not in ROLES:
            raise ValueError(f"{path}:{n}: case_role {role!r} (one of {', '.join(ROLES)})")
        if roles.setdefault((e, c), role) != role:
            raise ValueError(f"{path}:{n}: case {c} of {e} has two roles")
        try:
            rep = int(r["rep"])
            a, b = _num(r["base_score"]), _num(r["branch_score"])
        except (TypeError, ValueError) as err:
            raise ValueError(f"{path}:{n}: {err}") from None
        if (e, c, rep) in seen:
            raise ValueError(f"{path}:{n}: rep {rep} of case {c} of {e} appears twice")
        seen.add((e, c, rep))
        if a is not None and b is not None:
            raw.setdefault(e, {}).setdefault(c, []).append((rep, a, b))
    out: dict[str, dict[str, dict]] = {}
    for e, cases in raw.items():
        for c, xs in cases.items():
            xs.sort()
            out.setdefault(e, {})[c] = {
                "role": roles[(e, c)],
                "base": [a for _r, a, _b in xs],
                "branch": [b for _r, _a, b in xs],
            }
    return out


def split_roles(cases: dict[str, dict]) -> tuple[Pairs, Pairs, str]:
    """(gain pairs, control pairs, gain basis). The gain is measured on the ``finding`` cases;
    an experiment that marks none is measured on every non-control case, and says so."""

    def pick(roles):
        return {c: (v["base"], v["branch"]) for c, v in sorted(cases.items()) if v["role"] in roles}

    ctrl = pick({"control"})
    gain = pick({"finding"})
    if gain:
        return gain, ctrl, "finding cases"
    return pick({"finding", "other"}), ctrl, "all non-control cases (no case marked as finding)"


def paired_reading(pairs: Pairs, *, n_boot: int = N_BOOT, seed: int = SEED) -> dict | None:
    """Delta, 95% interval, permutation p-values and the reading, or None without a pair."""
    if not any(a and b for a, b in pairs.values()):
        return None
    f = stats.paired_final(pairs, n_boot=n_boot, seed=seed, level=1 - 2 * ALPHA_SIDE)
    perm = f["permutation"]
    boot = f["reading_basis"]["bootstrap"]
    return {
        "n_cases": f["n_tasks"],
        "n_pairs": perm["n_pairs"],
        "n_differing": perm["n_differing"],
        "base": f["h0"]["pass_rate"],
        "branch": f["hpd"]["pass_rate"],
        "delta": f["delta"],
        "ci95": f["delta_ci"],
        "p_gain": perm["p_gain"],
        "p_loss": perm["p_loss"],
        "perm_method": perm["method"],
        "reading": f["reading"],
        "ci_only_reading": f"proven {boot}" if boot else "not proven",
    }


def criteria(*, n_boot: int = N_BOOT, seed: int = SEED, tolerance: float = TOLERANCE) -> dict:
    """The accept rule's parameters, as ``stats.decide`` reads them."""
    return {"alpha": ALPHA_SIDE, "n_boot": n_boot, "seed": seed, "tolerance": tolerance}


def accept(gain: Pairs, controls: Pairs, *, n_boot: int = N_BOOT, seed: int = SEED,
           tolerance: float = TOLERANCE) -> dict:  # fmt: skip
    """The propose / dispose accept rule with controls (``stats.decide``).

    Accept iff the one-sided 97.5% bootstrap lower bound of the gain on the gain cases is
    above 0 AND the sign-flip p_gain < 0.025 AND every control case holds within the margin.
    A case id present in both sets is refused (a control is never a gain case)."""
    both = sorted(set(gain) & set(controls))
    if both:
        raise ValueError(f"case(s) both gain and control: {', '.join(both)}")
    crit = criteria(n_boot=n_boot, seed=seed, tolerance=tolerance)
    d = stats.decide({**gain, **controls}, sorted(controls), crit, gain_tasks=sorted(gain))
    return {
        "accept": d["accept"],
        "ci_ok": d["lower_bound_ok"],
        "permutation_ok": d["permutation_ok"],
        "controls_ok": d["protected_ok"],
        "lower_bound": d["bootstrap"].get("lower_bound"),
        "p_gain": d["permutation"]["p_gain"],
        "controls_moved_down": sorted(t for t, h in d["protected"].items() if not h["holds"]),
        "control_deltas": d["protected_deltas"],
    }


def analyse_experiment(cases: dict[str, dict], *, n_boot: int = N_BOOT, seed: int = SEED,
                       tolerance: float = TOLERANCE) -> dict:  # fmt: skip
    gain, ctrl, basis = split_roles(cases)
    everything = {c: (v["base"], v["branch"]) for c, v in sorted(cases.items())}
    rule = accept(gain, ctrl, n_boot=n_boot, seed=seed, tolerance=tolerance) if gain else None
    return {
        "gain_basis": basis,
        "gain": paired_reading(gain, n_boot=n_boot, seed=seed),
        "all_cases": paired_reading(everything, n_boot=n_boot, seed=seed),
        "controls": {
            "n": len(ctrl),
            "moved_down": rule["controls_moved_down"] if rule else [],
            "per_control_delta": rule["control_deltas"] if rule else {},
        },
        "accept": bool(rule and rule["accept"]),
        "accept_rule": rule,
    }


def analyse(data: dict[str, dict[str, dict]], *, n_boot: int = N_BOOT, seed: int = SEED,
            tolerance: float = TOLERANCE) -> dict:  # fmt: skip
    """Every experiment of a loaded pairs file, plus the counts by reading."""
    exps = {
        e: analyse_experiment(c, n_boot=n_boot, seed=seed, tolerance=tolerance)
        for e, c in sorted(data.items())
    }
    readings: dict[str, int] = {}
    for r in exps.values():
        k = r["gain"]["reading"] if r["gain"] else "no gain case"
        readings[k] = readings.get(k, 0) + 1
    return {
        "n_experiments": len(exps),
        "accepted": sorted(e for e, r in exps.items() if r["accept"]),
        "by_reading": dict(sorted(readings.items())),
        "params": {
            "n_boot": n_boot,
            "seed": seed,
            "alpha_one_sided": ALPHA_SIDE,
            "control_tolerance": tolerance,
        },
        "experiments": exps,
    }
