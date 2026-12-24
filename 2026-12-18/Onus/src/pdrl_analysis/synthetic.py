"""The small SYNTHETIC example dataset (``examples/synthetic_pairs.csv``).

Every row is drawn from a seeded random generator with the pass probabilities below. No row
comes from a real experiment, agent, case or customer. The example exists so the tooling can be
run, tested and read without the real field-study data.
"""

from __future__ import annotations

import csv
import io
import json
import random
from pathlib import Path

from pdrl_analysis.false_win import false_win_study
from pdrl_analysis.paired import analyse, load_pairs

HERE = Path(__file__).resolve().parent / "examples"
PAIRS = HERE / "synthetic_pairs.csv"
EXPECTED = HERE / "synthetic_expected.json"

SYNTH_SEED = 7
#: Parameters of the shipped expected output (small, so the check runs in seconds).
N_BOOT = 2000
FALSE_WIN = {"n_sim": 40, "n_boot": 200, "ks": (1, 4, 8)}

#: experiment -> (reps, [(case, role, base pass probability, branch pass probability)]).
#: A probability pair written as a tuple of scores means "draw one of these scores" (a judge
#: panel mean in thirds) instead of a pass bit.
THIRDS_LOW = (0.0, 1 / 3, 1 / 3, 2 / 3)
THIRDS_HIGH = (1 / 3, 2 / 3, 2 / 3, 1.0)
DESIGN = {
    "syn-01-clear-gain": (5, [
        ("f1", "finding", 0.1, 0.95), ("f2", "finding", 0.2, 0.9), ("f3", "finding", 0.0, 0.9),
        ("f4", "finding", 0.3, 1.0), ("c1", "control", 1.0, 1.0), ("c2", "control", 0.95, 0.95),
    ]),
    "syn-02-no-change": (5, [
        ("f1", "finding", 0.5, 0.5), ("f2", "finding", 0.4, 0.4), ("f3", "finding", 0.6, 0.6),
        ("c1", "control", 1.0, 1.0),
    ]),
    "syn-03-gain-control-drops": (5, [
        ("f1", "finding", 0.1, 1.0), ("f2", "finding", 0.0, 0.9), ("f3", "finding", 0.2, 1.0),
        ("f4", "finding", 0.1, 0.9), ("c1", "control", 1.0, 0.2), ("c2", "control", 1.0, 1.0),
    ]),
    "syn-04-small-gain": (3, [
        ("f1", "finding", 0.4, 0.6), ("f2", "finding", 0.5, 0.6), ("c1", "control", 0.9, 0.9),
    ]),
    "syn-05-loss": (5, [
        ("f1", "finding", 0.9, 0.1), ("f2", "finding", 1.0, 0.2), ("f3", "finding", 0.8, 0.0),
        ("f4", "finding", 0.9, 0.2), ("c1", "control", 1.0, 1.0),
    ]),
    "syn-06-judge-scores-no-roles": (4, [
        ("a1", "other", THIRDS_LOW, THIRDS_HIGH), ("a2", "other", THIRDS_LOW, THIRDS_HIGH),
        ("a3", "other", THIRDS_LOW, THIRDS_HIGH), ("a4", "other", THIRDS_LOW, THIRDS_LOW),
    ]),
}  # fmt: skip


def _draw(p, rng) -> float:
    if isinstance(p, tuple):
        return round(rng.choice(p), 4)
    return 1.0 if rng.random() < p else 0.0


def pairs_csv() -> str:
    rng = random.Random(SYNTH_SEED)
    buf = io.StringIO()
    w = csv.writer(buf, lineterminator="\n")
    w.writerow(["experiment_id", "case_id", "case_role", "rep", "base_score", "branch_score"])
    for exp, (reps, cases) in DESIGN.items():
        for case, role, pa, pb in cases:
            for rep in range(1, reps + 1):
                w.writerow([exp, case, role, rep, f"{_draw(pa, rng):g}", f"{_draw(pb, rng):g}"])
    return buf.getvalue()


def expected(pairs_path: Path = PAIRS) -> dict:
    data = load_pairs(pairs_path)
    res = analyse(data, n_boot=N_BOOT)
    fw = false_win_study(data, power_on=res["accepted"], power_n_boot=N_BOOT, **FALSE_WIN)
    return {"analyse": res, "false_win": fw}


def _dump(obj: dict) -> str:
    return json.dumps(obj, indent=1, sort_keys=True) + "\n"


def write() -> None:
    HERE.mkdir(exist_ok=True)
    PAIRS.write_text(pairs_csv())
    EXPECTED.write_text(_dump(expected()))


def check() -> list[str]:
    """Mismatches between the shipped example files and what the code regenerates."""
    bad = []
    if not PAIRS.is_file() or PAIRS.read_text() != pairs_csv():
        bad.append(f"{PAIRS.name}: differs from the seeded generator")
        return bad
    want = json.loads(EXPECTED.read_text()) if EXPECTED.is_file() else None
    got = json.loads(_dump(expected()))
    bad += [f"{EXPECTED.name}: {d}" for d in diff(want, got)]
    return bad


def diff(want, got, path: str = "", tol: float = 1e-9) -> list[str]:
    """Paths where two JSON values differ (numbers compared within ``tol``)."""
    if isinstance(want, dict) and isinstance(got, dict):
        out = [f"{path}/{k}: only in one" for k in sorted(set(want) ^ set(got))]
        for k in sorted(set(want) & set(got)):
            out += diff(want[k], got[k], f"{path}/{k}", tol)
        return out
    if isinstance(want, list) and isinstance(got, list) and len(want) == len(got):
        return [d for i, (w, g) in enumerate(zip(want, got)) for d in diff(w, g, f"{path}[{i}]", tol)]
    num = (int, float)
    if isinstance(want, num) and isinstance(got, num) and not isinstance(want, bool) and not isinstance(got, bool):
        return [] if abs(want - got) <= tol else [f"{path}: {want} != {got}"]
    return [] if want == got else [f"{path}: {want!r} != {got!r}"]
