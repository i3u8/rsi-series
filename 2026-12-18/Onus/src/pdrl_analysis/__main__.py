"""``python -m pdrl_analysis``: analyse a pairs file, run the false-win simulator, read suite
gains at the change level, or rebuild and check the synthetic example. $0, offline, standard
library only."""

from __future__ import annotations

import argparse
import csv
import json
import sys
from pathlib import Path

from pdrl_analysis import synthetic
from pdrl_analysis.false_win import false_win_study
from pdrl_analysis.paired import N_BOOT, SEED, TOLERANCE, analyse, load_pairs
from pdrl_analysis.suites import CLUSTER_SEED, suite_cluster_reading


def _emit(obj: dict, out: str | None) -> None:
    text = json.dumps(obj, indent=1, sort_keys=True) + "\n"
    if out:
        Path(out).write_text(text)
        print(f"wrote {out}")
    else:
        sys.stdout.write(text)


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(prog="python -m pdrl_analysis", description=__doc__)
    sub = ap.add_subparsers(dest="cmd", required=True)

    def common(p):
        p.add_argument("--pairs", required=True, help="pairs CSV (README.md, Input schema)")
        p.add_argument("--n-boot", type=int, default=None)
        p.add_argument("--seed", type=int, default=SEED)
        p.add_argument("--tolerance", type=float, default=TOLERANCE, help="control margin")
        p.add_argument("--out", help="write the JSON here instead of stdout")

    a = sub.add_parser("analyse", help="per-experiment delta, 95% CI, permutation p, accept rule")
    common(a)
    f = sub.add_parser("false-win", help="naive keep-best-of-k vs propose / dispose on nulls")
    common(f)
    f.add_argument("--n-sim", type=int, default=400, help="simulations per experiment")
    f.add_argument("--ks", default="1,4,8", help="candidate counts, comma-separated")
    f.add_argument(
        "--power-on",
        default="",
        help="'accepted' (experiments the accept rule accepts) or comma-separated experiment "
        "ids: also report each rule's power on their real data",
    )
    s = sub.add_parser("suites", help="change-level suite reading (bootstrap + sign-flip over changes)")
    s.add_argument("--gains", required=True,
                   help="CSV with columns suite, change_id, gain (one row per experiment, round order)")
    s.add_argument("--per-change", choices=("last", "mean"), default="last")
    s.add_argument("--n-boot", type=int, default=10000)
    s.add_argument("--seed", type=int, default=CLUSTER_SEED)
    s.add_argument("--out", help="write the JSON here instead of stdout")
    e = sub.add_parser("example", help="the synthetic example: rebuild it, or --check it")
    e.add_argument("--check", action="store_true", help="exit 1 unless the shipped files match")
    args = ap.parse_args(argv)

    if args.cmd == "example":
        if args.check:
            bad = synthetic.check()
            for line in bad:
                print(f"MISMATCH {line}")
            print("synthetic example: " + ("MISMATCH" if bad else "regenerated files match"))
            return 1 if bad else 0
        synthetic.write()
        print(f"wrote {synthetic.PAIRS} and {synthetic.EXPECTED}")
        return 0
    if args.cmd == "suites":
        try:
            with open(args.gains, newline="") as fh:
                rows = [
                    {**r, "gain": None if not (r.get("gain") or "").strip() else r["gain"]}
                    for r in csv.DictReader(fh)
                ]
            res = suite_cluster_reading(rows, per_change=args.per_change, n_boot=args.n_boot,
                                        seed=args.seed)  # fmt: skip
        except (OSError, ValueError) as err:
            print(f"error: {err}", file=sys.stderr)
            return 2
        _emit(res, args.out)
        return 0
    if args.n_boot is not None and args.n_boot < 1:  # 0 is not "use the default"
        print("error: --n-boot must be >= 1", file=sys.stderr)
        return 2
    if args.cmd == "false-win" and args.n_sim < 1:
        print("error: --n-sim must be >= 1", file=sys.stderr)
        return 2
    try:
        data = load_pairs(args.pairs)
    except (OSError, ValueError) as err:
        print(f"error: {err}", file=sys.stderr)
        return 2
    if args.cmd == "analyse":
        n_boot = N_BOOT if args.n_boot is None else args.n_boot
        _emit(analyse(data, n_boot=n_boot, seed=args.seed, tolerance=args.tolerance), args.out)
        return 0
    ks = tuple(int(x) for x in args.ks.split(",") if x.strip())
    power = args.power_on.strip()
    # the experiments --power-on accepted names are the ones `analyse` accepts with the same
    # flags, and the power part re-reads their real data at that same bootstrap count
    sel_boot = N_BOOT if args.n_boot is None else args.n_boot
    if power == "accepted":
        ids = analyse(data, n_boot=sel_boot, seed=args.seed, tolerance=args.tolerance)["accepted"]
    else:
        ids = [x.strip() for x in power.split(",") if x.strip()]
    res = false_win_study(
        data, n_sim=args.n_sim, n_boot=1000 if args.n_boot is None else args.n_boot, ks=ks,
        seed=args.seed, tolerance=args.tolerance, power_on=ids, power_n_boot=sel_boot,
    )  # fmt: skip
    _emit(res, args.out)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
