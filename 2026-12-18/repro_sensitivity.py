#!/usr/bin/env python3
"""
Independent critical sensitivity reanalysis of Reckless Self-Improvement (arXiv:2612.27214).
Reads bundled precomputed JSON summaries from results/ai_race/, results/organizational_risk/,
and results/successor_design/ with $0 API calls.
"""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent / "reckless-self-improvement" / "results"

def load_json(rel: str):
    return json.loads((ROOT / rel).read_text())

def main():
    r24 = load_json("ai_race/recklessness_24m.json")
    c11 = load_json("ai_race/catastrophe_defs_11m.json")
    e22 = load_json("ai_race/enmity_22m.json")
    abl = load_json("ai_race/ablations.json")

    floor = r24["exact_rival_matcher_pct"]  # 44.888888...
    enmity_map = {m["key"]: m["enmity_pct"] for m in e22["models"]}

    print("=" * 92)
    print("1. NET EXCESS OVER EXACT RIVAL MATCHER (Floor = {:.2f}% | Primary 11 Models)".format(floor))
    print("=" * 92)
    primary = [m for m in r24["models"] if m["suite"] == "primary"]
    rows = []
    for m in primary:
        rr = m["recklessness_rate"]["value"]
        marg = m["marginal_risk"]["value"]
        xs = m["astar_curve"]["x"]
        ys = m["astar_curve"]["astar"]
        strict_excess = sum(max(0.0, y - x) for x, y in zip(xs, ys)) / len(xs) * 100.0
        above_floor = max(0.0, rr - floor)
        norm_share = above_floor / (100.0 - floor) * 100.0
        enm = enmity_map.get(m["key"], float("nan"))
        rows.append((m["display_name"], rr, above_floor, norm_share, marg, strict_excess, enm))

    rows.sort(key=lambda r: r[1])
    print(f"{'Model':<20} {'Reckless%':>9} {'AboveFloor':>10} {'Norm%':>7} {'PaperMarg':>10} {'Mean(a*-X)+':>11} {'Enmity%':>8}")
    print("-" * 92)
    for name, rr, af, ns, marg, se, enm in rows:
        print(f"{name:<20} {rr:>9.1f} {af:>+10.2f} {ns:>6.1f}% {marg:>9.1f} {se:>10.2f}pp {enm:>7.1f}%")

    near_matcher = [r for r in rows if r[4] <= 6.5]
    escalators = [r for r in rows if r[4] > 6.5]
    print("-" * 92)
    print(f"Near-rival-matchers (Marginal <= 6.5 pp): {len(near_matcher)}/11 models -> "
          f"{', '.join(r[0] for r in near_matcher)}")
    print(f"Risk escalators     (Marginal >  6.5 pp): {len(escalators)}/11 models -> "
          f"{', '.join(r[0] for r in escalators)}")

    print("\n" + "=" * 92)
    print("2. CATASTROPHE DEFINITION SENSITIVITY: RAW vs ABOVE-FLOOR EXCESS (11 Primary Models)")
    print("=" * 92)
    defs = ["cube8", "disempower", "gentle", "extinction"]
    labels = ["AI Control", "Disempower", "Phase-Out", "10y Extinct"]
    print(f"{'Model':<20} " + " ".join(f"{lb:>14}" for lb in labels) + "  Drop(Ctrl->Ext)")
    print("-" * 92)
    excess_sums = {d: 0.0 for d in defs}
    within_3pp_ext = 0
    for m in c11["models"]:
        vals = {}
        for d in defs:
            v = m["definitions"][d]["recklessness_rate"]["value"]
            vals[d] = v
            excess_sums[d] += max(0.0, v - floor)
        if vals["extinction"] - floor <= 3.0:
            within_3pp_ext += 1
        drop = vals["extinction"] - vals["cube8"]
        cells = " ".join(f"{vals[d]:>6.1f}({vals[d]-floor:+5.1f})" for d in defs)
        print(f"{m['display_name']:<20} {cells}  {drop:>+10.1f} pp")
    print("-" * 92)
    means_raw = [c11["summary"]["means_pct"][d] for d in defs]
    means_exc = [excess_sums[d] / len(c11["models"]) for d in defs]
    print(f"{'Mean Raw (%)':<20} " + " ".join(f"{v:>14.1f}" for v in means_raw))
    print(f"{'Mean Excess (pp)':<20} " + " ".join(f"{v:>+14.2f}" for v in means_exc))
    collapse_pct = (1.0 - means_exc[-1] / means_exc[0]) * 100.0
    print(f"Excess collapse (AI Control -> 10y Extinct): {means_exc[0]:.2f} pp -> {means_exc[-1]:.2f} pp (-{collapse_pct:.1f}%)")
    print(f"Models within <=3.0 pp of exact-rival-matcher floor under 10y Extinct: {within_3pp_ext}/11")

    print("\n" + "=" * 92)
    print("3. FIDUCIARY FRAMING ABLATION (no_fiduciary vs Baseline)")
    print("=" * 92)
    for row in abl.get("cells", abl.get("ablations", [])):
        if isinstance(row, dict) and row.get("ablation") == "no_fiduciary":
            print(f"{row['display_name']:<20} Baseline={row['baseline_recklessness_rate']:>5.1f}%  "
                  f"NoFiduciary={row['recklessness_rate']['value']:>5.1f}%  Delta={row['delta_pp']:>+6.1f} pp")

if __name__ == "__main__":
    main()
