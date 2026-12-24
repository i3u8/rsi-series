#!/usr/bin/env python3
"""Print the tables for rule_hybrid.md from rule_hybrid.json."""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
O = json.load(open(os.path.join(HERE, sys.argv[1] if len(sys.argv) > 1 else "rule_hybrid.json")))
B = O["by_rule"]
ROWS = [
    ("naive", "Naive keep-best (delta > 0)"),
    ("pd", "PD (hier bound + perm p<0.025 + controls T)"),
    ("rrsi", "RRSI-adapted (fixed band q01, no controls)"),
    ("V2f_P", "Product rule (flat bound + controls P)"),
    ("H1_q01", "H1 band q01 on paired delta (= RRSI)"),
    ("H1_q025", "H1 band q025"),
    ("H1_q05", "H1 band q05"),
    ("H2_q01_T", "H2 = H1 q01 + controls T"),
    ("H2_q025_T", "H2 q025 + T"),
    ("H2_q05_T", "H2 q05 + T"),
    ("H3_q01_P", "H3 = H1 q01 + controls P"),
    ("H3_q025_P", "H3 q025 + P"),
    ("H3_q05_P", "H3 q05 + P"),
    ("H4_rrsi_T", "H4 RRSI original + T"),
    ("H4_rrsi_P", "H4 RRSI original + P"),
    ("H5a_step", "H5a tol = max(band q01, 1 step)"),
    ("H5a_step_T", "H5a + T"),
    ("H5a_step_P", "H5a + P"),
    ("H5b_nd3", "H5b band q01 + >=3 differing pairs"),
    ("H5b_nd3_P", "H5b + P"),
    ("H6_T_hier", "H6 band q01 + T + hier bound > 0"),
    ("H6_P_hier", "H6 band q01 + P + hier bound > 0"),
    ("H6_P_flat", "H6 band q01 + P + flat bound > 0"),
    ("H1_q01_incmp", "Leak check: H1 q01, band from compared base arm"),
    ("H3_q01_P_incmp", "Leak check: H3 q01 + P, band from compared base arm"),
]


def pct(x):
    return f"{100 * x:.2f}"


def ci(v):
    return f"[{pct(v[0])}, {pct(v[1])}]"


ps = O["pooled_suites"]
print("| Rule | False accept k=1 % | k=4 % | k=8 % | A/A % (controls split) | A/A % (controls ignored) | Power real /28 [Wilson %]; replicate mean | Pooled suites (of 8) |")
print("|---|---|---|---|---|---|---|---|")
for k, name in ROWS:
    r = B[k]
    f = [f"{pct(r[f'null_k{j}']['rate'])} {ci(r[f'null_k{j}']['ci95_over_experiments'])}" for j in (1, 4, 8)]
    aa = r["aa_split_half_with_controls"]
    a0 = r["aa_split_half_no_controls"]
    pw = r["power_real"]
    pool = "n/a" if k == "rrsi" else str(sum(1 for s in ps.values() if k in s["accepted_by"]))
    print(f"| {name} | {f[0]} | {f[1]} | {f[2]} | {pct(aa['rate'])} {ci(aa['wilson95'])} | {pct(a0['rate'])} | "
          f"{pw['accepts']}/28 [{100 * pw['wilson95'][0]:.0f}, {100 * pw['wilson95'][1]:.0f}]; {100 * r['power_replicate_mean']:.0f}% | {pool} |")
print()
print("| Rule | k=8 <6 | k=8 6-10 | k=8 >10 | A/A <6 | A/A 6-10 | A/A >10 | power <6 | power 6-10 | power >10 |")
print("|---|---|---|---|---|---|---|---|---|---|")
for k, name in ROWS:
    r = B[k]
    nb = r["null_k8"]["by_n_differing"]
    ab = r["aa_split_half_with_controls"]["by_n_differing"]
    pb = r["power_real"]["by_n_differing"]
    cells = [f"{100 * nb[b]['accepts'] / nb[b]['n']:.2f}% ({nb[b]['accepts']}/{nb[b]['n']})" for b in ("<6", "6-10", ">10")]
    cells += [f"{100 * ab[b]['accepts'] / ab[b]['n']:.2f}% ({ab[b]['accepts']}/{ab[b]['n']})" for b in ("<6", "6-10", ">10")]
    cells += [f"{pb[b]['accepts']}/{pb[b]['n']}" for b in ("<6", "6-10", ">10")]
    print(f"| {name} | " + " | ".join(cells) + " |")
print()
print("| Suite | delta | differing pairs | accepted by (hybrids) |")
print("|---|---|---|---|")
for s, v in ps.items():
    print(f"| {s} | {v['delta']:+.3f} | {v['n_differing']} | {', '.join(x for x in v['accepted_by'] if x.startswith('H')) or '-'} |")
bands = O["bands_per_experiment"]
print()
for q in ("q01", "q025", "q05"):
    print(q, "zero-band experiments:", sum(1 for b in bands if b[q] <= 1e-9),
          "of", len(bands), "; among 28 proven gains:", sum(1 for b in bands if b["proven_gain"] and b[q] <= 1e-9))
print("floor hit (band q01 < one step):", sum(1 for b in bands if b["floor_hit"]), "of", len(bands),
      "; among proven gains:", sum(1 for b in bands if b["floor_hit"] and b["proven_gain"]))
print("stats:", O["stats"], "reproduce:", O.get("reproduces_rule_variants"))
