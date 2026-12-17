"""Run SealedLoop's own keep-or-roll-back test (sealedloop.gate_path, commit ce76572) on paired task outcomes
from the arXiv:2611.29290 ledger. Candidate = a skill, current = NoSkill, same model / benchmark / harness H1 / repeat 1.
No model calls; both packages and datasets are public."""
import json, re, sys, time, numpy as np, pandas as pd
from math import erf, sqrt
from sealedloop import GateConfig, gate_path
df = pd.read_parquet("../hf/ledger/executions.parquet")
D = df[(df.budget == "Default") & (df.harness == "H1") & (df.repeat == 1)]
SRC = "/workspace/rsi-series/2026-11-20/run/SkillOpt-Lite/data/ablation_splits/livemathematicianbench/2-2-6_seed42"
PAT = re.compile(r"stronger result can be proven", re.I)
has = {it["id"]: any(PAT.search(c["text"]) for c in it["choices"])
       for sp in ("train", "val", "test") for it in json.load(open(f"{SRC}/{sp}/items.json"))}

def pairs(model, bench, cand, mask=None):
    x = D[(D.model == model) & (D.benchmark == bench)].pivot_table(index="task_id", columns="skill", values="score")
    if mask is not None: x = x[x.index.map(mask)]
    x = x[[cand, "NoSkill"]].dropna()
    return x[cand].values, x["NoSkill"].values

rng = np.random.default_rng(20261127)
def run(label, new, old, orders=100):
    cfg = GateConfig(alpha=0.05, budget=len(new), min_n=10, score_range=(0.0, 1.0))
    dec, stop = [], []
    for _ in range(orders):
        p = rng.permutation(len(new)); r = gate_path(new[p], old[p], cfg)
        dec.append(r.decision); stop.append(r.stopped_at or len(new))
    keep = dec.count("accept")
    top = max(set(dec), key=dec.count)
    print(f"  {label:52s} n={len(new):3d} gain={100*(new-old).mean():+6.1f} | keep {keep:3d}/{orders}"
          f" | modal decision {top:<20s} median items read {int(np.median(stop))}")

print("[A] SealedLoop gate (alpha=0.05, min_n=10, budget=all items), 100 random item orders each")
run("Qwen3.5-9B LiveMath Trace2Skill, all 124 items", *pairs("Qwen3.5-9B", "LiveMath", "Trace2Skill"))
run("  only the 53 items WITH the meta-option", *pairs("Qwen3.5-9B", "LiveMath", "Trace2Skill", lambda t: has[t]))
run("  only the 71 items WITHOUT it", *pairs("Qwen3.5-9B", "LiveMath", "Trace2Skill", lambda t: not has[t]))
run("GPT-5.6-sol Hotpot Context SkillOpt (Qwen-built)", *pairs("GPT-5.6", "Hotpot Context", "SkillOpt"))
run("Qwen3.5-9B UCSB SOP SkillOpt (adds missing check)", *pairs("Qwen3.5-9B", "UCSB SOP", "SkillOpt"))

def naive_peek(d, every=10, alpha=0.05):
    for t in range(every, len(d) + 1, every):
        x = d[:t]; s = x.std(ddof=1)
        if s == 0: continue
        if 0.5 * (1 - erf(x.mean() / (s / sqrt(t)) / sqrt(2))) < alpha: return True
    return False

print("\n[B] No-gain null: real paired differences with random sign flips (1000 sims each)")
for (m, b, s) in [("Qwen3.5-9B", "Hotpot FullWiki", "Direct"), ("Qwen3.5-9B", "Spreadsheet", "Trace2Skill")]:
    new, old = pairs(m, b, s); d0 = new - old
    cfg = GateConfig(alpha=0.05, budget=len(d0), min_n=10, score_range=(0.0, 1.0))
    nn = ng = 0
    for _ in range(1000):
        p = rng.permutation(len(d0)); flip = rng.random(len(d0)) < 0.5
        n2, o2 = np.where(flip, old[p], new[p]), np.where(flip, new[p], old[p])
        nn += naive_peek(n2 - o2); ng += gate_path(n2, o2, cfg).keep
    print(f"  {m} {b} {s} (n={len(d0)}): t-test re-read every 10 items keeps {nn/10:4.1f}% | SealedLoop gate keeps {ng/10:4.1f}% (alpha 5%)")
