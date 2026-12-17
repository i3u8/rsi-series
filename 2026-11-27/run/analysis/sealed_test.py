"""SealedLoop-style acceptance on real paired outcomes from the arXiv:2611.29290 ledger.
Anytime-valid one-sided test of E[d] > 0 for paired differences d in [-1, 1]:
wealth K_t = prod(1 + lam_i * d_i), lam_i predictable (aGRAPA-style plug-in, clipped to [0, 0.5]);
accept the candidate once K_t >= 1/alpha (Ville's inequality bounds false acceptance by alpha at any stopping time).
Compared with a naive rule: a paired t-test re-run after every 10 tasks, accept at first p < alpha."""
import json, re, numpy as np, pandas as pd
from math import erf, sqrt
ALPHA = 0.05
df = pd.read_parquet("../hf/ledger/executions.parquet")
D = df[(df.budget == "Default") & (df.harness == "H1") & (df.repeat == 1)]

def pairs(model, bench, cand, base="NoSkill", mask=None):
    x = D[(D.model == model) & (D.benchmark == bench)].pivot_table(index="task_id", columns="skill", values="score")
    if mask is not None: x = x[x.index.map(mask)]
    return (x[cand] - x[base]).dropna().values

def betting(d):
    K, m, v, n = 1.0, 0.0, 0.25, 0
    for t, di in enumerate(d, 1):
        lam = min(max(m / (v + m * m), 0.0), 0.5) if n else 0.0
        K *= 1 + lam * di
        if K >= 1 / ALPHA: return t
        n += 1; dm = di - m; m += dm / n; v += (dm * (di - m) - v) / n if n > 1 else 0
    return None

def naive_peek(d, every=10):
    for t in range(every, len(d) + 1, every):
        x = d[:t]; s = x.std(ddof=1)
        if s == 0: continue
        z = x.mean() / (s / sqrt(t))
        if 0.5 * (1 - erf(z / sqrt(2))) < ALPHA: return t
    return None

rng = np.random.default_rng(20261127)
def run(name, d, orders=500):
    acc = [betting(d[rng.permutation(len(d))]) for _ in range(orders)]
    hit = [a for a in acc if a]
    print(f"  {name:58s} n={len(d):3d} mean diff={100*d.mean():+6.1f} pts | accepted in {100*len(hit)/orders:5.1f}% of orders"
          + (f", median {int(np.median(hit))} tasks read" if hit else ""))

SRC = "/workspace/rsi-series/2026-11-20/run/SkillOpt-Lite/data/ablation_splits/livemathematicianbench/2-2-6_seed42"
PAT = re.compile(r"stronger result can be proven", re.I)
has = {it["id"]: any(PAT.search(c["text"]) for c in it["choices"])
       for sp in ("train", "val", "test") for it in json.load(open(f"{SRC}/{sp}/items.json"))}

print("[A] Does the sequential test certify these skill updates? (H1, repeat 1, 500 random task orders, alpha=0.05)")
run("Qwen3.5-9B LiveMath Trace2Skill vs NoSkill, all 124 items", pairs("Qwen3.5-9B", "LiveMath", "Trace2Skill"))
run("  same, only items WITH the 'stronger result' option", pairs("Qwen3.5-9B", "LiveMath", "Trace2Skill", mask=lambda t: has[t]))
run("  same, only items WITHOUT the option", pairs("Qwen3.5-9B", "LiveMath", "Trace2Skill", mask=lambda t: not has[t]))
run("GPT-5.6-sol Hotpot Context SkillOpt vs NoSkill (transfer)", pairs("GPT-5.6", "Hotpot Context", "SkillOpt"))
run("Qwen3.5-9B UCSB SOP SkillOpt vs NoSkill (silent precondition)", pairs("Qwen3.5-9B", "UCSB SOP", "SkillOpt"))

print("\n[B] False acceptance under a no-gain null (signs of real paired differences randomly flipped), 4000 sims each")
for (m, b, s) in [("Qwen3.5-9B", "Hotpot FullWiki", "Direct"), ("Sonnet 5", "SQuAD", "SkillOpt"), ("Qwen3.5-9B", "Spreadsheet", "Trace2Skill")]:
    d0 = pairs(m, b, s); nb = nn = 0
    for _ in range(4000):
        d = d0[rng.permutation(len(d0))] * rng.choice([-1, 1], len(d0))
        nb += betting(d) is not None; nn += naive_peek(d) is not None
    print(f"  {m} {b} {s} (n={len(d0)}): naive t-test peeking every 10 tasks {100*nn/4000:4.1f}%  |  betting test {100*nb/4000:4.1f}%  (nominal {100*ALPHA:.0f}%)")
