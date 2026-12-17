"""Audit the public ledger of arXiv:2611.29290 (Which Failure Does an Intervention Repair?).
No model calls. Inputs: HF ledger + LiveMathematicianBench items (choices) from SkillOpt-Lite's public split."""
import json, re, numpy as np, pandas as pd
df = pd.read_parquet("../hf/ledger/executions.parquet")
MAIN = ["Spreadsheet","LiveMath","UCSB SOP","Amazon","SimpleQA","SQuAD","Hotpot Context","Hotpot FullWiki"]
print(f"[0] ledger rows = {len(df):,}; Default-budget rows = {(df.budget=='Default').sum():,}; H4 (diagnostic) rows = {df.diagnostic_h4.sum():,}")
D = df[(df.budget=="Default") & df.harness.isin(["H0","H1","H2","H3"])]

def cell(sub):  # paper's definition: mean over repeats of per-repeat mean
    return sub.groupby("repeat").score.mean().mean()*100

# [1] opening case
h = D[(D.benchmark=="Hotpot Context") & (D.model=="GPT-5.6")]
print("\n[1] Hotpot Context, GPT-5.6-sol, skill built on Qwen3.5-9B")
for s in ["NoSkill","SkillOpt"]:
    print(f"    {s:9s}", "  ".join(f"{hh}={cell(h[(h.skill==s)&(h.harness==hh)]):5.1f}" for hh in ["H0","H1","H2","H3"]))

# [2] LiveMath recurring-option split
SRC = "/workspace/rsi-series/2026-11-20/run/SkillOpt-Lite/data/ablation_splits/livemathematicianbench/2-2-6_seed42"
PAT = re.compile(r"stronger result can be proven", re.I)
opt = {}
for sp in ("train","val","test"):
    for it in json.load(open(f"{SRC}/{sp}/items.json")):
        hit = [c for c in it["choices"] if PAT.search(c["text"])]
        opt[it["id"]] = (bool(hit), bool(hit) and it["correct_choice"]["label"] == hit[0]["label"])
L = D[D.benchmark=="LiveMath"].copy()
ids = L.task_id.unique()
L["has_opt"] = L.task_id.map(lambda t: opt[t][0])
n_has = sum(opt[t][0] for t in ids); n_ok = sum(opt[t][1] for t in ids)
print(f"\n[2] LiveMath test items in ledger = {len(ids)}; matched to item text = {sum(t in opt for t in ids)}; "
      f"with 'stronger result' option = {n_has}; option is the gold answer in {n_ok}/{n_has}")
print("    accuracy (%) averaged over H0-H3, 3 repeats:   with-option | without-option | all")
for m in ["Qwen3.5-9B","Sonnet 4.6","Sonnet 5","GPT-5.6"]:
    for s in ["NoSkill","SkillOpt","Trace2Skill"]:
        x = L[(L.model==m)&(L.skill==s)]
        a, b = x[x.has_opt].score.mean()*100, x[~x.has_opt].score.mean()*100
        print(f"    {m:10s} {s:11s} {a:6.1f} | {b:6.1f} | {x.score.mean()*100:5.1f}")

# [3] repeat-to-repeat drift at temperature 0
print("\n[3] same cell, same tasks, temperature 0: how often does a task's score change between repeats?")
g = D[D.benchmark.isin(MAIN)].groupby(["model","benchmark","skill","harness","task_id"]).score
flip = (g.max()-g.min() > 1e-9)
fr = flip.groupby(["model"]).mean()*100
for m, v in fr.items(): print(f"    {m:10s} tasks whose score differs across the 3 repeats: {v:4.1f}%")
rep = D[D.benchmark.isin(MAIN)].groupby(["model","benchmark","skill","harness","repeat"]).score.mean()*100
sd = rep.groupby(["model","benchmark","skill","harness"]).std()
print(f"    cell-level SD of the 3 repeat means: median {sd.median():.2f} pts, 90th pct {sd.quantile(.9):.2f} pts, max {sd.max():.2f}")

# [4] skill vs NoSkill, paired by task, instance-cluster bootstrap
rng = np.random.default_rng(20261127)
rows = []
T = D[D.benchmark.isin(MAIN)].groupby(["model","benchmark","skill","harness","task_id"]).score.mean().unstack("skill")
for (m,b,hh), sub in T.groupby(level=["model","benchmark","harness"]):
    for s in ["Direct","SkillOpt","Trace2Skill"]:
        d = (sub[s]-sub["NoSkill"]).dropna().values*100
        bs = rng.integers(0, len(d), (2000, len(d)))
        lo, hi = np.percentile(d[bs].mean(1), [2.5, 97.5])
        rows.append(dict(model=m, bench=b, harness=hh, skill=s, delta=d.mean(), lo=lo, hi=hi, n=len(d)))
R = pd.DataFrame(rows)
R["verdict"] = np.where(R.lo>0, "gain", np.where(R.hi<0, "loss", "unresolved"))
print(f"\n[4] {len(R)} skill-vs-NoSkill contrasts (3 skills x 4 models x 8 benchmarks x H0-H3), paired 95% bootstrap CI")
print(pd.crosstab(R.skill, R.verdict, margins=True).to_string())
R["own"] = np.where(R.model=="Qwen3.5-9B", "built-on model (Qwen3.5-9B)", "transferred (3 API models)")
print("\n    by target model:")
print(pd.crosstab(R.own, R.verdict, margins=False).to_string())
print("\n    median |delta| among unresolved: %.2f pts; median CI width among unresolved: %.2f pts" %
      (R[R.verdict=="unresolved"].delta.abs().median(), (R.hi-R.lo)[R.verdict=="unresolved"].median()))
R.to_csv("skill_contrasts.csv", index=False)
