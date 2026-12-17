"""Build the public instance-level ledger and root-cause labels from the frozen internal export.

Only structured fields are kept: identifiers, factors, native score, outcome, and categorical root labels.
Free text (judge rationales, model responses, gold answers, evidence paths, internal file paths) is dropped.
"""
import collections
import gzip
import json
import statistics
import sys
from pathlib import Path

import pandas as pd

SRC_ROOT = Path(sys.argv[1])
OUT = Path(sys.argv[2])
EXPORT = SRC_ROOT / "iclr_paper/paper1_senior_researcher_20260912/report/data/all_sample_root_cause_data.json"
MATRIX = SRC_ROOT / "iclr_paper/paper1_senior_researcher_20260912/report/data/complete_matrices.json"
PAPER_ROOTS = SRC_ROOT / "iclr_paper/eval/20260923/agentrx_paper_source_full/results/merged_source_roots.jsonl.gz"

d = json.load(open(EXPORT))
rows, labels = [], []
for r in d["records"]:
    rows.append({k: r[k] for k in ("execution_id", "benchmark", "task_id", "model", "skill", "harness", "budget",
                                   "repeat", "score")} | {"success": r["observed_outcome"] == "success"})
    if r["observed_outcome"] != "failure":
        continue
    rc = r["root_cause"]
    se, pi = rc.get("strict_evidence") or {}, rc.get("probable_inference") or {}
    sj, lm = rc.get("stratified_agentrx_judge") or {}, rc.get("livemath_three_root") or {}
    labels.append({
        "execution_id": r["execution_id"],
        "strict_primary_root": se.get("primary_root"),
        "strict_root_tier": se.get("root_tier"),
        "strict_critical_step": se.get("critical_step"),
        "probable_primary_root": pi.get("probable_primary_root"),
        "probable_inference_tier": pi.get("inference_tier"),
        "probable_decision_rule": pi.get("decision_rule"),
        "judge_root": sj.get("paper1_root"),
        "judge_sampling_weight": sj.get("sampling_weight"),
        "livemath_three_root": lm.get("best_root"),
    })
del d

ledger = pd.DataFrame(rows)
ledger["diagnostic_h4"] = ledger["harness"] == "H4"
OUT.joinpath("ledger").mkdir(parents=True, exist_ok=True)
OUT.joinpath("labels").mkdir(parents=True, exist_ok=True)
ledger.to_parquet(OUT / "ledger/executions.parquet", index=False)
pd.DataFrame(labels).to_parquet(OUT / "labels/root_cause_all_failures.parquet", index=False)

# Root labels used in the paper's root-conditioned analyses: failed NoSkill + H1 + Medium executions, repeat 1.
src = [json.loads(line) for line in gzip.open(PAPER_ROOTS)]
cohort = pd.DataFrame([{"benchmark": s["benchmark"], "task_id": s["task_id"], "model": s["model"],
                        "source_score": s["source_score"], "root": s["frozen_root"],
                        "root_origin": s["candidate_root_origin"]} for s in src])
base = ledger[(ledger.skill == "NoSkill") & (ledger.harness == "H1") & (ledger.budget == "Medium")
              & (ledger.repeat == 1)][["model", "benchmark", "task_id", "execution_id", "score"]]
cohort = cohort.merge(base, on=["model", "benchmark", "task_id"], how="left", validate="one_to_one")
assert cohort.execution_id.notna().all() and (cohort.score == cohort.source_score).all()
cohort = cohort.drop(columns="score")[["execution_id", "benchmark", "task_id", "model", "source_score", "root",
                                       "root_origin"]]
cohort.to_parquet(OUT / "labels/root_cause_paper_source_cohort.parquet", index=False)

# Check: recompute every complete matrix cell (mean of repeat means) from the ledger.
m = json.load(open(MATRIX))["matrices"]
g = ledger.groupby(["model", "benchmark", "skill", "harness", "budget", "repeat"])["score"].mean()
checked, bad = 0, []
for model, bm in m.items():
    for bench, b in bm.items():
        for skill, hs in b["cells"].items():
            for h, bs in hs.items():
                for budget, cell in bs.items():
                    if cell.get("status") != "complete":
                        continue
                    reps = [g.get((model, bench, skill, h, budget, rp["repeat"])) for rp in cell["repeats"]]
                    for rp, v in zip(cell["repeats"], reps):
                        checked += 1
                        if v is None or abs(v - rp["performance"]) > 1e-9:
                            bad.append((model, bench, skill, h, budget, rp["repeat"], v, rp["performance"]))
print("rows", len(ledger), "failure labels", len(labels), "paper cohort", len(src))
print("repeat cells checked", checked, "mismatches", len(bad))
for x in bad[:15]:
    print(x)
print(collections.Counter(x[1] for x in bad))
