"""Rerun the paper's benchmark-level pilot analysis (explore-then-commit from a small labeled pilot) from the ledger.

    python examples/reproduce_pilot.py            # writes examples/pilot_results.json and prints the summary

`pilot.py` is the analysis script used for the paper, unchanged; this wrapper only builds its input table.
"""
import runpy
from pathlib import Path

import pandas as pd

HERE = Path(__file__).resolve().parent
df = pd.read_parquet(HERE.parent / "ledger/executions.parquet")
df = df[(df.budget == "Default") & df.harness.isin(["H1", "H2", "H3"])].copy()
df["model"] = df.model.replace({"GPT-5.6": "GPT-5.6-sol"})
df["tokens"] = df.total_tokens.astype(float)
for col in ("hard", "em", "simpleqa_regrade"):  # pilot.py reads the native score from one of these by benchmark
    df[col] = df.score
cols = ["model", "harness", "benchmark", "skill", "repeat", "task_id", "tokens", "hard", "em", "simpleqa_regrade"]
df[cols].to_csv(HERE / "records_h123.csv.gz", index=False)
runpy.run_path(str(HERE / "pilot.py"), run_name="__main__")
