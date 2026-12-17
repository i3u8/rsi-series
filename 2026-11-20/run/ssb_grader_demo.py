"""Run SkillOpt-Lite's SpreadsheetBench grader (commit 4cb4eee) on three answer files."""
import importlib.util, os, shutil, subprocess, sys
import openpyxl

spec = importlib.util.spec_from_file_location(
    "ssb_eval", "SkillOpt-Lite/skillopt/envs/spreadsheetbench/evaluator.py")
ev = importlib.util.module_from_spec(spec); spec.loader.exec_module(ev)

os.makedirs("ssb", exist_ok=True)
def book(path, d4):
    wb = openpyxl.Workbook(); ws = wb.active; ws.title = "Sheet1"
    for i, v in enumerate([12, 30, 58], start=1):
        ws[f"A{i}"] = v
    ws["D4"] = d4
    wb.save(path)

book("ssb/gold.xlsx", 100)                 # gold answer: D4 = 100
book("ssb/pred_formula.xlsx", "=SUM(A1:A3)")  # correct formula, as Excel users write it
book("ssb/pred_literal.xlsx", 100)          # literal value written by the agent

# LibreOffice recalculation, as the official SpreadsheetBench evaluation does
os.makedirs("ssb/recalc", exist_ok=True)
subprocess.run(["soffice", "--headless", "--convert-to", "xlsx", "--outdir", "ssb/recalc",
                "ssb/pred_formula.xlsx"], check=True, capture_output=True)

for name in ["pred_formula.xlsx", "pred_literal.xlsx", "recalc/pred_formula.xlsx"]:
    ok, msg = ev.compare_workbooks("ssb/gold.xlsx", f"ssb/{name}", "Sheet1!D4")
    raw = openpyxl.load_workbook(f"ssb/{name}")["Sheet1"]["D4"].value
    print(f"{name:26s} cell D4 = {raw!r:15}  grader: {'PASS' if ok else 'FAIL'}  {msg}")
