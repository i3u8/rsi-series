#!/usr/bin/env python3
"""Reproduce the published PD-RL results at $0 (no model call, no VM, no key).

  check   regenerate every published number under results/ from its saved records and compare
          it with the published files; verify every pinned pre-registration hash; dry-run the
          plan of every shipped config; regenerate the analysis module's synthetic example.
          Exit 1 on any mismatch.
  list    every experiment with its config, pre-registration hash, expected cost and cap, and
          whether it is $0 or paid.

Use through ``bash scripts/reproduce.sh check|list``. Standard library + this repository only.
"""

from __future__ import annotations

import argparse
import collections
import contextlib
import hashlib
import io
import json
import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "src"))

RESULTS = REPO / "results"
CONFIGS = REPO / "src" / "pdrl_loop" / "configs"
ORACLES = RESULTS / "oracle_2026-11-11"
EXT = ("analogcoder",)

#: (config, adapters, cap for the dry run): every shipped config must be here (a test checks).
PLAN_MATRIX = [
    ("screen_claude", ["ext:analogcoder"], 200),
    ("smoke_v2", ["ext:analogcoder"], 50),
    ("full_claude", ["ext:analogcoder"], 400),
    ("full_analogcoder", ["ext:analogcoder"], 120),
    ("paper_analogcoder_claude", ["ext:analogcoder"], 120),
]
#: Text a plan must still print (the numbers a reproduce doc quotes).
PLAN_MUST_PRINT = {
    ("paper_analogcoder_claude", "ext:analogcoder"): [
        "screen 8 + search 8 + A/B 140 + final 190 = 346 runs",
        "cap needed $108.98-$119.83",
    ],
}


class Report:
    def __init__(self) -> None:
        self.rows: list[tuple[str, str, str]] = []

    def add(self, status: str, where: str, msg: str) -> None:
        self.rows.append((status, where, msg))
        print(f"{status:4}  {where}: {msg}", flush=True)

    def eq(self, where: str, what: str, got, want) -> None:
        ok = got == want
        self.add("PASS" if ok else "FAIL", where, f"{what} = {got}" if ok else f"{what}: regenerated {got}, published {want}")

    def has(self, where: str, what: str, text: str, needle: str) -> None:
        ok = needle in text
        self.add("PASS" if ok else "FAIL", where, f"{what}: '{needle}'" if ok else f"{what}: regenerated '{needle}' is not in the published text")

    def count(self, status: str) -> int:
        return sum(1 for s, _w, _m in self.rows if s == status)


def _row_of(readme: str, first_cell: str) -> str:
    """The markdown table row whose first cell is ``first_cell`` ('' when absent)."""
    for line in readme.splitlines():
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if line.lstrip().startswith("|") and cells and cells[0] == first_cell:
            return line
    return ""


# ---- published records ---------------------------------------------------------------------
def check_analogcoder(rep: Report) -> None:
    """results/analogcoder_2026-11-11: every number from runs.csv and model_calls.csv."""
    from pdrl_loop import cli

    where = "results/analogcoder_2026-11-11"
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        rc = cli.main(["rebuild-results", "--published", str(RESULTS / "analogcoder_2026-11-11")])
    out = buf.getvalue()
    tail = out.strip().splitlines()[-1] if out.strip() else "(no output)"
    rep.add("PASS" if rc == 0 else "FAIL", where, f"rebuild-results --published: {tail}")
    if rc != 0:
        print(out)
        return
    # the prose that quotes the run: the regenerated headline must be what the docs say
    line = next((ln for ln in out.splitlines() if ln.startswith("final:")), "")
    spend = next((ln for ln in out.splitlines() if ln.startswith("spend:")), "")
    for doc in ("docs/results/analogcoder_2026-11-11.md", "docs/reproduce/analogcoder_2026-11-11.md",
                "results/analogcoder_2026-11-11/README.md", "README.md"):  # fmt: skip
        text = " ".join((REPO / doc).read_text().split())
        m = re.search(r"H0 ([\d.]+%)\s+H-PD ([\d.]+%)\s+delta ([+-][\d.]+) pp\s+95% CI \[([-\d.]+), ([-\d.]+)\]", line)
        if not m:
            rep.add("FAIL", where, f"cannot read the regenerated final line: {line!r}")
            return
        delta, lo, hi = (float(x) for x in m.groups()[2:])
        rates = [] if doc == "README.md" else [m.group(1), m.group(2)]  # the README quotes the delta only
        for needle in (*rates, f"{delta:+.1f} points", f"{lo:.1f} to {hi:+.1f}"):
            rep.has(doc, "headline", text, needle)
    total = re.search(r"= (\$[\d.]+)\s*$", spend)
    for doc in ("docs/results/analogcoder_2026-11-11.md", "docs/reproduce/analogcoder_2026-11-11.md", "docs/experiments.md"):
        rep.has(doc, "spend", (REPO / doc).read_text(), total.group(1) if total else "(no regenerated spend line)")


def check_oracle_records(rep: Report) -> None:
    """results/oracle_2026-11-11: the README counts from the records.
    Regenerating the records themselves needs the pinned clones and graders (a VM, $0 model)."""
    readme = (ORACLES / "README.md").read_text()
    for b in EXT:
        where = f"results/oracle_2026-11-11/oracle_{b}.json"
        d = json.loads((ORACLES / f"oracle_{b}.json").read_text())
        n, ok = len(d["attempts"]), sum(1 for a in d["attempts"] if a["passed"])
        failed = sorted(a["task_ref"] for a in d["attempts"] if not a["passed"])
        rep.eq(where, "n_candidates / n_pass / failed", [n, ok, failed], [d["n_candidates"], d["n_pass"], sorted(d["failed"])])
        cells = [c.strip() for c in _row_of(readme, f"`oracle_{b}.json`").strip().strip("|").split("|")]
        fail_cell = ", ".join(failed) if b == "analogcoder" else str(len(failed))
        rep.eq(where, "README row", cells[1:], [str(n), str(ok), fail_cell])
    run_copy = json.loads((RESULTS / "analogcoder_2026-11-11" / "oracle_analogcoder.json").read_text())
    pub = json.loads((ORACLES / "oracle_analogcoder.json").read_text())
    rep.eq("results/analogcoder_2026-11-11/oracle_analogcoder.json", "pool of the paper run (pass / failed)",
           [run_copy["n_pass"], sorted(run_copy["failed"])], [pub["n_pass"], sorted(pub["failed"])])  # fmt: skip


def check_preregs(rep: Report) -> None:
    """Every config that pins a pre-registration: the document still has the pinned sha256."""
    from pdrl_loop import cli

    for cfg in sorted(CONFIGS.glob("*.json")):
        c = json.loads(cfg.read_text())
        where = f"src/pdrl_loop/configs/{cfg.name}"
        if "prereg_sha256" not in c:
            continue
        got = hashlib.sha256((REPO / c["prereg_path"]).read_bytes()).hexdigest()
        rep.eq(where, f"sha256 of {c['prereg_path']}", got, c["prereg_sha256"])
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf), contextlib.redirect_stderr(buf):
            rc = cli.main(["prereg-check", "--config", cfg.stem, "--repo", str(REPO)])
        rep.add("PASS" if rc == 0 else "FAIL", where, f"prereg-check exit {rc}")


def _plan(config: str, adapter: str, cap: float, store: Path, extra: tuple = ()):
    argv = [sys.executable, "-m", "pdrl_loop", "run", "--adapter", adapter, "--config", config,
            "--cap-usd", str(cap), "--dry-run", "--runs-root", str(store / f"{config}-{adapter.replace(':', '_')}"), *extra]  # fmt: skip
    argv += ["--oracle-run", str(ORACLES / f"oracle_{adapter[4:]}.json")]
    if config == "smoke_v2":
        argv += ["--model", "claude-opus-5-5"]
    env = {**os.environ, "PYTHONPATH": str(REPO / "src"), "PDRL_REPO": str(REPO)}
    env["EXT_BENCH_ROOT"] = str(store / "_no_clone")  # plan from the published oracle record, never a clone
    p = subprocess.run(argv, capture_output=True, text=True, env=env, cwd=REPO, timeout=600)
    return p.returncode, p.stdout, p.stderr


def check_plans(rep: Report) -> None:
    """The $0 plan (dry run) of every shipped config on every benchmark it is meant for."""
    shipped = {p.stem for p in CONFIGS.glob("*.json")}
    rep.eq("src/pdrl_loop/configs", "configs without a plan check", sorted(shipped - {c for c, _a, _k in PLAN_MATRIX}), [])
    jobs = [(c, a, cap) for c, ads, cap in PLAN_MATRIX for a in ads]
    with tempfile.TemporaryDirectory(prefix="pdrl-repro-") as tmp:
        with ThreadPoolExecutor(max_workers=min(4, os.cpu_count() or 1)) as ex:
            results = list(ex.map(lambda j: _plan(*j, Path(tmp)), jobs))
    for (config, adapter, cap), (rc, out, err) in zip(jobs, results):
        where = f"plan {config} {adapter}"
        ok = rc == 0 and "DRY RUN ($0, no agent run, no model call)" in out and f"dataset={adapter}" in out
        line = next((ln for ln in out.splitlines() if ln.startswith("expected :")), "")
        rep.add("PASS" if ok else "FAIL", where, (line or "dry run ok") if ok else f"exit {rc}: {(err or out).strip()[-300:]}")
        for needle in PLAN_MUST_PRINT.get((config, adapter), []) if ok else []:
            rep.has(where, "documented plan numbers", out, needle)


def check_remote_oracles(rep: Report) -> None:
    """The oracle check of the pinned benchmark clone: needs a VM (listed, never run here)."""
    for b in EXT:
        rep.add("SKIP", f"oracle {b}", "needs the pinned benchmark clone and graders on a VM ($0 model, VM time): "
                f"bash scripts/run_experiment.sh {b} verify")  # fmt: skip


def check_analysis_example(rep: Report) -> None:
    """src/pdrl_analysis: the synthetic example regenerates (seeded generator, then analysis)."""
    from pdrl_analysis import synthetic

    bad = synthetic.check()
    where = "src/pdrl_analysis/examples"
    for b in bad:
        rep.add("FAIL", where, b)
    if not bad:
        rep.add("PASS", where, "synthetic_pairs.csv and synthetic_expected.json regenerate")


CHECKS = collections.OrderedDict(
    analogcoder=check_analogcoder,
    oracle_records=check_oracle_records,
    preregs=check_preregs,
    plans=check_plans,
    remote_oracles=check_remote_oracles,
    analysis_example=check_analysis_example,
)
#: results/<dir> -> the check that regenerates its numbers (a test: no directory is left out).
RECORD_CHECKS = {
    "analogcoder_2026-11-11": "analogcoder",
    "oracle_2026-11-11": "oracle_records",
}


def cmd_check(only: list[str]) -> int:
    unknown = [o for o in only if o not in CHECKS]
    if unknown:
        print(f"unknown check(s) {', '.join(unknown)}; one of: {', '.join(CHECKS)}", file=sys.stderr)
        return 2
    rep = Report()
    uncovered = sorted(p.name for p in RESULTS.iterdir() if p.is_dir() and p.name not in RECORD_CHECKS)
    if uncovered:
        rep.add("FAIL", "results/", f"no regeneration check registered for {', '.join(uncovered)}")
    for name, fn in CHECKS.items():
        if only and name not in only:
            continue
        print(f"== {name}: {((fn.__doc__ or '').strip().splitlines() or [''])[0]}")
        try:
            fn(rep)
        except Exception as err:  # a crashed check is a failed check, and the rest still run
            rep.add("FAIL", name, f"{type(err).__name__}: {err}")
    n_fail, n_skip = rep.count("FAIL"), rep.count("SKIP")
    print(f"\nreproduce check: {rep.count('PASS')} passed, {n_fail} failed, {n_skip} skipped ($0, no model call)")
    for s, w, m in rep.rows:
        if s != "PASS":
            print(f"  {s}  {w}: {m}")
    return 1 if n_fail else 0


# ---- list ----------------------------------------------------------------------------------
def _exp(id_, benchmark, kind, config, cost, spend, cap, record, command, status=""):
    return {"id": id_, "benchmark": benchmark, "kind": kind, "config": config, "cost": cost,
            "expected_spend": spend, "cap_usd": cap, "record": record, "command": command, "status": status}  # fmt: skip


def experiments() -> list[dict]:
    """Every experiment of docs/experiments.md (all on AnalogCoder, the paper's one public
    benchmark), plus the $0 regenerations of published records. Spend and caps are the
    documented ones; ``plan`` prints the arithmetic for your pool."""
    run = "bash scripts/run_experiment.sh"
    out = [
        _exp("regenerate-published", "all", "regenerate", "-", "$0", "$0", "-", "results/*", "bash scripts/reproduce.sh check",
             "every published number from its saved records"),
        _exp("oracle-analogcoder", "analogcoder", "oracle", "-", "$0 model; VM time", "$0", "-",
             "results/oracle_2026-11-11", f"{run} analogcoder verify", "published; regenerating needs a VM"),
        _exp("screen-analogcoder", "analogcoder", "screen", "screen_claude", "paid", "~$4.2", 20, "-",
             f"{run} analogcoder screen --cap 20 --yes-spend", "not run as a screen"),
        _exp("smoke-analogcoder", "analogcoder", "smoke", "smoke_v2", "paid", "$4.43 measured", 9, "-",
             f"{run} analogcoder smoke --cap 9 --yes-spend", "pipeline check, no claim; not published"),
        _exp("full-analogcoder", "analogcoder", "full", "full_claude", "paid", "$36-92", 105, "-",
             f"{run} analogcoder full --cap 105 --yes-spend", "not pre-registered; not run"),
        _exp("paper-analogcoder", "analogcoder", "paper", "paper_analogcoder_claude", "paid", "$50.32 measured (plan $49.98-$74.20)", 120,
             "results/analogcoder_2026-11-11", f"{run} analogcoder paper --cap 120 --yes-spend", "run 2026-11-11"),
    ]  # fmt: skip
    for e in out:
        cfg = CONFIGS / f"{e['config']}.json"
        c = json.loads(cfg.read_text()) if cfg.is_file() else {}
        e["prereg_path"] = c.get("prereg_path")
        e["prereg_sha256"] = c.get("prereg_sha256")
        if e["kind"] == "paper" and not e["prereg_sha256"]:
            e["prereg"] = "DRAFT, not pinned"
        else:
            e["prereg"] = e["prereg_sha256"] or "none"
        e["plan_command"] = None
        if e["cost"] == "paid":
            cap = f" --cap {e['cap_usd']}" if isinstance(e["cap_usd"], int) else ""
            e["plan_command"] = f"{run} {e['benchmark']} plan --for {e['kind']}{cap}"
    return out


def cmd_list(as_json: bool) -> int:
    exps = experiments()
    if as_json:
        print(json.dumps(exps, indent=1))
        return 0
    cols = [("id", "experiment"), ("config", "config"), ("prereg", "prereg sha256"), ("cost", "cost"),
            ("expected_spend", "expected spend"), ("cap_usd", "cap (USD)"), ("record", "published record")]  # fmt: skip
    table = [[h for _k, h in cols]] + [
        [(str(e[k])[:12] if k == "prereg" and e["prereg_sha256"] else str(e[k])) for k, _h in cols] for e in exps
    ]
    width = [max(len(r[i]) for r in table) for i in range(len(cols))]
    for i, r in enumerate(table):
        print("  ".join(c.ljust(w) for c, w in zip(r, width)).rstrip())
        if i == 0:
            print("  ".join("-" * w for w in width))
    print("\nCommands (paid ones need the cap shown and --yes-spend; run the $0 plan first):")
    for e in exps:
        print(f"  {e['id']}: {e['command']}" + (f"    [{e['status']}]" if e["status"] else ""))
        if e["plan_command"]:
            print(f"      $0 plan: {e['plan_command']}")
    print("\nFull sha256 of each pre-registration: `list --json`. Details: docs/experiments.md.")
    return 0


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(prog="reproduce", description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    c = sub.add_parser("check", help="regenerate and compare every published number ($0)")
    c.add_argument("--only", action="append", default=[], help=f"run one check (repeatable): {', '.join(CHECKS)}")
    ls = sub.add_parser("list", help="every experiment: config, prereg hash, cost, $0 or paid")
    ls.add_argument("--json", action="store_true")
    a = ap.parse_args(argv)
    return cmd_check(a.only) if a.cmd == "check" else cmd_list(a.json)


if __name__ == "__main__":
    raise SystemExit(main())
