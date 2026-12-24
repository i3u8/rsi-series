"""CLI.

  python -m pdrl_loop run --adapter ext:analogcoder --cap-usd 0 --fake-model            # $0 dry run
  python -m pdrl_loop run --adapter ext:analogcoder --cap-usd 8 --run-ceiling-usd 1.5 \
      --sizes 1/1/1 --model claude-opus-5-5 --effort high --keys-from-env --run-id analogcoder-1-abc1234
  python -m pdrl_loop run-id --adapter ext:analogcoder [--attempt N]   # the id the next run will get
  python -m pdrl_loop cage-check --adapter ext:analogcoder --out DIR   # $0 Linux cage preflight
  python -m pdrl_loop index-append --run-dir DIR [--index FILE]   # one line per finished run
  python -m pdrl_loop tracker --run [LABEL=]DIR ... --out FILE.json   # $0 live tracker
  python -m pdrl_loop run --config paper_analogcoder_claude --adapter ext:analogcoder --cap-usd 120 ...
  python -m pdrl_loop prior-h0 --runs ~/pdrl-runs --adapter ext:analogcoder --model claude-opus-5-5
  python -m pdrl_loop summarize --runs ~/pdrl-runs --out ~/pdrl-runs/_summary/smoke_v2.md
  python -m pdrl_loop rebuild-results --run ~/pdrl-runs/<run_id>   # $0: results files again
  python -m pdrl_loop rebuild-results --published results/<name>   # $0: re-derive published numbers
  python -m pdrl_loop publish-results --run ~/pdrl-runs/<run_id> --out results/<name>
  python -m pdrl_loop annotate --run ~/pdrl-runs/<run_id> --note "..." [--seeded-from ID]
      [--cap-from 17 --cap-to 17.5]                              # $0: provenance note
  python -m pdrl_loop run ... --seed-from ~/pdrl-runs/<halted run> --cap-usd 18  # new id, reuse runs
  python -m pdrl_loop selftest

``--config NAME|PATH`` (configs/<NAME>.json in this package, or a JSON file) sets defaults for
the run options (keys = option names with "_"); options given on the command line win. A
value may be given per adapter as {"ext": .., "ext:<bench>": ..} (exact adapter,
then kind, then "default").
Resume (same --out / run id): finished stages are skipped and a halted stage reuses every
agent run already in runs.jsonl; the manifest keeps cap_usd_original, cap_history (every cap
change) and argv_history.

Run store: ``--runs-root`` (env PDRL_RUNS_ROOT, default ~/pdrl-runs); the run dir
is ``<runs_root>/<run_id>/`` unless ``--out`` is given; ``--mirror-to DIR`` rsyncs the run
dir there after every stage (VM runs are pulled by fleet/follow_run.sh instead).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

from pdrl_loop.loop import STAGES, Loop, manifest_models, run_identity
from pdrl_loop.util import now, sha256_obj, write_json

CONFIG_DIR = Path(__file__).resolve().parent / "configs"

# This package lives at <repo>/src/pdrl_loop; on a VM src/ is shipped alone to ~/pdrl/loop
# and the fleet env sets PDRL_REPO.
_PKG_REPO = Path(__file__).resolve().parents[2]
DEFAULT_REPO = os.environ.get("PDRL_REPO") or str(_PKG_REPO)
DEFAULT_RUNS_ROOT = os.environ.get("PDRL_RUNS_ROOT") or str(Path.home() / "pdrl-runs")
DEFAULT_CLI_VERSION = os.environ.get("PDRL_CLAUDE_CLI_VERSION", "2.1.280")


def _add_identity(r):
    r.add_argument(
        "--adapter",
        required=True,
        help="ext:<benchmark> (this repository ships ext:analogcoder)",
    )
    r.add_argument("--runs-root", default=DEFAULT_RUNS_ROOT)
    r.add_argument(
        "--attempt",
        type=int,
        default=None,
        help="default: next free attempt number in the run store",
    )
    r.add_argument(
        "--run-id",
        default=None,
        help="explicit run id (fleet launches compute it on the Mac)",
    )


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        prog="pdrl_loop", description="One PD-RL iteration for a dataset adapter."
    )
    sub = p.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser(
        "run", help="run the loop (resumes when the run dir already has state.json)"
    )
    _add_identity(r)
    r.add_argument("--out", default=None, help="run dir (default <runs-root>/<run-id>)")
    r.add_argument(
        "--mirror-to", default=None, help="rsync the run dir here after every stage"
    )
    r.add_argument(
        "--stage-hook",
        default=None,
        help="shell command run after every stage (env PDRL_RUN_DIR ...)",
    )
    r.add_argument(
        "--index",
        default=None,
        help="index.jsonl to append to at the end (default <runs-root>/index.jsonl)",
    )
    r.add_argument(
        "--no-index", action="store_true", help="do not append to an index (VM side)"
    )
    r.add_argument(
        "--repo",
        default=DEFAULT_REPO,
        help="PD-RL checkout root (git provenance, prereg docs); default $PDRL_REPO",
    )
    r.add_argument(
        "--cap-usd",
        type=float,
        required=True,
        help="HARD cap for all paid calls in this run",
    )
    r.add_argument(
        "--fake-model",
        action="store_true",
        help="$0: fake agent, judges and fixer (real graders)",
    )
    r.add_argument("--seed", type=int, default=7)
    r.add_argument("--sizes", default="1/1/1", help="search/val/test task counts")
    r.add_argument(
        "--full-pool",
        action="store_true",
        help="oracle-check the whole dataset before splitting (default: only as many as needed)",
    )
    r.add_argument(
        "--search-from-h0-fails",
        dest="search_from_h0_fails",
        action="store_true",
        default=True,
        help="(default) draw the search split from screened candidates H0 fails",
    )
    r.add_argument(
        "--no-search-from-h0-fails", dest="search_from_h0_fails", action="store_false"
    )
    r.add_argument(
        "--screen",
        type=int,
        default=3,
        help="max search candidates H0 screens for a failure",
    )
    r.add_argument("--k-search", type=int, default=1)
    r.add_argument(
        "--k-ab", type=int, default=1, help="runs per arm per val task in the A/B"
    )
    r.add_argument("--k-final", type=int, default=1)
    r.add_argument(
        "--k-protect",
        type=int,
        default=0,
        help="H0 runs per val task to pick protected tasks",
    )
    r.add_argument(
        "--task-pool", default=None, help="comma list restricting the task pool"
    )
    r.add_argument(
        "--task-list", default=None, help="file with one task id per line"
    )
    r.add_argument(
        "--exclude",
        default="",
        help="comma list of task ids to exclude (dataset defaults always apply)",
    )
    r.add_argument(
        "--oracle-run",
        default=None,
        help="ext-bench oracle run JSON to take the passing pool from",
    )
    r.add_argument("--driver", choices=("auto", "bare"), default="auto")
    r.add_argument("--model", default="claude-opus-5-5")
    r.add_argument("--effort", default="high")
    r.add_argument(
        "--route",
        choices=("direct", "openrouter"),
        default="direct",
        help="agent route (default)",
    )
    r.add_argument(
        "--judge-route",
        choices=("direct", "openrouter"),
        default="direct",
        help="route for the Claude judge and the fixer (default)",
    )
    r.add_argument(
        "--stage-routes",
        default="",
        help="per-stage overrides, e.g. dispose=openrouter,jury=direct",
    )
    r.add_argument(
        "--or-provider",
        default="Amazon Bedrock",
        help="OpenRouter provider pin (ZDR account)",
    )
    r.add_argument(
        "--claude-cli-version",
        default=DEFAULT_CLI_VERSION,
        help="pinned Claude Code CLI version",
    )
    r.add_argument(
        "--max-output-tokens",
        type=int,
        default=None,
        help="agent output cap (default: the CLI's own)",
    )
    r.add_argument(
        "--max-thinking-tokens",
        type=int,
        default=None,
        help="optional; default thinking is adaptive (CLI default with --effort)",
    )
    r.add_argument(
        "--run-ceiling-usd", type=float, default=3.0, help="per agent run hard ceiling"
    )
    r.add_argument("--timeout-s", type=float, default=1800)
    r.add_argument("--max-turns", type=int, default=60)
    r.add_argument(
        "--work-root", default=None, help="workspaces/cage dirs (default <out>/work)"
    )
    r.add_argument("--judge-max-tokens", type=int, default=8000)
    r.add_argument(
        "--judge-max-tokens-seat",
        default=None,
        help="per-seat judge output caps, e.g. kimi=32000 (default jury.SEAT_MAX_TOKENS: "
        "kimi-k3 reasons inside max_tokens)",
    )
    r.add_argument("--judge-effort", default="high")
    r.add_argument("--fixer-max-tokens", type=int, default=16000)
    r.add_argument("--fixer-effort", default="high")
    r.add_argument("--fixer-attempts", type=int, default=2)
    r.add_argument("--alpha", type=float, default=0.05)
    r.add_argument("--n-boot", type=int, default=2000)
    r.add_argument(
        "--tolerance",
        type=float,
        default=0.0,
        help="protected-task non-inferiority tolerance",
    )
    r.add_argument("--protected-lcb", type=float, default=0.9)
    r.add_argument("--stages", default=",".join(STAGES))
    r.add_argument(
        "--keys-from-env",
        action="store_true",
        help="keys are already in the env (VM: env file provisioned); else $PDRL_KEYS_CMD is run",
    )
    r.add_argument(
        "--config",
        default=None,
        help="configs/<NAME>.json or a JSON file: defaults for these options",
    )
    r.add_argument(
        "--profile",
        default=None,
        help="label, e.g. smoke-v2 (smoke tables are labelled SMOKE)",
    )
    r.add_argument(
        "--n-protected",
        type=int,
        default=0,
        help="size of the protected split (H0 passes preferred)",
    )
    r.add_argument(
        "--protected-mode",
        choices=("wilson", "all_pass", "control", "screen", "prior", "full_benchmark", "held_out"),
        default="wilson",
        help="protected-task qualification: plan Wilson LCB rule, (smoke) all H0 protect runs "
        "pass, or (control) the val tasks the incumbent passes in >= --protected-min-passes "
        "of its k_ab control runs in each A/B, or (screen, with --split-mode screen) the tasks H0 "
        "passed in every screening run",
    )
    r.add_argument(
        "--protected-min-passes",
        type=int,
        default=4,
        help="protected mode control: incumbent control-run passes (of k_ab) to protect a task",
    )
    r.add_argument(
        "--rounds",
        type=int,
        default=1,
        help="search rounds: round 1 is h0 -> jury -> fix -> dispose; each later round runs "
        "the incumbent on search, the jury, and up to --max-candidates fixer candidates",
    )
    r.add_argument(
        "--max-candidates",
        type=int,
        default=1,
        help="fixer candidates per round, one per agreed finding class, each A/B'd against "
        "the current incumbent",
    )
    r.add_argument(
        "--stratify",
        action="store_true",
        help="seeded split stratified by task category (e.g. AnalogCoder level)",
    )
    r.add_argument(
        "--final-reserve-run-usd",
        type=float,
        default=None,
        help="keep 2 x test x k_final x this USD back for the final stage while searching; "
        "reaching it stops the search cleanly and the final + results still run",
    )
    r.add_argument(
        "--est-run-usd",
        type=float,
        default=None,
        help="expected agent run cost for the search-step budget pre-check "
        "(default: the mean metered run so far)",
    )
    r.add_argument(
        "--est-llm-usd",
        type=float,
        default=0.5,
        help="expected cost of one judge or fixer call for the budget pre-check",
    )
    r.add_argument(
        "--shrink-to-pool",
        action="store_true",
        help="shrink split sizes to the oracle-valid pool instead of halting (recorded)",
    )
    r.add_argument(
        "--prefer-search",
        default="",
        help="comma list: candidates for the search split first",
    )
    r.add_argument(
        "--prefer-protected",
        default="",
        help="comma list: candidates for the protected split first",
    )
    r.add_argument(
        "--prior-runs",
        default=None,
        help="run store to scan for earlier H0 outcomes of this dataset ('auto' = --runs-root): "
        "H0 failures are preferred for search, H0 passes for the protected split",
    )
    r.add_argument(
        "--ci-level",
        type=float,
        default=0.95,
        help="two-sided CI level of the results stage",
    )
    r.add_argument(
        "--infra-retries",
        type=int,
        default=2,
        help="retries of a run that failed for infra reasons (grader error, no workspace "
        "copy, CLI or cage failure before any model call); still failing: the (task, rep) "
        "pair is excluded from both arms and reported",
    )
    r.add_argument(
        "--parallel",
        type=int,
        default=1,
        help="agent tries run at once within a stage (thread pool; default 1 = serial). Run "
        "ids, runs.jsonl order, stats and resume match the serial run; every try in flight "
        "holds its own cost reservation (ceiling + one call bound), and the final reserve "
        "holds one call bound per final try in flight",
    )
    r.add_argument(
        "--grade-slots",
        type=int,
        default=None,
        help="SGAnalog / AnalogCoder: graders run at once on this host (lock files; default: "
        "one per CPU with --parallel > 1, else 1 = the serial lock). Above 1 each grader runs "
        "with OMP_NUM_THREADS=1 (and OpenBLAS / MKL); check verdicts with fleet/verify_eda.sh",
    )
    r.add_argument(
        "--clear-overspend",
        action="store_true",
        help="resume after an overspend stop (a call settled above its reservation): "
        "recorded in the ledger; fix the bound first",
    )
    r.add_argument(
        "--seed-from",
        default=None,
        help="new run dir started from a HALTED run dir: its finished stages and agent runs "
        "are reused (not re-run), its spend counts against --cap-usd, and the manifest "
        "records seeded_from and every cap",
    )
    r.add_argument(
        "--agent",
        default="bare",
        help="agent under test: bare (caged claude -p, text harness; the only agent this repo "
        "ships) or the id of an agent an installed agent plugin provides (pdrl_loop/plugins.py)",
    )
    r.add_argument(
        "--split-mode",
        choices=("default", "screen", "smoke", "prior", "full_benchmark", "held_out", "functional"),
        default="default",
        help="screen: test drawn first; every other eligible task screened by H0 at --screen-k; "
        "headroom tasks (pass rate < 1) -> val/search, saturated ones -> protected only. "
        "full_benchmark (IN-SAMPLE, needs a pre-registration that declares it): every task in "
        "the final, search = check = the --prior-h0 headroom tasks, protected = --n-protected "
        "always-pass tasks (loop.FULL_BENCHMARK_RULE)",
    )
    r.add_argument(
        "--screen-k", type=int, default=2, help="H0 runs per task in split mode screen"
    )
    r.add_argument(
        "--full-method",
        type=_json_obj,
        default=None,
        help="the full PD-RL method (loop.full_loop): a JSON object (config key full_method) "
        "with task, jury_mode, calibration, staging, controls, null_checks, stopping, ...; "
        "absent = the propose/dispose core every pinned config registered",
    )
    r.add_argument(
        "--held-out-test",
        default=None,
        help="split mode held_out: HEADROOM/PASS test tasks (e.g. 10/10); --sizes is "
        "check/check/(HEADROOM+PASS) (loop.HELD_OUT_RULE)",
    )
    r.add_argument(
        "--prior-h0",
        default=None,
        help="split mode prior: the pre-registered prior H0 record (a `prior-h0` JSON file, or "
        "a config object per adapter) whose per-task pass rates stratify the split; its "
        "identity (agent, driver, start harness) and model must be this run's",
    )
    r.add_argument(
        "--require-behaviour-spec",
        action="store_true",
        help="every fixer candidate must carry an expected_behaviour spec (behaviour.py); a "
        "reply without one is a rejected attempt",
    )
    r.add_argument(
        "--fixer-ignored-note",
        action="store_true",
        help="after a rejected A/B whose candidate was in context but acted on in < half of "
        "its scored B runs, the next round's fixer gets a note with those counts and the "
        "class is tried again on the same incumbent (first, once per ignored rejection)",
    )
    r.add_argument(
        "--expect-model",
        default=None,
        help="product agent with --model prod: the model the production default must resolve "
        "to at stage 0 (pre-registered); any other model halts the run at $0",
    )
    r.add_argument(
        "--expect-pool",
        default=None,
        help="split mode full_benchmark: the registered oracle-valid pool (comma list); any "
        "other pool halts the split (SplitMismatch)",
    )
    r.add_argument(
        "--allow-unpowered",
        action="store_true",
        help="a full-profile prior / full_benchmark run whose check split can never accept a "
        "change (plan.acceptance_power) halts at the split unless this is set",
    )
    r.add_argument(
        "--prereg-path",
        default=None,
        help="the pre-registration document (repo-relative); recorded in the manifest",
    )
    r.add_argument(
        "--prereg-sha256",
        default=None,
        help="the pre-registration document's sha256; a present document with another hash "
        "refuses the run",
    )
    r.add_argument(
        "--harness-note",
        choices=("neutral", "branded"),
        default=None,
        help="wording of the harness note appended to each AnalogCoder prompt: neutral "
        "(default) or branded (the 2026-11-10 paper run's wording; allowed only under a pinned "
        "pre-registration, i.e. with --prereg-path and --prereg-sha256)",
    )
    r.add_argument(
        "--screen-only",
        action="store_true",
        help="H0 screening only (needs --split-mode screen): every oracle-valid task is "
        "screened by H0 at --screen-k, the per-task pass rates go to split.json, and the run "
        "stops after stage h0 (no test draw, jury, fix, A/B or final); status screen_complete",
    )
    r.add_argument(
        "--smoke",
        action="store_true",
        help="SMOKE pipeline check: permits split mode smoke (ONE task reused as search, val "
        "and test; refused without this flag) and stamps the results 'smoke: pipeline check, "
        "no claim'; the full-run floors (test >= 10, k_final >= 3, k_ab >= 5) do not apply. "
        "Only this flag enables it (a config file cannot), and never with a full* profile",
    )
    r.add_argument(
        "--smoke-screen-max",
        type=int,
        default=3,
        help="--smoke: candidate tasks screened by H0 at k=1 (in the cap) for the first H0 "
        "failure, the smoke task; none fails -> incomplete_smoke: no_h0_failure",
    )
    r.add_argument(
        "--allow-execution",
        action=argparse.BooleanOptionalAction,
        default=True,
        help="plugin agent: its allow_execution privilege (Bash may run the simulator / "
        "python), as the bare arm's caged CLI may",
    )
    r.add_argument(
        "--packages-source",
        default=None,
        help="plugin agent: the package tree H0 snapshots (default: the plugin's package_source)",
    )
    r.add_argument(
        "--est-run-usd-range",
        default=None,
        help="dry run: low,high USD per agent run for the plan's arithmetic (default est_run_usd)",
    )
    r.add_argument(
        "--dry-run",
        action="store_true",
        help="$0 plan only: tasks, agent, model + effort, runs per stage, per-turn and total "
        "estimate against the cap; no agent run, no model call",
    )
    rb = sub.add_parser(
        "rebuild-results",
        help="$0: regenerate results.json / final_results.json / results.md of a run dir "
        "from its runs.jsonl, calls.jsonl and ledger (no model call)",
    )
    rbw = rb.add_mutually_exclusive_group(required=True)
    rbw.add_argument("--run", help="run dir")
    rbw.add_argument(
        "--published",
        help="a published results dir (publish-results output, e.g. results/<name>): "
        "recompute the final, its breakdown, each A/B decision and the spend from its "
        "runs.csv / model_calls.csv and check them against its results.json and "
        "ab_report*.json (read-only; exit 1 on any mismatch)",
    )
    rb.add_argument(
        "--config",
        default=None,
        help="--published: config NAME or PATH for the statistics (default: the manifest's)",
    )
    pr = sub.add_parser(
        "publish-results",
        help="$0: write a finished run's publishable files (aggregates, per-run pass/fail "
        "table, harness diffs; no transcripts, task text or grader output; machine paths, "
        "VM host and GCP project scrubbed)",
    )
    pr.add_argument("--run", required=True, help="finished run dir")
    pr.add_argument("--out", required=True, help="output dir")
    pr.add_argument(
        "--oracle", default=None, help="the oracle file the run used (published scrubbed)"
    )
    an = sub.add_parser(
        "annotate",
        help="$0: append a provenance annotation to a run (an 'annotation' event in "
        "events.jsonl plus manifest.annotations); existing history is never rewritten",
    )
    an.add_argument("--run", required=True, help="run dir")
    an.add_argument("--note", required=True, help="plain-language note")
    an.add_argument(
        "--seeded-from",
        default=None,
        help="run id or dir this run was stitched from (recorded, files not copied)",
    )
    an.add_argument("--cap-from", type=float, default=None, help="cap before (USD)")
    an.add_argument("--cap-to", type=float, default=None, help="cap after (USD)")
    q = sub.add_parser("run-id", help="print the run id the next run would get")
    _add_identity(q)
    c = sub.add_parser(
        "cage-check", help="$0 Linux cage preflight through the real bare driver"
    )
    c.add_argument("--adapter", required=True)
    c.add_argument("--repo", default=DEFAULT_REPO)
    c.add_argument("--out", required=True)
    pp = sub.add_parser(
        "product-probe",
        help="$0 stage-0 probe of a plugin agent's arm (needs an agent plugin, plugins.py): "
        "the plugin's own cage + harness copy + tools + prod model checks; no model call",
    )
    pp.add_argument("--adapter", required=True)
    pp.add_argument("--repo", default=DEFAULT_REPO)
    pp.add_argument("--out", required=True)
    pp.add_argument("--agent", default=None)
    pp.add_argument("--effort", default="medium")
    pp.add_argument("--timeout-s", type=float, default=1800)
    tr = sub.add_parser(
        "tracker",
        help="$0 live tracker JSON from run dirs: rounds, spend, final, final progress",
    )
    tr.add_argument(
        "--run",
        action="append",
        required=True,
        help="[LABEL=]RUN_DIR (repeatable; label defaults to the dir name)",
    )
    tr.add_argument("--out", required=True, help="tracker JSON (rewritten atomically)")
    tr.add_argument(
        "--status", action="append", default=[], help="LABEL=TEXT status override"
    )
    tr.add_argument(
        "--note", action="append", default=[], help="LABEL=TEXT note (kept in --out)"
    )
    ia = sub.add_parser("index-append", help="append a finished run to the index")
    ia.add_argument("--run-dir", required=True)
    ia.add_argument("--index", default=None)
    ia.add_argument(
        "--path", default=None, help="path to record (default: the run dir)"
    )
    sm = sub.add_parser(
        "summarize", help="cross-run table: latest verified-complete run per dataset"
    )
    sm.add_argument("--runs", required=True, help="run store (dir of run dirs)")
    sm.add_argument("--out", required=True, help=".md (+ .json sibling) or .json")
    sm.add_argument(
        "--include-fake",
        action="store_true",
        help="also fake-model runs (labelled FAKE)",
    )
    sm.add_argument(
        "--citations",
        default=None,
        help="citations JSON (default: the package's citations.json)",
    )
    ph = sub.add_parser(
        "prior-h0", help="earlier H0 outcomes of a dataset in a run store (JSON)"
    )
    ph.add_argument("--runs", required=True)
    ph.add_argument("--adapter", required=True)
    ph.add_argument("--model", default=None)
    ph.add_argument(
        "--agent",
        default="bare",
        help="agent under test (bare or a product agent id): only H0 runs of the same "
        "agent, driver and start harness count",
    )
    ph.add_argument(
        "--csv",
        choices=("fail", "pass"),
        default=None,
        help="print only that list, comma separated",
    )
    ph.add_argument(
        "--only-runs",
        default="",
        help="comma list of run dir names: scan only these (a pre-registered prior record)",
    )
    pc = sub.add_parser(
        "prereg-check",
        help="refuse (exit 3) a config whose pre-registration document is missing or has "
        "another sha256 than the config pins (launch_run.sh runs it on the Mac)",
    )
    pc.add_argument("--config", required=True)
    pc.add_argument("--repo", default=DEFAULT_REPO)
    pc.add_argument(
        "--allow-unpowered",
        action="store_true",
        help="pass a config whose registered check split can never accept a change",
    )
    sub.add_parser("code-hash", help="print the loop code hash")
    sub.add_parser(
        "selftest",
        help="$0 unit checks: guard, leak, strip, stats, harness, sandbox, tracking",
    )
    p.run_parser = r
    return p


def resolve_run_id(a) -> tuple[str, int, str]:
    from pdrl_loop.tracking import code_hash, dataset_slug, make_run_id, next_attempt

    chash = code_hash()
    slug = dataset_slug(a.adapter)
    if a.run_id:
        parts = a.run_id.rsplit("-", 2)
        if len(parts) != 3 or parts[0] != slug or not parts[1].isdigit():
            raise SystemExit(f"--run-id {a.run_id!r} must be {slug}-<attempt>-<hash>")
        if parts[2] != chash:
            raise SystemExit(
                f"--run-id hash {parts[2]} != this code's hash {chash}: the code differs from the "
                "one the id was computed for (re-sync the code)"
            )
        return a.run_id, int(parts[1]), chash
    attempt = a.attempt or next_attempt(Path(a.runs_root), slug)
    return make_run_id(slug, attempt, chash), attempt, chash


def _parse_stage_routes(s: str) -> dict:
    out = {}
    for part in [x for x in s.split(",") if x]:
        k, _, v = part.partition("=")
        if k not in STAGES or v not in ("direct", "openrouter"):
            raise SystemExit(
                f"--stage-routes: bad entry {part!r} (stage in {STAGES}, route direct|openrouter)"
            )
        out[k] = v
    return out


def _csv(s) -> list[str]:
    if isinstance(s, (list, tuple)):
        return [str(x) for x in s if x]
    return [x for x in (s or "").split(",") if x]


def _config_path(name: str) -> Path:
    p = Path(name)
    if p.is_file():
        return p
    q = CONFIG_DIR / (name if name.endswith(".json") else f"{name}.json")
    if q.is_file():
        return q
    raise SystemExit(f"--config {name!r}: no such file (or {q})")


def per_adapter(key: str, value, adapter: str | None):
    """A config value given per adapter, e.g. {"ext": 0.75, "tb": 2.0, "ext:sganalog": 1.0}:
    the exact adapter wins, then its kind (ext / tb), then "default". Keys starting with '_'
    are comments. Any other value is returned as is."""
    if not isinstance(value, dict):
        return value
    kind = (adapter or "").split(":", 1)[0]
    bare = (adapter or "").split("@", 1)[0]  # tb:swebench-verified@1.0 -> tb:swebench-verified
    for k in (adapter, bare, kind, "default"):
        if k and k in value:
            return value[k]
    raise SystemExit(
        f"config option {key!r} is per adapter but has no entry for {adapter!r} "
        f"(keys: {sorted(k for k in value if not k.startswith('_'))})"
    )


def load_config(name: str, valid: set[str], adapter: str | None = None) -> dict:
    """Run-option defaults from a JSON config (keys starting with '_' are comments; a dict
    value is resolved per adapter, see per_adapter)."""
    d = json.loads(_config_path(name).read_text())
    cfg = {k: v for k, v in d.items() if not k.startswith("_")}
    if (
        "smoke" in cfg
    ):  # a smoke reuses the test task: only the explicit CLI flag enables it
        raise SystemExit(
            f"--config {name!r}: 'smoke' is not a config option; pass --smoke on the command line"
        )
    bad = sorted(set(cfg) - valid)
    if bad:
        raise SystemExit(f"--config {name!r}: unknown option(s) {bad}")
    return {
        k: v
        if k in OBJECT_OPTIONS and not _per_adapter_shaped(v)
        else per_adapter(k, v, adapter)
        for k, v in cfg.items()
    }


#: Options whose value is itself a JSON object (not a per-adapter map unless keyed by adapter).
OBJECT_OPTIONS = ("full_method",)


def _per_adapter_shaped(v) -> bool:
    return isinstance(v, dict) and any(
        k in ("ext", "tb", "default") or str(k).startswith(("ext:", "tb:")) for k in v
    )


#: Files of a halted run NOT copied by --seed-from (identity, results and sync records of the
#: seed run; the new run writes its own). Everything else is copied, workspaces excluded.
SEED_SKIP = {
    "manifest.json",
    "results.json",
    "final_results.json",
    "results.md",
    "launch.json",
    "console.log",
    "mac_sync.jsonl",
    "stage_markers.log",
    "index.jsonl",
}


BASE_SNAPSHOT = "work/_base_agent_packages"


def seed_base_snapshot(src: Path, out: Path) -> str | None:
    """A plugin-agent H0 (a package harness, plugins.py) points at its pristine package snapshot under the run's
    WORK dir, which a seed does not copy, so a seeded Aida+ run refused every new run as a
    "drifted H0" (paid smoke 2026-11-08, cvdp-8-f6bc6e9). Restore it in ``out``: copy the
    seed's snapshot, else (a seed that was itself seeded) rebuild it from the recorded source
    tree. Either way its tree hash must equal the H0 manifest's ``tree_sha256``, else nothing
    is written and the run fails closed in verify_base as before."""
    mf = out / "harness" / "H0" / "manifest.json"
    if not mf.is_file():
        return None
    base = json.loads(mf.read_text())
    if base.get("kind") in (None, "text"):
        return None  # the bare text harness has no package snapshot
    from pdrl_loop.plugins import load

    plugin = load()
    _IGNORE, tree_sha = plugin._IGNORE, plugin.tree_sha
    base = base.get("base") or {}
    want = base.get("tree_sha256")
    dest = out / BASE_SNAPSHOT
    if dest.is_dir():
        return "present"
    for how, cand in (
        ("copied from the seed", src / BASE_SNAPSHOT),
        ("rebuilt from the recorded source", Path(base.get("source") or "")),
    ):
        if not str(cand) or not cand.is_dir():
            continue
        tmp = dest.parent / f".{dest.name}.seedtmp"
        if tmp.exists():
            shutil.rmtree(tmp)
        tmp.parent.mkdir(parents=True, exist_ok=True)
        shutil.copytree(cand, tmp, symlinks=True, ignore=_IGNORE)
        if tree_sha(tmp) == want:
            tmp.rename(dest)
            return how
        shutil.rmtree(tmp)
    return "missing (no source with the recorded tree hash)"


def seed_run_dir(src: Path, out: Path) -> dict:
    """--seed-from: start a new run from a halted run's finished stages and runs. Copies the
    run dir (not its workspaces, manifest or results) and rewrites the old dir path in the
    JSON records; the ledger comes along, so the seed's spend counts against the new cap, and
    the resume rule reuses every finished agent run. Returns the manifest's seeded_from."""
    src, out = Path(src).resolve(), Path(out).resolve()
    if not (src / "state.json").is_file():
        raise SystemExit(f"--seed-from {src}: no state.json (not a run dir)")
    if (out / "state.json").is_file():
        raise SystemExit(
            f"--seed-from: {out} already has state.json (resume it instead)"
        )
    from pdrl_loop.results import ledger_spent
    from pdrl_loop.util import read_jsonl

    old = src.as_posix().encode()
    new = out.as_posix().encode()
    n = 0
    for p in sorted(src.rglob("*")):
        rel = p.relative_to(src)
        if not p.is_file() or rel.parts[0] == "work" or rel.as_posix() in SEED_SKIP:
            continue
        dst = out / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        data = p.read_bytes()
        if p.suffix in (".json", ".jsonl"):
            data = data.replace(old, new)
        dst.write_bytes(data)
        n += 1
    base_snapshot = seed_base_snapshot(src, out)
    man = (
        json.loads((src / "manifest.json").read_text())
        if (src / "manifest.json").is_file()
        else {}
    )
    state = json.loads((src / "state.json").read_text())
    return {
        "base_snapshot": base_snapshot,
        "run_dir": str(src),
        "run_id": man.get("run_id") or src.name,
        "loop_code_hash": man.get("loop_code_hash"),
        "status": man.get("status"),
        "halted": man.get("halted"),
        "stages_done": state.get("done"),
        "n_agent_runs": len(read_jsonl(src / "runs.jsonl"))
        if (src / "runs.jsonl").is_file()
        else 0,
        "spent_usd": ledger_spent(src / "ledger.jsonl"),
        "cap_usd": man.get("cap_usd"),
        "cap_usd_original": man.get("cap_usd_original", man.get("cap_usd")),
        "cap_history": man.get("cap_history"),
        "files_copied": n,
        "utc": now(),
    }


def cap_record(prev: dict, *, event: str, cap: float, ceiling, argv) -> dict:
    """Manifest fields that keep every cap the run ran under: cap_usd_original (the first,
    the seed's when seeded), cap_history (one entry per start / resume / seed, with the
    change), argv_history. cap_usd itself stays the current cap."""
    hist = list(prev.get("cap_history") or [])
    entry = {
        "utc": now(),
        "event": event,
        "cap_usd": cap,
        "run_ceiling_usd": ceiling,
    }
    last = hist[-1]["cap_usd"] if hist else prev.get("cap_usd")
    if last is not None and float(last) != float(cap):
        entry["cap_changed_from"] = last
    if last is not None and not hist:  # a manifest from before cap_history existed
        hist.append({"utc": prev.get("start_utc"), "event": "start", "cap_usd": last})
    hist.append(entry)
    return {
        "cap_usd_original": prev["cap_usd_original"]
        if prev.get("cap_usd_original") is not None
        else hist[0]["cap_usd"],
        "cap_history": hist,
        "cap_changes": sum(1 for h in hist if "cap_changed_from" in h),
        "argv_history": list(prev.get("argv_history") or [])
        + [{"utc": entry["utc"], "event": event, "argv": argv}],
    }


def annotate_run(
    run_dir: Path,
    *,
    note: str,
    seeded_from: str | None = None,
    cap_from: float | None = None,
    cap_to: float | None = None,
) -> dict:
    """Append a provenance annotation after the fact. Adds an ``annotation`` event to
    events.jsonl and an entry to manifest.annotations. Existing fields (cap_usd,
    cap_history, argv, events) are left as they were; a seeded_from / cap_usd_original is
    only filled in when the manifest has none, and is marked as coming from an annotation."""
    from pdrl_loop.util import append_jsonl

    run_dir = Path(run_dir)
    mp = run_dir / "manifest.json"
    if not mp.is_file():
        raise SystemExit(f"annotate: {run_dir} has no manifest.json")
    man = json.loads(mp.read_text())
    rec: dict = {"utc": now(), "by": "pdrl_loop annotate", "note": note}
    if seeded_from:
        rec["seeded_from"] = seeded_from
    if cap_from is not None or cap_to is not None:
        rec["cap_change"] = {"from_usd": cap_from, "to_usd": cap_to}
    man["annotations"] = list(man.get("annotations") or []) + [rec]
    if seeded_from and not man.get("seeded_from"):
        man["seeded_from"] = {"run": seeded_from, "recorded_by": "annotation"}
    if cap_from is not None and man.get("cap_usd_original") is None:
        man["cap_usd_original"] = cap_from
        man["cap_usd_original_source"] = "annotation"
    write_json(mp, man)
    append_jsonl(
        run_dir / "events.jsonl",
        {
            "t": rec["utc"],
            "run_id": man.get("run_id") or run_dir.name,
            "stage": "annotation",
            "phase": "note",
            "status": "ok",
            **{k: v for k, v in rec.items() if k != "utc"},
        },
    )
    return rec


def _cli_version() -> str | None:
    cli = os.environ.get("PDRL_CLAUDE_BIN") or shutil.which("claude")
    if not cli:
        return None
    try:
        return (
            subprocess.run(
                [cli, "--version"],
                capture_output=True,
                text=True,
                timeout=30,
                stdin=subprocess.DEVNULL,
            ).stdout.strip()
            or None
        )
    except (OSError, subprocess.SubprocessError):
        return None


def _file_sha(p: Path) -> str:
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()[:16]


def _dry_pool(a) -> list[str] | None:
    if a.task_pool:
        return [x for x in a.task_pool.split(",") if x]
    return None


def _json_obj(v):
    """--full-method: a JSON object (a config passes the dict itself)."""
    if isinstance(v, dict):
        return v
    d = json.loads(v)
    if not isinstance(d, dict):
        raise ValueError("--full-method must be a JSON object")
    return d


def full_method_refusal(a) -> str | None:
    """A functional split needs the full method with a task, a prior H0 record and no other
    protected rule; the full method itself is refused with a non-ext adapter or a product agent
    (variants and controls are benchmark-adapter features of the bare text harness)."""
    fm = a.full_method
    if a.split_mode == "functional" and not (isinstance(fm, dict) and (fm.get("task") or fm.get("tasks"))):
        return "split mode functional needs --full-method with a 'task' (or 'tasks')"
    if fm is None:
        return None
    if a.adapter.split(":", 1)[0] != "ext":
        return "--full-method needs an ext:<benchmark> adapter"
    if (a.agent or "bare") != "bare":
        return "--full-method runs the bare text harness only"
    if a.search_from_h0_fails:
        return "--full-method fixes the searched task: search_from_h0_fails is not used with it"
    if fm.get("jury_mode", "findings") != "findings":
        return (f"full_method.jury_mode {fm.get('jury_mode')!r}: the full method mines RLNVR "
                "findings (its A/B check set is their staged variants); only 'findings'")
    from pdrl_loop.full_loop import fail_first_cfg

    try:
        fail_first_cfg({"full_method": fm})
    except (TypeError, ValueError) as exc:
        return f"full_method.fail_first: {exc}"
    return None


def load_prior_h0(src, *, agent: str | None, model: str | None) -> dict:
    """The pre-registered prior H0 record of split mode prior: a `prior-h0` JSON (file path
    or config object). Refused (ValueError) when missing, without per-task counts, or when
    its identity or model is not this run's (a bare-CLI H0 record says nothing about Aida+,
    and the reverse)."""
    if not src:
        raise ValueError("split mode prior needs --prior-h0 (a prior-h0 JSON)")
    d = src if isinstance(src, dict) else json.loads(Path(src).read_text())
    by_task = d.get("by_task")

    def _ok(v) -> bool:
        if not isinstance(v, dict):
            return False
        n, p = v.get("n"), v.get("passes")
        return (
            all(isinstance(x, int) and not isinstance(x, bool) for x in (n, p))
            and n >= p >= 0
        )

    if not isinstance(by_task, dict) or not all(_ok(v) for v in by_task.values()):
        raise ValueError(
            "--prior-h0: by_task must map task -> {n, passes} (0 <= passes <= n)"
        )
    want = run_identity(agent)
    got = d.get("identity") or {}
    if any(got.get(k) != v for k, v in want.items()):
        raise ValueError(f"--prior-h0 identity {got} is not this run's {want}")
    if d.get("model") != model:
        raise ValueError(
            f"--prior-h0 model {d.get('model')!r} is not this run's {model!r}"
        )
    return d


def prereg_record(a) -> dict | None:
    """The manifest's pre-registration record: the document's path and the sha256 the config
    pins, checked against the document when it is present (on the Mac; the VM ships only the
    loop, whose code hash pins the config). A present document with another hash is refused."""
    if not (a.prereg_path or a.prereg_sha256):
        return None
    if not (a.prereg_path and a.prereg_sha256):
        return {"refused": "--prereg-path and --prereg-sha256 go together"}
    p = Path(a.repo) / a.prereg_path
    rec = {"path": a.prereg_path, "sha256": a.prereg_sha256, "verified": None}
    if p.is_file():
        from pdrl_loop.loop import FULL_BENCHMARK_MARKER

        got = hashlib.sha256(p.read_bytes()).hexdigest()
        rec["verified"] = got == a.prereg_sha256
        # split mode full_benchmark is allowed only when the document says so
        rec["declares_full_benchmark"] = FULL_BENCHMARK_MARKER in p.read_text(
            errors="replace"
        )
        if not rec["verified"]:
            rec["refused"] = (
                f"pre-registration {a.prereg_path} has sha256 {got}, the config pins "
                f"{a.prereg_sha256}: the protocol changed after registration"
            )
    return rec


def shipped_config_declares(a) -> str | None:
    """Without the document on this host (the VM ships only the loop): the run's prereg path
    and hash are those of a SHIPPED full_benchmark config (configs/, pinned by the loop code
    hash), whose document declares the mode (prereg-check checks it before every launch, and
    tests/test_full_benchmark.py for every shipped config). The basis string, or None (an ad
    hoc --prereg-path / --prereg-sha256 never vouches for itself)."""
    if not a.config:
        return None
    try:
        p = _config_path(a.config).resolve()
    except SystemExit:
        return None
    if p.parent != CONFIG_DIR.resolve():
        return None
    d = json.loads(p.read_text())
    if (
        d.get("split_mode") == "full_benchmark"
        and d.get("prereg_path") == a.prereg_path
        and d.get("prereg_sha256") == a.prereg_sha256
    ):
        return f"shipped config {p.name} (document not on this host)"
    return None


def harness_note_refusal(a, prereg: dict | None) -> str | None:
    """The branded AnalogCoder harness note exists only to reproduce the finished 2026-11-10
    pre-registered run: it is allowed only when the run pins a pre-registration (a config with
    ``prereg_path`` + ``prereg_sha256``, as ``paper_analogcoder_claude``). New runs use the
    neutral note."""
    if getattr(a, "harness_note", None) != "branded":
        return None
    if not prereg or prereg.get("refused") or prereg.get("verified") is False:
        return (
            "--harness-note branded is only for a run under a pinned pre-registration "
            "(--prereg-path + --prereg-sha256) that used it; new runs use the neutral note"
        )
    return None


def cmd_prereg_check(a) -> int:
    """The launch gate of a pre-registered config: the document must be present here (the
    Mac checkout; the VM ships only the loop) with the pinned hash. 0 also for a config that
    pins none."""
    d = json.loads(_config_path(a.config).read_text())
    ns = argparse.Namespace(
        repo=a.repo,
        prereg_path=d.get("prereg_path"),
        prereg_sha256=d.get("prereg_sha256"),
    )
    rec = prereg_record(ns)
    if rec and not rec.get("refused") and rec.get("verified") is not True:
        rec["refused"] = f"pre-registration {rec['path']} not found under {a.repo}"
    if d.get("split_mode") == "full_benchmark":
        from pdrl_loop.loop import FULL_BENCHMARK_MARKER

        rec = rec or {"prereg": None}
        if not rec.get("refused") and not rec.get("declares_full_benchmark"):
            rec["refused"] = (
                "split mode full_benchmark (in-sample) needs a pinned pre-registration that "
                f"declares {FULL_BENCHMARK_MARKER!r}"
            )
    power = config_power(d)
    if power is not None:
        rec = rec or {"prereg": None}
        rec["power"] = power
        weak = [k for k, v in power.items() if not v.get("can_accept")]
        if weak and not rec.get("refused") and not a.allow_unpowered:
            rec["refused"] = (
                f"the registered check split cannot accept any change ({', '.join(weak)}: "
                "plan.acceptance_power best case); pass --allow-unpowered only for a "
                "deliberate, registered choice"
            )
    print(json.dumps(rec or {"prereg": None}))
    return 3 if rec and rec.get("refused") else 0


def _pool_list(v) -> list[str] | None:
    """--expect-pool / config ``expect_pool``: a comma string or a list; None when empty."""
    if not v:
        return None
    items = v.split(",") if isinstance(v, str) else list(v)
    return [str(x).strip() for x in items if str(x).strip()] or None


def config_power(d: dict) -> dict | None:
    """The best-case A/B power (plan.acceptance_power) of a raw config's registered check
    split, per prior_h0 entry: split mode full_benchmark (or prior) with an ``expect_pool``
    and a prior H0 record. None when the config registers no such split."""
    from pdrl_loop.loop import (
        full_benchmark_split,
        held_out_split,
        parse_held_out_test,
        prior_split,
    )
    from pdrl_loop.plan import acceptance_power

    mode, pool, ph = (
        d.get("split_mode"),
        _pool_list(d.get("expect_pool")),
        d.get("prior_h0"),
    )
    if mode not in ("prior", "full_benchmark", "held_out") or not pool or not isinstance(ph, dict):
        return None
    entries = (
        {"prior_h0": ph}
        if "by_task" in ph
        else {
            k: v for k, v in ph.items() if not k.startswith("_") and isinstance(v, dict)
        }
    )
    cfg = {
        "k_ab": d.get("k_ab", 5),
        "alpha": d.get("alpha", 0.05),
        "n_boot": d.get("n_boot", 2000),
        "seed": d.get("seed", 0),
        "tolerance": d.get("tolerance", 0.0),
    }
    out = {}
    for k, v in entries.items():
        bt = v.get("by_task") or {}
        if mode == "full_benchmark":
            try:
                val = full_benchmark_split(
                    pool, int(d.get("n_protected") or 0), cfg["seed"], bt
                )["val"]
            except Exception as exc:  # noqa: BLE001 - a split that halts cannot accept
                out[k] = {"can_accept": False, "error": str(exc)}
                continue
        elif mode == "held_out":
            try:
                h, p = parse_held_out_test(d.get("held_out_test"))
                n_v = int(str(d.get("sizes")).split("/")[1])
                val = held_out_split(
                    pool, n_v, h, p, int(d.get("n_protected") or 0), cfg["seed"], bt
                )["val"]
            except Exception as exc:  # noqa: BLE001 - a split that halts cannot accept
                out[k] = {"can_accept": False, "error": str(exc)}
                continue
        else:
            try:
                n_s, n_v, n_t = (int(x) for x in str(d.get("sizes")).split("/"))
                val = prior_split(pool, n_s, n_v, n_t, cfg["seed"], bt)["val"]
            except Exception as exc:  # noqa: BLE001
                out[k] = {"can_accept": False, "error": str(exc)}
                continue
        out[k] = acceptance_power(cfg, val, bt)
    return out


def cmd_run(a) -> int:
    from pdrl_loop.tracking import (
        Tracker,
        argv_for_manifest,
        grader_record,
        python_info,
        repo_info,
        vm_info,
    )

    run_id, attempt, chash = resolve_run_id(a)
    runs_root = Path(a.runs_root)
    out = Path(a.out).resolve() if a.out else (runs_root / run_id).resolve()
    n_s, n_v, n_t = (int(x) for x in a.sizes.split("/"))
    cfg = {
        "out": str(out),
        "run_id": run_id,
        "fake_model": a.fake_model,
        "cap_usd": a.cap_usd,
        "seed": a.seed,
        "n_search": n_s,
        "n_val": n_v,
        "n_test": n_t,
        "smoke_pool": not a.full_pool,
        "search_from_h0_fails": a.search_from_h0_fails,
        "n_screen": max(a.screen, n_s),
        "k_search": a.k_search,
        "k_ab": a.k_ab,
        "k_final": a.k_final,
        "k_protect": a.k_protect,
        "exclude": [x for x in a.exclude.split(",") if x],
        "oracle_run": a.oracle_run,
        "task_pool": None,
        "driver": a.driver,
        "model": a.model,
        "effort": a.effort or None,
        "route": a.route,
        "judge_route": a.judge_route,
        "stage_routes": _parse_stage_routes(a.stage_routes),
        "or_provider": a.or_provider,
        "claude_cli_version": a.claude_cli_version,
        "max_output_tokens": a.max_output_tokens,
        "max_thinking_tokens": a.max_thinking_tokens,
        "run_ceiling_usd": a.run_ceiling_usd,
        "timeout_s": a.timeout_s,
        "max_turns": a.max_turns,
        "work_root": a.work_root or str(out / "work"),
        "judge_max_tokens": a.judge_max_tokens,
        "judge_max_tokens_seat": a.judge_max_tokens_seat,
        "judge_effort": a.judge_effort,
        "fixer_max_tokens": a.fixer_max_tokens,
        "fixer_effort": a.fixer_effort,
        "fixer_attempts": a.fixer_attempts,
        "alpha": a.alpha,
        "n_boot": a.n_boot,
        "tolerance": a.tolerance,
        "protected_lcb": a.protected_lcb,
        "profile": a.profile,
        "config": a.config,
        "n_protected": a.n_protected,
        "protected_mode": a.protected_mode,
        "protected_min_passes": a.protected_min_passes,
        "rounds": a.rounds,
        "max_candidates": a.max_candidates,
        "stratify": a.stratify,
        "final_reserve_run_usd": a.final_reserve_run_usd,
        "est_run_usd": a.est_run_usd,
        "est_llm_usd": a.est_llm_usd,
        "shrink_to_pool": a.shrink_to_pool,
        "ci_level": a.ci_level,
        "prefer_search": _csv(a.prefer_search),
        "prefer_protected": _csv(a.prefer_protected),
        "prior_h0_source": None,
        "infra_retries": a.infra_retries,
        "parallel": a.parallel,
        "grade_slots": a.grade_slots,
        "clear_overspend": a.clear_overspend,
        "agent": a.agent,
        "split_mode": a.split_mode,
        "smoke": a.smoke,
        "smoke_screen_max": a.smoke_screen_max,
        "screen_k": a.screen_k,
        "screen_only": a.screen_only,
        "allow_execution": a.allow_execution,
        "packages_source": a.packages_source,
        "repo": a.repo,
        "prior_h0": None,
        "require_behaviour_spec": a.require_behaviour_spec,
        "fixer_ignored_note": a.fixer_ignored_note,
        "expect_model": a.expect_model,
        "expect_pool": _pool_list(a.expect_pool),
        "allow_unpowered": a.allow_unpowered,
        "held_out_test": a.held_out_test,
        "full_method": a.full_method,
    }
    fm_refused = full_method_refusal(a)
    if fm_refused:
        print(f"refused: {fm_refused}", file=sys.stderr)
        return 2
    if a.split_mode == "functional":
        try:
            cfg["prior_h0"] = load_prior_h0(a.prior_h0, agent=a.agent, model=a.model)
        except ValueError as exc:
            print(f"refused: {exc}", file=sys.stderr)
            return 2
    prior_modes = ("prior", "full_benchmark", "held_out")
    if a.split_mode in prior_modes or a.protected_mode in prior_modes:
        err = None
        try:
            cfg["prior_h0"] = load_prior_h0(a.prior_h0, agent=a.agent, model=a.model)
        except ValueError as exc:
            err = str(exc)
        if a.split_mode != a.protected_mode:
            pair = (
                f"split mode {a.split_mode} and protected mode {a.protected_mode}: "
                "prior / full_benchmark split and protected modes go together"
            )
            err = f"{pair}; {err}" if err else pair
        if a.split_mode == "held_out":
            from pdrl_loop.loop import parse_held_out_test

            try:
                h, p = parse_held_out_test(a.held_out_test)
                if (n_s, n_t) != (n_v, h + p):
                    raise ValueError(
                        f"split mode held_out: --sizes {a.sizes} must be "
                        f"CHECK/CHECK/{h + p} (check = search; test = {h} headroom + {p} pass)"
                    )
            except ValueError as exc:
                err = f"{err}; {exc}" if err else str(exc)
        if err:
            print(f"refused: {err}", file=sys.stderr)
            return 2
    prereg = prereg_record(a)
    if prereg and prereg.get("refused"):
        print(f"refused: {prereg['refused']}", file=sys.stderr)
        return 2
    cfg["prereg"] = prereg
    if prereg and prereg.get("verified") is None and a.split_mode == "full_benchmark":
        vouched = shipped_config_declares(a)
        if vouched:
            prereg["declares_full_benchmark"] = True
            prereg["declares_basis"] = vouched
    if a.split_mode == "full_benchmark":
        from pdrl_loop.loop import FULL_BENCHMARK_MARKER, full_benchmark_allowed

        if not full_benchmark_allowed(cfg):
            print(
                "refused: split mode full_benchmark (in-sample: search, check and protected "
                "tasks are also scored in the final) needs --prereg-path/--prereg-sha256 of "
                f"a pre-registration that declares {FULL_BENCHMARK_MARKER!r}",
                file=sys.stderr,
            )
            return 2
    note_refused = harness_note_refusal(a, prereg)
    if note_refused:
        print(f"refused: {note_refused}", file=sys.stderr)
        return 2
    from pdrl_loop.loop import check_floors

    if a.smoke and str(a.profile or "").startswith("full"):
        print(
            f"refused: --smoke with the full profile {a.profile!r} (a smoke reuses the test "
            "task and skips the full-run floors; it is never a full run)",
            file=sys.stderr,
        )
        return 2
    if a.screen_only:
        if a.split_mode != "screen" or a.smoke:
            print(
                "refused: --screen-only needs --split-mode screen and no --smoke",
                file=sys.stderr,
            )
            return 2
        if str(a.profile or "").startswith("full"):
            print(
                f"refused: --screen-only is incompatible with the full profile {a.profile!r} "
                "(screen-only draws no test split and runs no final; full profiles require "
                "a test split and a final); use a non-full --profile",
                file=sys.stderr,
            )
            return 2
        # nothing after h0 runs, so nothing is drawn or kept back for later stages
        cfg.update(n_search=0, n_val=0, n_test=0, n_protected=0)
        cfg["final_reserve_run_usd"] = None
        a.stages = ",".join(s for s in a.stages.split(",") if s in ("split", "h0"))
    if a.parallel < 1 or (a.grade_slots is not None and a.grade_slots < 1):
        print(
            f"refused: --parallel ({a.parallel}) and --grade-slots ({a.grade_slots}) must be >= 1",
            file=sys.stderr,
        )
        return 2
    floors = check_floors(cfg)
    if floors:
        print(
            "refused: a full profile below the full-run floors: " + "; ".join(floors),
            file=sys.stderr,
        )
        return 2
    if a.dry_run:
        from pdrl_loop.plan import dry_run

        return dry_run(a, cfg, pool=_dry_pool(a))
    pool = None
    if a.task_pool:
        pool = [x for x in a.task_pool.split(",") if x]
    if a.task_list:
        pool = [
            ln.strip()
            for ln in Path(a.task_list).read_text().splitlines()
            if ln.strip()
        ]
    cfg["task_pool"] = pool

    if not a.fake_model and a.cap_usd <= 0:
        print(
            "refused: --cap-usd must be > 0 for a paid run (use --fake-model for $0)",
            file=sys.stderr,
        )
        return 2
    adapter = a.adapter
    prior = None
    if a.prior_runs and a.prior_runs != "none":
        from pdrl_loop.results import prior_h0
        from pdrl_loop.tracking import dataset_slug

        root = runs_root if a.prior_runs == "auto" else Path(a.prior_runs)
        prior = prior_h0(
            root,
            dataset_slug(a.adapter),
            model=a.model,
            skip=out,
            **run_identity(a.agent),
        )
        cfg["prefer_search"] = list(dict.fromkeys(cfg["prefer_search"] + prior["fail"]))
        cfg["prefer_protected"] = list(
            dict.fromkeys(cfg["prefer_protected"] + prior["pass"])
        )
        cfg["prior_h0_source"] = {
            "identity": prior["identity"],
            "runs_root": str(root),
            "runs": [r["run"] for r in prior["runs_scanned"]],
            "fail": prior["fail"],
            "pass": prior["pass"],
        }
    index_path = None if a.no_index else Path(a.index or (runs_root / "index.jsonl"))
    tracker = Tracker(
        out,
        run_id,
        runs_root=runs_root,
        mirror_to=a.mirror_to,
        stage_hook=a.stage_hook,
        index_path=index_path,
    )
    os.environ["PDRL_RUN_DIR"] = str(
        out
    )  # the Linux cage probe checks this dir is unreadable
    first = not tracker.manifest
    seeded = None
    if a.seed_from:
        if not first:
            print(
                "refused: --seed-from needs a new run dir (this one has a manifest)",
                file=sys.stderr,
            )
            return 2
        seeded = seed_run_dir(Path(a.seed_from), out)
        tracker.update_manifest(
            seeded_from=seeded,
            cap_usd_original=seeded["cap_usd_original"],
            cap_history=[
                {**h, "from_run": seeded["run_id"]}
                for h in (seeded.get("cap_history") or [])
            ]
            or (
                [
                    {
                        "event": "start",
                        "cap_usd": seeded["cap_usd"],
                        "from_run": seeded["run_id"],
                    }
                ]
                if seeded.get("cap_usd") is not None
                else []
            ),
        )
    tracker.update_manifest(
        **cap_record(
            tracker.manifest,
            event="seed" if seeded else ("start" if first else "resume"),
            cap=a.cap_usd,
            ceiling=a.run_ceiling_usd,
            argv=argv_for_manifest(sys.argv),
        )
    )
    sandbox = None
    if sys.platform.startswith("linux"):
        from pdrl_loop.sandbox import linux_cage

        sandbox = linux_cage.describe()
    else:
        sandbox = {"backend": "macos-seatbelt (repo isolation.py)"}
    tracker.update_manifest(
        dataset=a.adapter,
        dataset_slug=run_id.rsplit("-", 2)[0],
        attempt=attempt,
        loop_code_hash=chash,
        loop_version=__import__("pdrl_loop").__version__,
        fake_model=a.fake_model,
        models=manifest_models(cfg),
        identity=run_identity(a.agent),
        effort={
            "agent": cfg["effort"],
            "judge": a.judge_effort,
            "fixer": a.fixer_effort,
        },
        thinking={
            "mode": "adaptive",
            "api": "thinking={type: adaptive} + output_config.effort (judge/fixer)",
            "agent_cli": "CLI default adaptive thinking with --effort",
            "max_thinking_tokens": a.max_thinking_tokens,
            "max_output_tokens": cfg["max_output_tokens"],
        },
        route={
            "agent": a.route,
            "judge": a.judge_route,
            "per_stage": cfg["stage_routes"],
            "or_provider": a.or_provider,
        },
        claude_cli={
            "pinned": a.claude_cli_version,
            "detected": _cli_version(),
        },
        cap_usd=a.cap_usd,
        run_ceiling_usd=a.run_ceiling_usd,
        vm=vm_info(),
        sandbox=sandbox,
        repo=repo_info(Path(a.repo), run_dir=out),
        prices_sha=_file_sha(Path(__file__).with_name("prices.json")),
        python=python_info(),
        argv=argv_for_manifest(sys.argv),
        run_dir=str(out),
        mirror_to=a.mirror_to,
        status="running",
        **({"start_utc": now()} if first else {"resumed_utc": now()}),
    )
    if cfg.get("prereg"):
        tracker.update_manifest(preregistration=cfg["prereg"])
    if cfg.get("prior_h0"):
        tracker.update_manifest(
            prior_h0_prereg={
                **{k: v for k, v in cfg["prior_h0"].items() if k != "by_task"},
                "sha256": sha256_obj(cfg["prior_h0"]),
            }
        )
    if prior is not None:
        write_json(out / "prior_h0.json", prior)
    if a.config:
        tracker.update_manifest(
            run_config={
                "name": a.config,
                "path": str(_config_path(a.config)),
                "sha16": _file_sha(_config_path(a.config)),
            }
        )
    tracker.event(
        stage="run",
        phase="start",
        status="running",
        resumed=not first,
        seeded_from=seeded["run_dir"] if seeded else None,
        cap_usd=a.cap_usd,
    )

    try:
        # inside the setup try: a key-load failure (no eval-keys client, client exit != 0)
        # marks the manifest crashed and writes the end marker, not a run left at "running"
        if not a.fake_model and not a.keys_from_env:
            from pdrl_loop.keys import load_eval_keys

            names = load_eval_keys(Path(a.repo))
            print(f"keys loaded (names only): {', '.join(names)}", file=sys.stderr)

        from pdrl_loop.adapters import make_dataset

        note = a.harness_note
        ds = make_dataset(adapter, Path(a.repo), **({"harness_note": note} if note else {}))
        if pool and hasattr(ds, "set_pool"):
            ds.set_pool(pool)
        tracker.update_manifest(
            harness_note=getattr(ds, "harness_note", None),
            license=ds.license(),
            dataset_default_exclude=getattr(ds, "default_exclude", None),
            grade_concurrency=getattr(ds, "grade_concurrency", None),
            grader=grader_record(ds, chash),
        )
        loop = Loop(ds, cfg, tracker=tracker)
    except Exception as exc:  # noqa: BLE001 - setup failure is still logged, synced and indexed
        tb = tracker.write_traceback("setup", exc)
        tracker.event(
            stage="setup",
            phase="end",
            status="crashed",
            error_class=type(exc).__name__,
            error_message=str(exc)[:2000],
            traceback_path=tb,
        )
        tracker.update_manifest(
            status="crashed",
            halted=f"setup: {type(exc).__name__}: {exc}",
            end_utc=now(),
        )
        _finish(tracker, "crashed", index_path)
        print(
            f"setup failed: {type(exc).__name__}: {exc} (traceback: {tb})",
            file=sys.stderr,
        )
        return 4
    res = loop.run(stages=[s for s in a.stages.split(",") if s])
    tracker.event(
        stage="run",
        phase="end",
        status=res["status"],
        cost_usd=res["guard"]["spent_usd"],
        halted=res["halted"],
    )
    _finish(tracker, res["status"], index_path)
    summary = {
        k: res[k]
        for k in (
            "run_id",
            "status",
            "dataset",
            "fake_model",
            "stages_done",
            "halted",
            "split_sha256",
            "accepted",
            "by_stage_arm",
            "cost_by_role_usd",
            "guard",
            "wall_s_total",
        )
    }
    summary["run_dir"] = str(out)
    summary["start_harness"] = res["start_harness"]["used"]
    print(json.dumps(summary, indent=1))
    return 0 if res["status"] in ("complete", "screen_complete") else 3


def _finish(tracker, status: str, index_path) -> None:
    from pdrl_loop.tracking import index_append, index_record

    with open(tracker.markers_path, "a") as f:
        f.write(f"PDRL_RUN_END {status} {now()}\n")
    if tracker.mirror_to:
        tracker.mirror()
    if index_path:
        index_append(
            index_path, index_record(tracker.dir, str(tracker.mirror_to or tracker.dir))
        )
    print(f"PDRL_RUN_END {status}", flush=True)


def cmd_product_probe(a) -> int:
    """$0: a plugin agent's stage-0 probe (its ExtRunner.stage0_probe) on a fresh H0 tree."""
    from pdrl_loop.adapters import make_dataset
    from pdrl_loop.cost import CostGuard
    from pdrl_loop.plugins import load

    plugin = load(a.agent)
    a.agent = a.agent or plugin.AGENT
    ExtRunner, package_source, create_h0 = (
        plugin.ExtRunner,
        plugin.package_source,
        plugin.create_h0,
    )

    out = Path(a.out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    os.environ.setdefault("PDRL_RUN_DIR", str(out))
    ds = make_dataset(a.adapter, Path(a.repo))
    work = out / "work"
    cfg = {
        "agent": a.agent,
        "effort": a.effort,
        "model": "prod",
        "timeout_s": a.timeout_s,
        "max_turns": 80,
        "allow_execution": True,
        "run_ceiling_usd": 0.0,
        "work_root": str(work),
        "seed": 7,
        "repo": a.repo,
    }
    h = create_h0(
        out / "harness" / "H0",
        source_tree=package_source(Path(a.repo)),
        agent=a.agent,
        name="H0",
        start_harness={"used": f"product-probe {a.agent}"},
        repo=Path(a.repo),
        snapshot=work / "_base_agent_packages",
    )
    r = ExtRunner(ds, out, CostGuard(0.0, out / "ledger.jsonl"), cfg)
    try:
        rec, ok = r.stage0_probe(h), True
    except Exception as exc:  # noqa: BLE001 - a failed probe is the record
        rec, ok = {**(r.stage0 or {}), "error": f"{type(exc).__name__}: {exc}"}, False
    probe = (rec.get("isolation_probe") or {}) if isinstance(rec, dict) else {}
    print(
        json.dumps(
            {
                "ok": ok,
                "error": rec.get("error") or rec.get("message"),
                "model": rec.get("model"),
                "effort": rec.get("effort"),
                "packages_base": rec.get("packages_base"),
                "harness_sha": h.sha,
                "base_tree_sha256": h.base.get("tree_sha256"),
                "repo_sha": h.base.get("repo_sha"),
                "probe_failures": probe.get("failures"),
                "linux_extra_failed": [
                    k
                    for k, v in (probe.get("linux_extra") or {}).items()
                    if not v.get("ok")
                ],
                "network": probe.get("network"),
                "tools_ok": (rec.get("tools_python_through_cage") or {}).get("ok"),
                "embeddings": rec.get("embeddings"),
                "db": rec.get("db"),
                "flags": rec.get("flags"),
                "skills_n": rec.get("skills_n"),
                "cage": rec.get("cage"),
                "record": str(out / "stage0_product_probe.json"),
            },
            indent=1,
            default=str,
        )
    )
    return 0 if ok else 1


def cmd_cage_check(a) -> int:
    """$0: the real bare driver's preflight (prepare + repo probe + Linux extra probe + CLI
    --version + tools python) through the Linux cage, for this adapter's protected paths."""
    import asyncio

    from pdrl_bench.ext_common import bare_driver as bd
    from pdrl_bench.ext_common import isolation as iso
    from pdrl_loop.adapters import make_dataset
    from pdrl_loop.sandbox import linux_cage

    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    kw = linux_cage.install()
    ds = make_dataset(a.adapter, Path(a.repo))
    spec = iso.build_spec(
        task_dir=out / "task", protected=[str(p) for p in ds.ad.protected_paths()]
    )
    drv = bd.BareWorkspaceDriver(workspace_root=out / "ws", **kw)
    rec, ok = {}, False
    try:
        rec = asyncio.run(drv.preflight(spec))
        ok = True
    except Exception as exc:  # noqa: BLE001
        rec = {"error": f"{type(exc).__name__}: {exc}"}
    rec["describe"] = linux_cage.describe()
    rec["at"] = now()
    from pdrl_loop.util import write_json

    write_json(out / "cage_check.json", rec)
    p = rec.get("probe") or {}
    print(
        json.dumps(
            {
                "ok": ok,
                "error": rec.get("error"),
                "failures": p.get("failures"),
                "linux_extra_failed": [
                    k
                    for k, v in (p.get("linux_extra") or {}).items()
                    if not v.get("ok")
                ],
                "network": p.get("network"),
                "cli": (rec.get("cli_launch_through_cage") or {}).get("stdout"),
                "tools_ok": (rec.get("tools_python_through_cage") or {}).get("ok"),
                "record": str(out / "cage_check.json"),
            },
            indent=1,
            default=str,
        )
    )
    return 0 if ok else 5


def main(argv=None) -> int:
    parser = build_parser()
    a = parser.parse_args(argv)
    if a.cmd == "run" and a.config:
        parser.run_parser.set_defaults(
            **load_config(a.config, set(vars(a)) - {"cmd", "config"}, adapter=a.adapter)
        )
        a = parser.parse_args(argv)
    if a.cmd == "summarize":
        from pdrl_loop.results import summarize, write_summary

        s = summarize(
            Path(a.runs),
            include_fake=a.include_fake,
            citations=Path(a.citations) if a.citations else None,
        )
        paths = write_summary(s, Path(a.out))
        print(
            json.dumps(
                {
                    "rows": [
                        (
                            r["dataset"],
                            r["run_id"],
                            r["results"]["final"].get("reading"),
                        )
                        for r in s["rows"]
                    ],
                    "skipped": len(s["skipped"]),
                    "written": paths,
                },
                indent=1,
            )
        )
        return 0
    if a.cmd == "prior-h0":
        from pdrl_loop.results import prior_h0
        from pdrl_loop.tracking import dataset_slug

        ph = prior_h0(
            Path(a.runs),
            dataset_slug(a.adapter),
            model=a.model,
            only=_csv(a.only_runs) or None,
            **run_identity(a.agent),
        )
        print(",".join(ph[a.csv]) if a.csv else json.dumps(ph, indent=1))
        return 0
    if a.cmd == "selftest":
        from pdrl_loop.tests.selftest import main as st

        return st()
    if a.cmd == "publish-results":
        from pdrl_loop.publish import publish_run

        rd = Path(a.run)
        if not (rd / "final_results.json").is_file():
            print(f"refused: {rd} has no final_results.json", file=sys.stderr)
            return 2
        out = publish_run(rd, Path(a.out), oracle=Path(a.oracle) if a.oracle else None)
        print(json.dumps({"out": a.out, "written": out}, indent=1))
        return 0
    if a.cmd == "rebuild-results" and a.published:
        from pdrl_loop.publish import rebuild_published

        rb = rebuild_published(Path(a.published), config=a.config)
        f = rb["final"]
        print(
            f"final: H0 {100 * f['h0']['pass_rate']:.1f}%  H-PD {100 * f['hpd']['pass_rate']:.1f}%"
            f"  delta {f['delta_pp']:+} pp  95% CI {f['delta_ci_pp']}  p_gain "
            f"{f['permutation']['p_gain']:.4f}  ({f['reading']})"
        )
        for x in rb["ab"]:
            d = x["decision"]
            print(
                f"{x['stage']}: accept={d['accept']} lower bound "
                f"{d['bootstrap'].get('lower_bound')} p_gain {d['permutation']['p_gain']}"
            )
        s = rb["spend"]
        print(
            f"spend: agent runs ${s['agent_runs_usd']:.2f} ({s['n_agent_runs']} runs) + "
            f"judges/fixer ${s['judges_fixer_usd']:.2f} = ${s['total_usd']:.2f}"
        )
        bad = [c for c in rb["checks"] if not c["ok"]]
        for c in bad:
            print(f"MISMATCH {c['check']}: rebuilt {c['rebuilt']} published {c['published']}")
        print(f"{len(rb['checks']) - len(bad)}/{len(rb['checks'])} checks match the published files")
        return 0 if rb["ok"] else 1
    if a.cmd == "rebuild-results":
        from pdrl_loop.results import rebuild_results
        from pdrl_loop.tracking import code_hash

        rd = Path(a.run)
        if not (rd / "results.json").is_file():
            print(f"refused: {rd} has no results.json", file=sys.stderr)
            return 2
        print(json.dumps(rebuild_results(rd, code_hash=code_hash()), indent=1))
        return 0
    if a.cmd == "annotate":
        rec = annotate_run(
            Path(a.run),
            note=a.note,
            seeded_from=a.seeded_from,
            cap_from=a.cap_from,
            cap_to=a.cap_to,
        )
        print(json.dumps(rec, indent=1))
        return 0
    if a.cmd == "prereg-check":
        return cmd_prereg_check(a)
    if a.cmd == "code-hash":
        from pdrl_loop.tracking import code_hash

        print(code_hash())
        return 0
    if a.cmd == "run-id":
        print(resolve_run_id(a)[0])
        return 0
    if a.cmd == "index-append":
        from pdrl_loop.tracking import index_append, index_record

        rd = Path(a.run_dir)
        idx = Path(a.index or (rd.parent / "index.jsonl"))
        rec = index_record(rd, a.path)
        index_append(idx, rec)
        print(json.dumps(rec))
        return 0
    if a.cmd == "tracker":
        from pdrl_loop.run_tracker import main as tracker_main

        return tracker_main(a)
    if a.cmd == "cage-check":
        return cmd_cage_check(a)
    if a.cmd == "product-probe":
        return cmd_product_probe(a)
    return cmd_run(a)
