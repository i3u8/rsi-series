"""Publishable results of a finished run, and their $0 re-derivation.

``publish_run`` (``python -m pdrl_loop publish-results --run DIR --out DIR``) writes the
aggregate files of a finished run plus a per-run pass/fail table (``runs.csv``: task id,
stage, arm, rep, passed, cost, tokens; one row per agent run) and the judge / fixer call table
(``model_calls.csv``: stage, role, model, tokens, cost). Nothing that carries a transcript,
task text or grader output is copied: no ``runs.jsonl`` / ``calls.jsonl`` / ``transcripts/``
/ ``grader/`` / ``jury*.json``, no grader error text (an infra row says only its category).
Machine-specific values (run-store and code paths, VM host, GCP project) are replaced by
placeholders.

``rebuild_published`` (``python -m pdrl_loop rebuild-results --published DIR``) recomputes
the final (H0 vs H-PD on the test split, paired hierarchical bootstrap + sign-flip test), its
registered-group breakdown, each round's A/B decision and the spend from those two tables,
with the same functions the loop uses (``infra.pair_runs``, ``stats.paired_final``,
``stats.decide``, ``results.full_benchmark_breakdown``), and checks them against the
published ``results.json`` / ``ab_report*.json``. No model call, no grader.
"""

from __future__ import annotations

import csv
import json
import re
import shutil
from pathlib import Path

from pdrl_loop.infra import infra_reason, pair_runs
from pdrl_loop.results import (
    H0_ARM,
    HELD_OUT_GROUPS,
    HPD_ARM,
    full_benchmark_breakdown,
    load_runs,
    stage_arm_groups,
)
from pdrl_loop.stats import decide, paired_final
from pdrl_loop.util import read_jsonl, write_json

PKG = Path(__file__).resolve().parent

RUN_COLUMNS = (
    "run_id",
    "stage",
    "arm",
    "harness",
    "task",
    "rep",
    "attempt",
    "passed",
    "infra",
    "cost_usd",
    "wall_s",
    "num_turns",
    "timed_out",
    "ceiling_hit",
    "tokens_input",
    "tokens_cache_read",
    "tokens_cache_write",
    "tokens_output",
    "tokens_thinking",
)
CALL_COLUMNS = (
    "stage",
    "role",
    "model",
    "input_tokens",
    "cache_read_tokens",
    "cache_write_tokens",
    "output_tokens",
    "thinking_tokens",
    "cost_usd",
)
_TOKENS = ("input", "cache_read", "cache_write", "output", "thinking")

#: Run-dir files copied (scrubbed) as they are: aggregate records with no transcript text.
_COPY_JSON = {
    "split.json": "split.json",
    "rounds.json": "rounds.json",
    "ab_report.json": "ab_report.json",
    "rounds/r2c1_ab.json": "ab_report_r2.json",
    "rounds/r3c1_ab.json": "ab_report_r3.json",
}
#: Keys dropped wherever they occur: machine identity and pointers into the private run dir.
_DROP_KEYS = {"host", "node", "project", "egress_log", "task_dir", "workspace"}


def _infra_category(rec: dict) -> str:
    """The infra class of a run (empty when its pass/fail is the harness's own). Only the
    category: a grader error's text is grader output and is never published."""
    why = infra_reason(rec)
    if not why:
        return ""
    return why.split(":", 1)[0].strip().replace(" ", "_")[:40]


def run_rows(runs: list[dict]) -> list[dict]:
    rows = []
    for r in runs:
        t = r.get("tokens") or {}
        rows.append(
            {
                "run_id": r.get("run_id") or "",
                "stage": r.get("stage"),
                "arm": r.get("arm"),
                "harness": r.get("harness") or "",
                "task": r.get("task"),
                "rep": int(r.get("rep") or 0),
                "attempt": int(r.get("attempt") or 0),
                "passed": int(bool(r.get("passed"))),
                "infra": _infra_category(r),
                "cost_usd": round(float(r.get("cost_usd") or 0), 6),
                "wall_s": round(float(r.get("wall_s") or 0), 2),
                "num_turns": r.get("num_turns") if r.get("num_turns") is not None else "",
                "timed_out": int(bool(r.get("timed_out"))),
                "ceiling_hit": int(bool(r.get("ceiling_hit"))),
                **{
                    f"tokens_{k}": (
                        t.get(k, t.get("reasoning") if k == "thinking" else None) or 0
                    )
                    for k in _TOKENS
                },
            }
        )
    return rows


def call_rows(calls_path: Path) -> list[dict]:
    """Judge and fixer calls (``kind`` llm, ``is_total`` false): role, model, tokens, cost."""
    out = []
    for c in read_jsonl(Path(calls_path)):
        if c.get("kind") != "llm" or c.get("is_total") is not False:
            continue
        out.append({k: c.get(k) if c.get(k) is not None else "" for k in CALL_COLUMNS})
    return out


def write_csv(path: Path, rows: list[dict], cols) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(cols), lineterminator="\n")
        w.writeheader()
        for r in rows:
            w.writerow({c: r.get(c, "") for c in cols})
    return path


def read_run_table(path: Path) -> list[dict]:
    """runs.csv back into run records the loop's pairing and stats functions accept."""
    out = []
    with Path(path).open(newline="") as f:
        for row in csv.DictReader(f):
            rec = {
                "run_id": row["run_id"],
                "stage": row["stage"],
                "arm": row["arm"],
                "harness": row["harness"],
                "task": row["task"],
                "rep": int(row["rep"]),
                "attempt": int(row["attempt"] or 0),
                "passed": row["passed"] == "1",
                "cost_usd": float(row["cost_usd"] or 0),
                "wall_s": float(row["wall_s"] or 0),
                "tokens": {k: int(float(row[f"tokens_{k}"] or 0)) for k in _TOKENS},
            }
            if row["infra"]:
                rec["infra_error"] = True
                rec["infra_reason"] = row["infra"]
            out.append(rec)
    return out


def read_call_table(path: Path) -> list[dict]:
    with Path(path).open(newline="") as f:
        return list(csv.DictReader(f))


# ---- scrubbing -------------------------------------------------------------------------------
def scrubber(man: dict):
    """A function that replaces this run's machine-specific strings with placeholders."""
    subs: list[tuple[re.Pattern, str]] = []
    vm = man.get("vm") or {}
    for v, ph in ((vm.get("project"), "<gcp-project>"), (vm.get("host"), "<vm-host>")):
        if v:
            subs.append((re.compile(re.escape(str(v))), ph))
    subs += [
        # a launch's code dir on the VM: <home>/pdrl/code/<hash-stamp>/{TA2,loop}
        (re.compile(r"/home/[^/\s\"']+/pdrl/code/[^/\s\"']+/loop"), "<code>/src"),
        (re.compile(r"/home/[^/\s\"']+/pdrl/code/[^/\s\"']+(/TA2)?"), "<code>"),
        (re.compile(r"/srv/pdrl-runs"), "$PDRL_STORE"),
        (re.compile(r"/(?:Users|home)/[^/\s\"']+"), "~"),
        (re.compile(r"/private/tmp/[^\s\"']+"), "<tmp>"),
        (re.compile(r"\b[\w-]+\.[\w-]+\.c\.[\w-]+\.internal\b"), "<vm-host>"),
        # runs made before the extraction name the source monorepo's layout: map it to
        # this repository's (README "Status"; the code itself is the same)
        (re.compile(r"aida-evaluation/pdrl/prereg/"), "prereg/"),
        (re.compile(r"aida-evaluation/pdrl/loop/"), "src/"),
        (re.compile(r"aida-evaluation/benchmarks/"), "src/pdrl_bench/"),
        (re.compile(r"\baida-evaluation\b"), "src"),
    ]

    def scrub(obj):
        if isinstance(obj, dict):
            return {k: scrub(v) for k, v in obj.items() if k not in _DROP_KEYS}
        if isinstance(obj, list):
            return [scrub(v) for v in obj]
        if isinstance(obj, str):
            for pat, ph in subs:
                obj = pat.sub(ph, obj)
            return obj
        return obj

    return scrub


def publish_run(run_dir: Path, out: Path, *, oracle: Path | None = None) -> list[str]:
    """Write the publishable files of a finished run into ``out`` (see the module doc)."""
    run_dir, out = Path(run_dir), Path(out)
    man = json.loads((run_dir / "manifest.json").read_text())
    scrub = scrubber(man)
    out.mkdir(parents=True, exist_ok=True)
    written = []

    def put_json(name: str, obj) -> None:
        write_json(out / name, scrub(obj))
        written.append(name)

    put_json(
        "manifest.json",
        {
            "_published": "publish-results: run-store and code paths, VM host and GCP project "
            "replaced by placeholders (<code>, $PDRL_STORE, <vm-host>), the keys "
            f"{sorted(_DROP_KEYS)} dropped, source-monorepo paths mapped to this "
            "repository's layout; every other field as the run wrote it",
            **man,
        },
    )
    res = json.loads((run_dir / "final_results.json").read_text())
    put_json("results.json", res)
    md = scrub((run_dir / "results.md").read_text())
    (out / "results.md").write_text(md)
    written.append("results.md")
    for src, dst in _COPY_JSON.items():
        p = run_dir / src
        if p.is_file():
            put_json(dst, json.loads(p.read_text()))
    if oracle:
        put_json(Path(oracle).name, json.loads(Path(oracle).read_text()))
    hd = run_dir / "harness"
    for h in sorted(hd.iterdir()) if hd.is_dir() else []:
        if h.is_dir():
            (out / "harness" / h.name).mkdir(parents=True, exist_ok=True)
            for f in ("system_prompt.md", "manifest.json"):
                if (h / f).is_file():
                    dst = out / "harness" / h.name / f
                    if f.endswith(".json"):
                        write_json(dst, scrub(json.loads((h / f).read_text())))
                    else:
                        shutil.copyfile(h / f, dst)
                    written.append(f"harness/{h.name}/{f}")
        elif h.suffix == ".diff":
            (out / "harness").mkdir(parents=True, exist_ok=True)
            shutil.copyfile(h, out / "harness" / h.name)
            written.append(f"harness/{h.name}")
    write_csv(out / "runs.csv", run_rows(load_runs(run_dir)), RUN_COLUMNS)
    written.append("runs.csv")
    write_csv(out / "model_calls.csv", call_rows(run_dir / "calls.jsonl"), CALL_COLUMNS)
    written.append("model_calls.csv")
    return written


# ---- $0 re-derivation from the published tables ---------------------------------------------
def _config(man: dict, config: str | Path | None) -> dict:
    name = config or (man.get("run_config") or {}).get("name")
    p = Path(str(name))
    if not p.is_file():
        p = PKG / "configs" / f"{name}.json"
    return {k: v for k, v in json.loads(p.read_text()).items() if not k.startswith("_")}


def _close(a, b, tol: float = 1e-9) -> bool:
    if isinstance(a, (int, float)) and isinstance(b, (int, float)):
        return abs(float(a) - float(b)) <= tol
    if isinstance(a, list) and isinstance(b, list):
        return len(a) == len(b) and all(_close(x, y, tol) for x, y in zip(a, b))
    return a == b


def rebuild_published(pub: Path, *, config: str | Path | None = None) -> dict:
    """Recompute the published numbers from runs.csv / model_calls.csv (see the module doc).
    Returns the rebuilt numbers and a ``checks`` list of (name, rebuilt, published, ok)."""
    pub = Path(pub)
    man = json.loads((pub / "manifest.json").read_text())
    cfg = _config(man, config)
    split = json.loads((pub / "split.json").read_text())
    published = json.loads((pub / "results.json").read_text())
    runs = read_run_table(pub / "runs.csv")
    calls = read_call_table(pub / "model_calls.csv")

    fin = [r for r in runs if r["stage"] == "final"]
    pairs, excluded = pair_runs(fin, H0_ARM, HPD_ARM)
    final = paired_final(
        pairs, n_boot=cfg["n_boot"], seed=cfg["seed"], level=cfg.get("ci_level", 0.95)
    )
    breakdown = {}
    if cfg.get("split_mode") == "full_benchmark":
        breakdown = full_benchmark_breakdown(pairs, split.get("groups") or {}, cfg)
    elif cfg.get("split_mode") == "held_out":
        breakdown = full_benchmark_breakdown(
            pairs, split.get("test_groups") or {}, cfg, names=HELD_OUT_GROUPS
        )
    abs_ = []
    for p in sorted(pub.glob("ab_report*.json")):
        ab = json.loads(p.read_text())
        recs = [r for r in runs if r["stage"] == ab["ab_stage"]]
        ab_pairs, _ = pair_runs(recs, "A", "B")
        dec = decide(ab_pairs, ab.get("protected") or [], ab["criteria"], ab["val_tasks"])
        abs_.append({"file": p.name, "stage": ab["ab_stage"], "decision": dec, "pub": ab})
    agent_usd = round(sum(r["cost_usd"] for r in runs), 6)
    llm_usd = round(sum(float(c["cost_usd"] or 0) for c in calls), 6)
    rebuilt = {
        "final": final,
        "breakdown": breakdown,
        "n_excluded_infra": len(excluded),
        "by_stage_arm": stage_arm_groups(runs),
        "ab": [{k: v for k, v in a.items() if k != "pub"} for a in abs_],
        "spend": {
            "agent_runs_usd": agent_usd,
            "judges_fixer_usd": llm_usd,
            "total_usd": round(agent_usd + llm_usd, 6),
            "n_agent_runs": len(runs),
            "n_model_calls": len(calls),
        },
    }

    pf = published.get("final") or {}
    checks = []

    def chk(name, got, want, tol=1e-9):
        checks.append(
            {"check": name, "rebuilt": got, "published": want, "ok": _close(got, want, tol)}
        )

    for k in ("n_tasks", "k_per_arm", "delta", "delta_ci", "delta_pp", "delta_ci_pp", "reading"):
        chk(f"final.{k}", final.get(k), pf.get(k))
    for arm in ("h0", "hpd"):
        for k in ("pass_rate", "ci", "n_runs"):
            chk(f"final.{arm}.{k}", (final.get(arm) or {}).get(k), (pf.get(arm) or {}).get(k))
    for k in ("p_gain", "p_loss"):
        chk(
            f"final.permutation.{k}",
            (final.get("permutation") or {}).get(k),
            (pf.get("permutation") or {}).get(k),
        )
    chk("n_excluded_infra", len(excluded), published.get("n_excluded_infra"))
    for g, v in (published.get("breakdown") or {}).items():
        got = (breakdown.get(g) or {}).get("final") or {}
        want = v.get("final") or {}
        for k in ("delta", "delta_ci"):
            chk(f"breakdown.{g}.{k}", got.get(k), want.get(k))
        for arm in ("h0", "hpd"):
            chk(
                f"breakdown.{g}.{arm}.pass_rate",
                (got.get(arm) or {}).get("pass_rate"),
                (want.get(arm) or {}).get("pass_rate"),
            )
    for a in abs_:
        want = a["pub"].get("decision") or {}
        dec = a["decision"]
        chk(f"{a['file']}.accept", dec["accept"], want.get("accept"))
        chk(
            f"{a['file']}.lower_bound",
            dec["bootstrap"].get("lower_bound"),
            (want.get("bootstrap") or {}).get("lower_bound"),
        )
        chk(
            f"{a['file']}.p_gain",
            dec["permutation"].get("p_gain"),
            (want.get("permutation") or {}).get("p_gain"),
        )
        chk(
            f"{a['file']}.protected_deltas",
            [dec["protected_deltas"].get(t) for t in sorted(dec["protected_deltas"])],
            [
                (want.get("protected_deltas") or {}).get(t)
                for t in sorted(dec["protected_deltas"])
            ],
        )
    for arm, key in ((H0_ARM, "H0"), (HPD_ARM, "H-PD")):
        got = round(sum(r["cost_usd"] for r in fin if r["arm"] == arm), 6)
        want = ((published.get("cost_by_arm") or {}).get(key) or {}).get("cost_usd")
        chk(f"cost_by_arm.{key}.cost_usd", got, want, tol=1e-5)
    chk(
        "spend.total_usd",
        rebuilt["spend"]["total_usd"],
        published.get("cost_usd_run_total"),
        tol=1e-4,
    )
    rebuilt["checks"] = checks
    rebuilt["ok"] = all(c["ok"] for c in checks)
    return rebuilt
