"""Results per task kind, under each kind's own metric (SGAnalog adapter README "Rubric":
combined sizing + transcription numbers are not upstream metrics).

SGAnalog:
  transcription  exact iso = the task pass bit (upstream headline), structural F1 = the score;
  sizing         score /100 = mean score x 100 (upstream headline), and the adapter convention
                 score >= 0.9 reported only as ``adapter_convention_pass``.
Other benchmarks with categories get a plain pass rate and mean score per category.
"""

from __future__ import annotations

from pdrl_loop.infra import effective, is_infra

#: Kept although this repository ships only AnalogCoder (no categories with own metrics): an
#: external SGAnalog adapter plugged in via ``pdrl_bench`` gets its upstream metric names here.
SGANALOG_LABELS = {
    "transcription": {"pass": "exact_iso_rate", "score": "mean_structural_f1",
                      "headline": "exact iso (upstream headline); structural F1 = mean score"},
    "sizing": {"pass": "adapter_convention_pass_rate", "score": "mean_score",
               "headline": "score /100 = mean score x 100 (upstream headline); pass = adapter "
               "convention score >= 0.9, never an upstream number"},
}


def by_kind(recs: list[dict], cat_of, *, dataset: str | None) -> dict:
    """Per category: n runs, pass rate, mean score (scored runs only), under its own names."""
    groups: dict[str, list[dict]] = {}
    for r in effective(recs):
        if is_infra(r):
            continue
        groups.setdefault(str(cat_of(r["task"]) or "all"), []).append(r)
    out = {}
    for cat, rs in sorted(groups.items()):
        n = len(rs)
        passes = sum(1 for r in rs if r.get("passed"))
        scores = [float(r["score"]) for r in rs if isinstance(r.get("score"), (int, float))]
        ms = sum(scores) / len(scores) if scores else None
        row = {"n_runs": n, "n_tasks": len({r["task"] for r in rs}), "pass_rate": passes / n if n else None,
               "mean_score": ms, "n_scored": len(scores)}
        lab = SGANALOG_LABELS.get(cat) if (dataset or "").endswith("sganalog") else None
        if lab:
            row[lab["pass"]] = row["pass_rate"]
            row[lab["score"]] = ms
            row["headline"] = lab["headline"]
            if cat == "sizing" and ms is not None:
                row["score_100"] = round(100 * ms, 2)
        out[cat] = row
    return out


def by_kind_arms(recs: list[dict], arms: tuple[str, str], cat_of, *, dataset: str | None) -> dict:
    return {a: by_kind([r for r in recs if r.get("arm") == a], cat_of, dataset=dataset) for a in arms}


def md(block: dict, arms: tuple[str, str]) -> list[str]:
    """Markdown rows: one per kind, both arms side by side."""
    cats = sorted({c for a in arms for c in (block.get(a) or {})})
    if not cats:
        return []
    lines = ["| kind | metric | " + " | ".join(arms) + " |", "|---|---|" + "---|" * len(arms)]
    for c in cats:
        rows = [(block.get(a) or {}).get(c) or {} for a in arms]
        if c == "sizing":
            name, f = "score /100 (adapter pass >= 0.9)", lambda r: (
                f"{100 * r['mean_score']:.1f} ({r['pass_rate']:.0%})" if r.get("mean_score") is not None else "-")
        elif c == "transcription":
            name, f = "exact iso (structural F1)", lambda r: (
                f"{r['pass_rate']:.0%} ({r['mean_score']:.3f})" if r.get("n_runs") and r.get("mean_score") is not None
                else (f"{r['pass_rate']:.0%}" if r.get("n_runs") else "-"))
        else:
            name, f = "pass rate", lambda r: f"{r['pass_rate']:.0%}" if r.get("n_runs") else "-"
        lines.append(f"| {c} | {name} | " + " | ".join(f(r) for r in rows) + " |")
    return lines
