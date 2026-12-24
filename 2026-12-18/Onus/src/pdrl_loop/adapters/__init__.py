"""Dataset adapters. Each exposes ``all_ids``, ``oracle_pool``, ``leak_terms``,
``base_system_prompt`` and ``runner(...)`` returning an object with
``run(task_id, harness, *, stage, arm, rep) -> dict`` (one run record)."""

from __future__ import annotations

from pathlib import Path

from pdrl_loop.transcript import (
    agent_tool_lines,
    drop_agent_echoed,
    from_stream_json,
    grade_snippets,
    render,
    strip,
    task_prompt_lines,
)
from pdrl_loop.util import safe, write_json

TOKEN_CLASSES = (
    "input",
    "cache_read",
    "cache_write",
    "output",
    "reasoning",
    "thinking",
)


#: Benchmarks whose adapter takes a ``harness_note`` style (``--harness-note``).
HARNESS_NOTE_BENCHMARKS = ("analogcoder",)


def make_dataset(spec: str, repo: Path, harness_note: str | None = None):
    """``harness_note`` (``neutral`` / ``branded``) reaches the adapters that append a harness
    note (``HARNESS_NOTE_BENCHMARKS``); None keeps the adapter's default (neutral)."""
    kind, _, name = spec.partition(":")
    if kind == "ext":
        from pdrl_loop.adapters.ext import ExtDataset

        return ExtDataset(name, repo, harness_note=harness_note)
    raise ValueError(f"unknown adapter {spec!r}: use ext:<benchmark>")


def save_transcripts(
    out: Path,
    rec: dict,
    stream_lines: list[str],
    *,
    extra_cmd_patterns=(),
    redact_strings=(),
) -> dict:
    """Write raw (audit only, never shown to a model) and stripped transcripts."""
    base = Path(out) / "transcripts"
    stem = safe(f"{rec['stage']}__{rec['arm']}__{rec['task']}__r{rec['rep']}")
    raw = base / "raw" / f"{stem}.jsonl"
    raw.parent.mkdir(parents=True, exist_ok=True)
    raw.write_text(
        "".join(ln if ln.endswith("\n") else ln + "\n" for ln in stream_lines)
    )
    events = from_stream_json(stream_lines)
    stripped, stats = strip(
        events,
        extra_cmd_patterns=list(extra_cmd_patterns),
        redact_strings=list(redact_strings),
    )
    sp = base / "stripped" / f"{stem}.json"
    write_json(sp, {"events": stripped, "strip_stats": stats})
    rec["transcript_raw"] = str(raw)
    rec["transcript_stripped"] = str(sp)
    rec["strip_stats"] = stats
    return rec


def route_for(cfg: dict, stage: str, default_key: str = "route") -> str:
    """Per-stage route: ``--stage-routes dispose=openrouter`` overrides the default for that stage."""
    return (
        (cfg.get("stage_routes") or {}).get(stage) or cfg.get(default_key) or "direct"
    )


def save_session_transcripts(out: Path, rec: dict, files: list[Path]) -> list[str]:
    """Copy the agent CLI's own session JSONL (carries requestId + per-message usage) next to
    the raw stream transcript. Audit only: never shown to a model."""
    import shutil

    stem = safe(f"{rec['stage']}__{rec['arm']}__{rec['task']}__r{rec['rep']}")
    dest = Path(out) / "transcripts" / "session" / stem
    saved = []
    for i, f in enumerate(files):
        dest.mkdir(parents=True, exist_ok=True)
        tgt = dest / f"{i:02d}_{safe(Path(f).name)}"
        shutil.copyfile(f, tgt)
        saved.append(str(tgt))
    rec["transcript_session"] = saved
    return saved


def jury_snippets(rec: dict, extra_cmd_patterns=()) -> list[str]:
    """Grade-detail strings the jury text must not contain, minus the lines the agent's own
    tools printed during this run (environment output, not grader output)."""
    snippets = grade_snippets(rec.get("grade_detail") or {})
    raw = rec.get("transcript_raw")
    if not snippets or not raw or not Path(raw).is_file():
        return snippets
    return drop_agent_echoed(snippets, agent_seen_lines(raw, extra_cmd_patterns))


def agent_seen_lines(raw, extra_cmd_patterns=()) -> set[str]:
    """Lines of one run the agent saw or wrote: its task prompt, its own non-test tool output
    and the text it wrote (tool inputs, prose). Empty when the raw transcript is missing."""
    if not raw or not Path(raw).is_file():
        return set()
    lines = Path(raw).read_text(errors="replace").splitlines()
    events = from_stream_json(lines)
    return agent_tool_lines(
        events, extra_cmd_patterns=list(extra_cmd_patterns)
    ) | task_prompt_lines(lines)


def batch_jury_snippets(recs: list[dict], extra_cmd_patterns=()) -> list[str]:
    """Grade-detail strings of ALL ``recs`` that the joined jury text must not contain.

    The jury text joins every run's view, so one run's grade detail is checked against the
    other runs' views too. A line the agent's own tools printed in ANY of these runs is
    environment output the agent saw (paid run analogcoder-11-0ae1d91, 2026-11-11: the
    simulator banner "Unsupported Ngspice version 46", printed by the agent's own PySpice
    calls in 9 runs and captured by the grader of a 10th run whose agent never ran PySpice,
    halted the jury as a leak). Text an agent wrote or was given (``agent_seen_lines``) counts
    too. A snippet is exempt only inside one such line; verdict-looking and test-run lines never
    count as agent lines, so real grader verdicts and hidden-test output are still checked."""
    snippets: list[str] = []
    agent_lines: set[str] = set()
    for r in recs:
        snippets += grade_snippets(r.get("grade_detail") or {})
        agent_lines |= agent_seen_lines(r.get("transcript_raw"), extra_cmd_patterns)
    return drop_agent_echoed(snippets, agent_lines)


def jury_view(rec: dict, redact_strings=()) -> str:
    """The text a judge / the fixer sees for one run: stripped events + pass/fail. With
    ``redact_strings`` (the dataset's grader output fragments) the tool-result lines are
    checked again, so a run stripped before the dataset had them is still clean."""
    import json

    d = json.loads(Path(rec["transcript_stripped"]).read_text())
    events = d["events"]
    if redact_strings:
        events, _ = strip(events, redact_strings=list(redact_strings))
    return render(events, outcome="pass" if rec.get("passed") else "fail")


def empty_tokens() -> dict:
    return {k: 0 for k in TOKEN_CLASSES}
