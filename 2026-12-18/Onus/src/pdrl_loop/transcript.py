"""Transcripts the jury and fixer see: agent turns + pass/fail only.

Test and grader output is STRIPPED (plan section 1, "No leakage"):
1. the benchmark's grader never writes into the transcript (grading happens after the
   run, on a workspace copy) and its detail is never appended;
2. the whole output of any tool call that runs tests or grader code (pytest/cocotb/
   run-tests/verifier paths, adapter-specific patterns) is replaced by a marker;
3. any remaining output line that looks like a test verdict (mismatch counts, PASS/FAIL,
   reward, assertion text) is redacted;
4. ``assert_clean`` re-checks the rendered text against the grade detail strings and
   fails closed (the jury is not called) if any survives.
"""

from __future__ import annotations

import json
import re

STRIP_MARK = "[output stripped: test/grader run]"
REDACT_MARK = "[line redacted: test verdict]"

TEST_CMD = re.compile(
    r"(\bpytest\b|\bcocotb\b|\bmake\s+(test|sim|check|verify)\b|run[-_]?tests?(\.sh)?\b|\bctest\b|"
    r"\bnpm\s+(run\s+)?test\b|\bgo\s+test\b|\bcargo\s+test\b|(^|[\s/'\"])tests?/|/tests\b|test_\w+\.py|"
    r"_test\.s?v\b|\bverifier\b|\bgrader?\b|_grade\b|\breward\.txt\b)",
    re.I,
)

VERDICT_LINE = re.compile(
    r"(mismatch(es|ed)?\b|\bpass(ed)?\b|\bfail(ed|ure|s)?\b|\breward\b|\bassert(ion)?\b|\bscore\b|"
    r"\b\d+\s*/\s*\d+\s+(tests?|samples?|checks?)\b|\bTEST(S)?\s+(PASS|FAIL)|\bOK\s*\(|\berrors?:\s*\d+)",
    re.I,
)


def from_stream_json(lines: list[str]) -> list[dict]:
    """Claude CLI ``--output-format stream-json`` lines -> normalized events."""
    events = []
    for ln in lines:
        try:
            ev = json.loads(ln)
        except ValueError:
            continue
        t = ev.get("type")
        if t == "assistant":
            for b in (ev.get("message") or {}).get("content") or []:
                if b.get("type") == "text":
                    events.append({"kind": "assistant", "text": b.get("text", "")})
                elif b.get("type") == "tool_use":
                    events.append(
                        {
                            "kind": "tool_use",
                            "id": b.get("id"),
                            "tool": b.get("name"),
                            "input": b.get("input") or {},
                        }
                    )
        elif t == "user":
            content = (ev.get("message") or {}).get("content") or []
            if isinstance(content, str):
                continue
            for b in content:
                if b.get("type") == "tool_result":
                    c = b.get("content")
                    if isinstance(c, list):
                        c = "\n".join(
                            x.get("text", "") for x in c if isinstance(x, dict)
                        )
                    events.append(
                        {
                            "kind": "tool_result",
                            "id": b.get("tool_use_id"),
                            "text": str(c or ""),
                        }
                    )
        elif t == "result":
            events.append({"kind": "final", "text": str(ev.get("result") or "")})
    return events


def strip(
    events: list[dict],
    *,
    extra_cmd_patterns: list[str] = (),
    redact_strings: list[str] | set[str] = (),
) -> tuple[list[dict], dict]:
    """``redact_strings``: grader / testbench output fragments (leak.LeakTerms.echo); a
    tool-result line containing one is redacted like a verdict line (the agent ran something
    that printed grader text)."""
    extra = [re.compile(p, re.I) for p in extra_cmd_patterns]
    red = [x.lower() for x in redact_strings if x]
    by_id = {e.get("id"): e for e in events if e["kind"] == "tool_use"}
    out, n_stripped, n_redacted = [], 0, 0
    for e in events:
        if e["kind"] == "tool_result":
            call = by_id.get(e.get("id")) or {}
            cmd = json.dumps(call.get("input") or {})
            if TEST_CMD.search(cmd) or any(p.search(cmd) for p in extra):
                out.append({**e, "text": STRIP_MARK})
                n_stripped += 1
                continue
            kept = []
            for ln in e["text"].splitlines():
                low = ln.lower()
                if VERDICT_LINE.search(ln) or any(x in low for x in red):
                    kept.append(REDACT_MARK)
                    n_redacted += 1
                else:
                    kept.append(ln)
            out.append({**e, "text": "\n".join(kept)})
        else:
            out.append(e)
    return out, {"tool_outputs_stripped": n_stripped, "lines_redacted": n_redacted}


def render(events: list[dict], *, outcome: str, max_chars: int = 40000) -> str:
    parts = []
    for e in events:
        k = e["kind"]
        if k == "assistant":
            parts.append(f"[assistant] {e['text']}")
        elif k == "tool_use":
            parts.append(
                f"[tool_use {e.get('tool')}] {json.dumps(e.get('input'))[:4000]}"
            )
        elif k == "tool_result":
            parts.append(f"[tool_result] {e['text'][:4000]}")
        elif k == "final":
            parts.append(f"[final answer] {e['text'][:4000]}")
    text = "\n".join(parts)
    if len(text) > max_chars:
        text = (
            text[: max_chars // 3]
            + "\n[... middle truncated ...]\n"
            + text[-(2 * max_chars) // 3 :]
        )
    return f"{text}\nOUTCOME: {outcome}"


def grade_snippets(detail) -> list[str]:
    """Distinctive strings from a grade detail (must never reach the jury)."""
    out = []

    # the agent's own output. ``found`` is the CVDP adapter's map of the deliverable files the
    # grader found in the agent's workspace (path -> the agent's text): the paths are named by
    # the task prompt and the text is the agent's, so neither is grader output (paid smoke
    # 2026-11-08, cvdp-7-7140564: "rtl/cvdp_copilot_apb_gpio.sv" in the agent's own Bash
    # heredoc halted the jury as a leak). ``*_test_ids`` (a repository-test benchmark's) are
    # test identifiers of the task's repository: the agent lists and runs those tests itself
    # (``test_x (mod.Class) ... ok`` in its own tool output contains the id), and the verifier
    # never writes into the agent's stream; the failing tests' traceback tails, the
    # verifier's own output, stay checked.
    skip = re.compile(r"sample|source|path|dir|file|answer|code|found|_test_ids$", re.I)

    def walk(x):
        if isinstance(x, dict):
            for k, v in x.items():
                if not skip.search(str(k)):
                    walk(v)
        elif isinstance(x, (list, tuple)):
            for v in x:
                walk(v)
        elif isinstance(x, str):
            for ln in x.splitlines():
                ln = ln.strip()
                if len(ln) >= 24 and not ln.startswith("/"):
                    out.append(ln[:200])

    walk(detail)
    return out


def agent_tool_lines(
    events: list[dict], *, extra_cmd_patterns: list[str] = ()
) -> set[str]:
    """Lines the agent's OWN non-test tool calls printed during the run (from the raw stream,
    after the same test-command stripping and verdict redaction the jury view gets).

    Grading runs after the agent finishes, on a workspace copy, and never writes into the
    stream, so a grade-detail line that also appears here verbatim is environment output the
    agent saw itself (e.g. the simulator's "Unsupported Ngspice version 46" banner, which the
    AnalogCoder grader also captures in ``execution_error_info``), not leaked grader output."""
    kept, _ = strip(events, extra_cmd_patterns=list(extra_cmd_patterns))
    out: set[str] = set()
    for e in kept:
        if e["kind"] != "tool_result" or e["text"] == STRIP_MARK:
            continue
        for ln in e["text"].splitlines():
            ln = ln.strip()
            if ln and ln != REDACT_MARK:
                out.add(ln)  # whole line: drop_agent_echoed matches snippets inside it
    # text the agent WROTE (tool-call inputs such as a heredoc'd test, its prose) is the agent's
    # own, not grader output (paid run swebench-verified-4-62f9084, 2026-11-14: three agents
    # wrote a dtype-preservation test whose lines ``output = sel.transform(X)`` / ``for name,
    # dtype in output.dtypes.items():`` match the hidden test's traceback tail in a 4th run's
    # grade detail; the findings jury halted). Verdict-looking lines never count.
    for e in events:
        if e["kind"] == "tool_use":
            texts = _strings(e.get("input"))
        elif e["kind"] in ("assistant", "final"):
            texts = [e.get("text") or ""]
        else:
            continue
        out |= _plain_lines(texts)
    return out


def task_prompt_lines(raw_lines: list[str]) -> set[str]:
    """Lines of the task instruction the agent was given (the issue statement etc.): the
    stream's string-content user message / queued prompt. Agent-visible input, so a grade
    snippet inside one of these lines is not grader-only text. Verdict-looking lines never count."""
    texts = []
    for ln in raw_lines:
        try:
            ev = json.loads(ln)
        except ValueError:
            continue
        if not isinstance(ev, dict):
            continue
        if ev.get("type") == "queue-operation" and isinstance(ev.get("content"), str):
            texts.append(ev["content"])
        elif ev.get("type") == "user":
            c = (ev.get("message") or {}).get("content")
            if isinstance(c, str):
                texts.append(c)
    return _plain_lines(texts)


def _strings(x) -> list[str]:
    if isinstance(x, str):
        return [x]
    if isinstance(x, dict):
        return [s for v in x.values() for s in _strings(v)]
    if isinstance(x, (list, tuple)):
        return [s for v in x for s in _strings(v)]
    return []


def _plain_lines(texts) -> set[str]:
    return {
        ln.strip()
        for t in texts
        for ln in str(t).splitlines()
        if ln.strip() and not VERDICT_LINE.search(ln)
    }


def drop_agent_echoed(snippets: list[str], agent_lines: set[str]) -> list[str]:
    """Grade snippets minus those the agent's own tools printed (see ``agent_tool_lines``).

    A snippet is exempt when it occurs inside ONE line the agent's tools printed (never across
    lines). Whole-line equality was too narrow: the grader's log can print the same environment
    text with another prefix (paid run swebench-verified-3-5201534, 2026-11-14: the verifier's
    traceback tail ends in ``DeprecationWarning: Using or importing the ABCs from 'collections'
    ...`` while the agent's own sympy import printed ``/testbed/sympy/core/basic.py:3:
    DeprecationWarning: Using or importing the ABCs ...``; the guard halted the calibration jury).
    Text the agent saw itself reveals nothing the grader alone knows, so it is not a leak.
    Verdict-looking lines and test-run output are never in ``agent_lines`` (redacted / stripped
    first), so real grader verdicts and hidden-test output are still checked."""
    seen = "\n".join(agent_lines)
    return [s for s in snippets if not s or "\n" in s or s not in seen]


def assert_clean(text: str, snippets: list[str]) -> None:
    hits = [s for s in snippets if s and s in text]
    if hits:
        raise RuntimeError(
            f"grader output survived stripping ({len(hits)} snippet(s)); jury NOT called"
        )
