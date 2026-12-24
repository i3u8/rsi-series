"""Grader evidence for the jury (full method, ``full_method.jury.grader_evidence``, on by default).

Why: on SGAnalog transcription (image -> netlist) a wrong connection is invisible in the agent's
transcript; the benchmark grader finds it by comparing netlists. Run sganalog-15-3faf476
(2026-11-12) showed every jury seat failing calibration on transcripts alone (catch rates
4/8, 2/8, 3/8), so no finding, no fixer and no A/B.

What: for each run the jury reads, the adapter renders what its grader found wrong (a transcription task:
the devices and net connections that differ from the reference, rendered by the adapter;
other benchmarks: the grader's own failure output, e.g. a test log tail, ``generic``). It is
appended to that run's block AFTER the transcript, labelled as grader output, in calibration,
mining and the in-house confirm alike (``attach``). The transcript itself is still stripped of
test/grader output and still checked by ``transcript.assert_clean`` before the evidence is added.

Who sees it: the jury seats only. The agent under test never does (grading runs after the run, on
a workspace copy). The fixer and the variant synthesis see the confirmed findings, not the
evidence; findings are asked never to quote it, and ``scrub_findings`` removes, before agreement,
staging or the fixer, any evidence line or bracketed connection list a seat copied and any
rendered terminal count (``2x nfet_01v8 gate``) even inside a paraphrase. It is a mechanical
backstop, not a proof: a judge that restates the evidence fully in its own words ("one pfet gate
is missing") is not caught; the prompt rule and the harness diff's own leak check (after the
fixer) remain. Scrubbed text is replaced by ``SCRUB_MARK``, whose words never count toward the
same-issue overlap (``findings.tokens``), so two scrubbed findings cannot agree through it.

The judges' job does not change: the evidence says WHAT is wrong; the judge says WHY (the
harness-level cause, a taxonomy class) and what harness change would help. Calibration therefore
no longer measures only whether a seat can tell pass from fail (the evidence makes that close to
trivial); see ``calibration.py`` for what it measures with evidence on.
"""

from __future__ import annotations

import re

HEADER = "--- GRADER EVIDENCE (the benchmark grader's own output for this run; the agent never saw it) ---"
FOOTER = "--- END GRADER EVIDENCE ---"
NONE = "(the grader recorded no diagnostic detail for this run)"
MAX_CHARS = 4000

#: grade-detail keys whose text is the grader's own failure output (other benchmarks)
LOG_KEYS = ("stage", "reason", "missing_outputs", "passfail", "num_mismatch", "mismatch_line",
            "compile_returncode", "syntax_success", "func_success", "compile_log", "sim_tail",
            "log_tail", "execution_error_info", "error")
LOG_TAIL = 1500
_BRACKET = re.compile(r"\[([^\[\]]+)\]")
_TEST_ID = re.compile(r"\btest_\w{2,}")
#: one rendered terminal count (``2x nfet_01v8 gate``, ``1x r terminal``): a reference-derived
#: atom even when a judge paraphrases the line around it
TERMINAL_ATOM = re.compile(
    r"\b\d+\s*x\s+[A-Za-z][\w.]*\s+(?:d/s|gate|bulk|terminal|anode|cathode|collector|base|emitter|"
    r"ctrl[+-]|pin\d+|[+-])(?![\w/])")


def enabled(cfg: dict) -> bool:
    """On by default for the full method; ``full_method.jury.grader_evidence: false`` turns it off."""
    fm = cfg.get("full_method") or {}
    jury = fm.get("jury") if isinstance(fm.get("jury"), dict) else {}
    return bool(fm) and bool(jury.get("grader_evidence", True))


def generic(detail) -> str | None:
    """The grader's own failure output from a grade detail (adapters without a renderer)."""
    if not isinstance(detail, dict) or not detail:
        return None
    lines = []
    for k in LOG_KEYS:
        v = detail.get(k)
        if v is None or v == "" or v == []:
            continue
        s = v if isinstance(v, str) else repr(v)
        if "\n" in s or len(s) > 200:
            lines.append(f"{k} (last {LOG_TAIL} chars):\n{s[-LOG_TAIL:]}")
        else:
            lines.append(f"{k}: {s}")
    return "\n".join(lines) or None


def for_run(ds, rec: dict) -> str:
    """The evidence text for one run record (``rec["grade_detail"]``)."""
    detail = rec.get("grade_detail")
    fn = getattr(ds, "grader_evidence", None)
    try:
        text = fn(detail) if fn else generic(detail)
    except Exception as exc:  # noqa: BLE001 - a renderer bug must not stop the jury
        text = f"(grader evidence could not be rendered: {type(exc).__name__})"
    if rec.get("grade_error"):
        text = (text + "\n" if text else "") + f"grade error: {str(rec['grade_error'])[:300]}"
    text = (text or NONE).strip()
    if len(text) > MAX_CHARS:
        text = text[:MAX_CHARS] + "\n[... evidence truncated ...]"
    return text


def attach(block: str, evidence: str | None) -> str:
    """One run's block (already leak-checked) plus its labelled evidence."""
    if evidence is None:
        return block
    return f"{block}\n{HEADER}\n{evidence}\n{FOOTER}"


def terms(evidences) -> list[str]:
    """Evidence a finding must not quote: whole lines (stripped, at least 16 chars) and every
    bracketed connection list (``[2x nfet_01v8 gate, ...]``) of at least 16 chars."""
    out = set()
    for e in evidences or ():
        for ln in str(e or "").splitlines():
            ln = ln.strip().lstrip("- ").strip()
            if len(ln) >= 16:
                out.add(ln)
            out.update(m for m in _BRACKET.findall(ln) if len(m.strip()) >= 16)
            # test function identifiers (SWE-bench hidden tests: ``test_x``), whatever their length
            out.update(_TEST_ID.findall(ln))
    return sorted(out, key=len, reverse=True)


SCRUB_MARK = "[grader evidence removed]"
FINDING_TEXT = ("what_happened", "expected", "root_cause", "general_fix", "summary", "evidence")


def scrub_findings(verdicts: dict, evidence_terms: list[str]) -> int:
    """Replace, in place, every verbatim evidence line / connection list (``terms``) and every
    rendered terminal count (``TERMINAL_ATOM``) in a seat's finding text; returns the number of
    replacements. Only called with grader evidence on."""
    n = 0
    for v in verdicts.values():
        for f in v.get("findings") or []:
            for k in FINDING_TEXT:
                s = f.get(k)
                if not isinstance(s, str):
                    continue
                for t in evidence_terms or ():
                    if t in s:
                        n += s.count(t)
                        s = s.replace(t, SCRUB_MARK)
                s, m = TERMINAL_ATOM.subn(SCRUB_MARK, s)
                n += m
                f[k] = s
    return n
