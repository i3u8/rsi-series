"""Mining: RLNVR-style findings from the search transcripts (``full_method.jury_mode``
"findings"; the default jury, ``jury.py``, names taxonomy categories only).

Each seat reads the same stripped transcripts and returns, per issue: the run(s) it saw it in,
a severity, a category from ``jury.TAXONOMY``, what happened, what a senior engineer expected,
the root cause and a general fix (the RLNVR finding fields).

An issue becomes a CONFIRMED finding when
  * two counted seats raise the SAME issue: same category, at least one shared run, and a
    token overlap (Jaccard over content words of what happened + root cause) of at least
    ``min_overlap``; agreement on a category alone is not enough; or
  * an outside seat (gpt, kimi) raises it at HIGH severity, no other seat matches it, and the
    in-house seat (claude) confirms it against the transcripts of the named runs (one confirm
    call per such issue, at most ``confirm_max`` per jury).
Counted seats: every answering seat, or with judge calibration on, only the calibrated ones
(calibration.py). On a public benchmark there is no privacy split: every seat sees the same
stripped view, and so does the confirm call. With grader evidence on (evidence.py, the full
method's default) that view is the stripped transcript plus each run's labelled grader evidence
(``PROMPT_EVIDENCE``), and the seats' finding text is scrubbed of copied evidence before
agreement, staging or the fixer.

Per-seat answer status (``seat_status``) is kept for every jury, both modes: answered,
answered_empty, answered_after_retry, reasoning_exhausted (the output cap went to reasoning,
the 2026-11-11 Kimi failure), unparseable, error.
"""

from __future__ import annotations

import json
import re

from pdrl_loop import evidence as ev
from pdrl_loop.jury import TAXONOMY
from pdrl_loop.llm import parse_json_obj
from pdrl_loop.transcript import assert_clean
from pdrl_loop.util import sha256_obj

SEVERITIES = ("high", "medium", "low")
IN_HOUSE = "claude"
OUTSIDE = ("gpt", "kimi")

PROMPT = """You are one of three independent judges improving an AI agent's HARNESS (its
system prompt, skills and tool notes), not the model. Below are numbered transcripts of the
agent on held-in search tasks. Test and grader output has been removed; you see the agent's own
actions and whether each run passed or failed.

Current harness text:
<<<HARNESS
{harness}
HARNESS>>>

Transcripts:
{transcripts}

Act as a senior engineer reviewing these runs. For each concrete issue that cost a failing run
(at most 4, most important first) return:
  "runs": the run numbers (integers) where you saw it,
  "severity": "high" (it cost the run) | "medium" | "low",
  "category": one of {taxonomy},
  "what_happened": what the agent did, in one or two sentences,
  "expected": what a senior engineer would have done instead,
  "root_cause": why the agent did it (the gap in its harness or approach),
  "general_fix": a harness change that would help on ANY task of this kind.
Return ONLY a JSON object: {{"findings": [ ... ]}}. Never name a task, module, file name, test
or expected value in any field; if nothing generalisable, return {{"findings": []}}.
"""

PROMPT_EVIDENCE = """You are one of three independent judges improving an AI agent's HARNESS (its
system prompt, skills and tool notes), not the model. Below are numbered transcripts of the
agent on held-in search tasks. Test and grader output has been removed from the transcripts; you
see the agent's own actions and whether each run passed or failed. After each transcript comes a
GRADER EVIDENCE block: the benchmark grader's own findings about the answer the agent delivered
(what is wrong in it, if anything). The agent never saw it.

Current harness text:
<<<HARNESS
{harness}
HARNESS>>>

Transcripts:
{transcripts}

Use the grader evidence to locate WHAT went wrong; your job is WHY: find, in the transcript, what
the agent did or skipped that let the error through, and what harness change would prevent it.
Act as a senior engineer reviewing these runs. For each concrete issue that cost a failing run
(at most 4, most important first) return:
  "runs": the run numbers (integers) where you saw it,
  "severity": "high" (it cost the run) | "medium" | "low",
  "category": one of {taxonomy},
  "what_happened": what the agent did, in one or two sentences,
  "expected": what a senior engineer would have done instead,
  "root_cause": why the agent did it (the gap in its harness or approach),
  "general_fix": a harness change that would help on ANY task of this kind.
Return ONLY a JSON object: {{"findings": [ ... ]}}. Never name a task, module, file name, test
or expected value in any field, and never copy the grader evidence (its device, net or
connection lists, names or counts) into any field: describe the agent's behaviour instead. If
nothing generalisable, return {{"findings": []}}.
"""

CONFIRM_PROMPT = """You are the in-house judge. Another judge raised the HIGH-severity issue
below about an AI agent's runs; no other judge raised it. Read the named runs and decide
whether the issue is real and is what cost the run(s).

Issue:
{issue}

Runs:
{transcripts}

Return ONLY a JSON object: {{"confirmed": true | false, "reason": "<one sentence>"}}
"""

_STOP = set(
    "a an the of to in on and or for with without its it is was were be been being that this "
    "these those as at by from into than then when while not no did does do agent run runs "
    "task tasks before after only also any every each one two its their there".split()
)


def tokens(text: str) -> set[str]:
    # the scrub mark (evidence.SCRUB_MARK) is the loop's text, not the seat's: it never counts
    text = str(text or "").replace(ev.SCRUB_MARK, " ")
    return {
        w
        for w in re.findall(r"[a-z][a-z0-9_-]{2,}", text.lower())
        if w not in _STOP
    }


def overlap(f: dict, g: dict) -> float:
    a = tokens(f"{f.get('what_happened', '')} {f.get('root_cause', '')}")
    b = tokens(f"{g.get('what_happened', '')} {g.get('root_cause', '')}")
    return len(a & b) / len(a | b) if a and b else 0.0


def _blocks(views: list[tuple[str, str]], snippets: list[str], evidence, keep=None) -> str:
    """Run blocks, transcripts leak-checked BEFORE any grader evidence is attached."""
    idx = [i for i in range(1, len(views) + 1) if keep is None or i in keep]
    blocks = [f"=== run {i} ({views[i - 1][0]}) ===\n{views[i - 1][1]}" for i in idx]
    assert_clean("\n\n".join(blocks), snippets)  # fail closed if any grader output survived stripping
    if evidence is None:
        return "\n\n".join(blocks)
    if len(evidence) != len(views):
        raise ValueError("one grader evidence text per run")
    return "\n\n".join(ev.attach(b, evidence[i - 1]) for b, i in zip(blocks, idx))


def build_prompt(harness_text: str, views: list[tuple[str, str]], snippets: list[str],
                 evidence: list[str | None] | None = None) -> str:
    """``evidence``: one grader evidence text per view (evidence.py), or None (transcripts only)."""
    return (PROMPT if evidence is None else PROMPT_EVIDENCE).format(
        harness=harness_text or "(empty: stock agent prompt)",
        transcripts=_blocks(views, snippets, evidence),
        taxonomy=json.dumps(list(TAXONOMY)),
    )


def parse_findings(text: str, n_runs: int) -> list[dict]:
    """A seat's reply -> its issues (ValueError on a malformed answer: the jury's
    unparseable-vote contract, retried once, then a missing vote)."""
    parsed = parse_json_obj(text)
    if not isinstance(parsed, dict):
        raise ValueError(f"reply is a JSON {type(parsed).__name__}, not an object")  # noqa: TRY004
    raw = parsed.get("findings", [])
    if not isinstance(raw, list):
        raise ValueError(f"'findings' is a {type(raw).__name__}, not a list")  # noqa: TRY004
    out = []
    for f in raw:
        if not isinstance(f, dict):
            continue
        runs = f.get("runs")
        runs = runs if isinstance(runs, list) else [runs]
        runs = sorted({int(r) for r in runs if isinstance(r, (int, float, str)) and str(r).strip().isdigit()
                       and 1 <= int(r) <= n_runs})
        sev = str(f.get("severity") or "").lower()
        out.append({
            "runs": runs,
            "severity": sev if sev in SEVERITIES else "medium",
            "category": f.get("category") if f.get("category") in TAXONOMY else "other",
            **{k: str(f.get(k) or "")[:1500] for k in ("what_happened", "expected", "root_cause", "general_fix")},
        })
    return out


def seat_status(v: dict) -> str:
    """One word for a seat's answer (any jury mode)."""
    if not v.get("error"):
        if v.get("retried_empty") or v.get("retried"):
            return "answered_after_retry"
        return "answered" if v.get("findings") else "answered_empty"
    tok = v.get("tokens") or {}
    mt = v.get("max_tokens")
    out_t = tok.get("output")
    reas = tok.get("reasoning") or tok.get("thinking")
    if mt and out_t and reas and out_t >= 0.98 * mt and reas >= 0.9 * out_t:
        return "reasoning_exhausted"
    if str(v.get("error")).startswith("unparseable"):
        return "unparseable"
    return "error"


def seat_health(verdicts: dict) -> dict:
    """Per-seat status plus the numbers behind it (jury.json ``seat_health``)."""
    out = {}
    for j, v in sorted(verdicts.items()):
        tok = v.get("tokens") or {}
        out[j] = {
            "status": seat_status(v),
            "n_findings": len(v.get("findings") or []),
            "max_tokens": v.get("max_tokens"),
            "output_tokens": tok.get("output"),
            "reasoning_tokens": tok.get("reasoning") or tok.get("thinking"),
            "error": v.get("error"),
        }
    return out


def _uf(n):
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(a, b):
        parent[find(a)] = find(b)

    return find, union


def same_issue(f: dict, g: dict, min_overlap: float) -> bool:
    return (
        f["category"] == g["category"]
        and f["category"] != "other"
        and bool(set(f["runs"]) & set(g["runs"]))
        and overlap(f, g) >= min_overlap
    )


def finding_id(members: list[dict]) -> str:
    return sha256_obj(sorted([m["seat"], m["category"], m["runs"], m["root_cause"]] for m in members))[:10]


def _summary(members: list[dict]) -> dict:
    lead = next((m for m in members if m["seat"] == IN_HOUSE), members[0])
    order = {s: i for i, s in enumerate(SEVERITIES)}
    return {
        "category": lead["category"],
        "severity": min((m["severity"] for m in members), key=lambda s: order[s]),
        "runs": sorted({r for m in members for r in m["runs"]}),
        **{k: lead[k] for k in ("what_happened", "expected", "root_cause", "general_fix")},
    }


def agree_findings(verdicts: dict, *, counted: list[str] | None, min_overlap: float) -> dict:
    """Group the counted seats' issues into same-issue clusters (module docstring). Returns
    the confirmed (2-of-3) findings and the outside high-severity singletons that need the
    in-house confirmation."""
    answered = [j for j, v in verdicts.items() if not v.get("error")]
    seats = [j for j in answered if counted is None or j in counted]
    items = [{**f, "seat": j} for j in seats for f in verdicts[j].get("findings") or []]
    find, union = _uf(len(items))
    for i in range(len(items)):
        for k in range(i + 1, len(items)):
            if items[i]["seat"] != items[k]["seat"] and same_issue(items[i], items[k], min_overlap):
                union(i, k)
    groups: dict[int, list[dict]] = {}
    for i, it in enumerate(items):
        groups.setdefault(find(i), []).append(it)
    confirmed, pending = [], []
    for members in groups.values():
        js = sorted({m["seat"] for m in members})
        rec = {"finding_id": finding_id(members), **_summary(members), "seats": js, "members": members}
        if len(js) >= 2:
            confirmed.append({**rec, "path": "two_seats_same_issue"})
        elif js[0] in OUTSIDE and rec["severity"] == "high" and rec["runs"]:
            pending.append({**rec, "path": "outside_high_needs_confirm"})
    order = {s: i for i, s in enumerate(SEVERITIES)}
    confirmed.sort(key=lambda r: (order[r["severity"]], -len(r["seats"]), r["finding_id"]))
    return {
        "rule": f"same issue = same category (not 'other') + a shared run + content overlap >= "
        f"{min_overlap}; confirmed by 2 counted seats, or an outside high confirmed in-house",
        "answered": answered,
        "counted": seats,
        "quorum": len(seats) >= 2,
        "n_issues": len(items),
        "confirmed": confirmed,
        "pending_confirm": pending,
    }


def confirm_prompt(issue: dict, views: list[tuple[str, str]], snippets: list[str],
                   evidence: list[str | None] | None = None) -> str:
    """The in-house confirm sees the named runs exactly as the seats did (with their grader
    evidence when the jury had it)."""
    runs = issue.get("runs") or []
    body = _blocks(views, snippets, evidence, keep=set(runs))
    keep = {k: issue.get(k) for k in ("runs", "severity", "category", "what_happened", "expected",
                                      "root_cause", "general_fix")}
    return CONFIRM_PROMPT.format(issue=json.dumps(keep, indent=1), transcripts=body)


def parse_confirm(text: str) -> dict:
    d = parse_json_obj(text)
    if not isinstance(d, dict) or not isinstance(d.get("confirmed"), bool):
        raise ValueError("no boolean 'confirmed' in the reply")
    return {"confirmed": d["confirmed"], "reason": str(d.get("reason") or "")[:500]}


def to_fixer_finding(f: dict) -> dict:
    """What the fixer is shown: the finding's fields, never the transcripts or members' runs."""
    return {
        "finding_id": f["finding_id"],
        "category": f["category"],
        "severity": f["severity"],
        "path": f.get("path"),
        "judges": f.get("seats"),
        **{k: f.get(k) for k in ("what_happened", "expected", "root_cause", "general_fix")},
    }


# ---- $0 fake seats -----------------------------------------------------------------------------
def fake_reply(role: str, prompt: str) -> str:
    """Deterministic $0 seats: claude + gpt raise the same self-verification issue in run 1;
    kimi raises a different HIGH issue in run 1 (the outside-high + confirm path)."""
    if role.startswith("judge-kimi"):
        f = [{"runs": [1], "severity": "high", "category": "spec-misread",
              "what_happened": "The agent skipped part of the drawing and missed a device.",
              "expected": "Inventory every element of the input before writing the answer.",
              "root_cause": "No step that enumerates the input before producing the answer.",
              "general_fix": "Before answering, list every element of the input and tick each off."}]
    else:
        f = [{"runs": [1], "severity": "high", "category": "no-self-verification",
              "what_happened": "The agent finished without checking its delivered answer against the input.",
              "expected": "Re-read the specification and check the delivered answer before finishing.",
              "root_cause": "No self-check step before finishing; the agent trusted its first answer.",
              "general_fix": "Before finishing, re-read the specification and check every required "
              "behaviour of the delivered answer."}]
    return json.dumps({"findings": f})


def fake_confirm_reply(role: str, prompt: str) -> str:
    return json.dumps({"confirmed": True, "reason": "fake: the named run shows it"})
