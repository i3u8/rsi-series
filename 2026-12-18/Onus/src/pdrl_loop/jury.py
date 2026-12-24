"""Propose: a 3-vendor jury reads the STRIPPED search transcripts and returns findings.

Judges (HTTP, each with a hard output-token cap under the cost guard):
  claude  claude-opus-5-5 (Anthropic API, direct or OpenRouter route), thinking adaptive + effort
  gpt     gpt-6-sol       (OpenAI chat completions, max_completion_tokens)
  kimi    kimi-k3         (Moonshot chat completions, max_tokens)
The CLI forms used for the plan review (``codex exec -m gpt-6-sol``, ``kimi -p`` with
kimi-k3) have no hard budget flag, so they are refused here (cost.CapUnenforceable).

Agreement rule (2 of 3 SEATS): each finding carries one category from a FIXED taxonomy; a
category is AGREED when at least 2 of the 3 seats (claude, gpt, kimi) flagged it. A seat
that did not answer (error, unparseable reply) is a missing vote, never a "no". "other"
never counts toward agreement. Quorum: at least 2 seats answered; the loop retries the
silent seats once, and a jury still short of quorum is recorded as ``jury_quorum_failed``
and the round is skipped (no fixer). The jury is NOT called when the search runs have no
failure (``no_failures``, loop.Loop._jury).
"""

from __future__ import annotations

import json

from pdrl_loop.llm import parse_json_obj
from pdrl_loop.transcript import assert_clean

TAXONOMY = (
    "spec-misread",
    "no-self-verification",
    "interface-mismatch",
    "tool-misuse",
    "incomplete-deliverable",
    "premature-stop",
    "environment-handling",
    "other",
)
JUDGE_MODELS = {"claude": "claude-opus-5-5", "gpt": "gpt-6-sol", "kimi": "kimi-k3"}
SEATS = tuple(JUDGE_MODELS)
#: Agreeing seats needed for a class, and answering seats needed for a valid jury.
QUORUM = 2

PROMPT = """You are one of three independent judges improving an AI coding agent's HARNESS
(its system prompt, skills and tool notes), not the model. Below are transcripts of the
agent on held-in search tasks. Test and grader output has been removed; you only see the
agent's own actions and whether each run passed or failed.

Current harness text:
<<<HARNESS
{harness}
HARNESS>>>

Transcripts:
{transcripts}

Return ONLY a JSON object:
{{"findings": [{{"category": one of {taxonomy},
                "summary": "one sentence: the behaviour that cost the run",
                "evidence": "which run(s) and what the agent did (no task-specific secrets)",
                "general_fix": "a harness change that would help on ANY task of this kind"}}]}}
Rules: at most 3 findings, most important first; a general_fix must not name any task,
module, file name or test from these transcripts; if nothing generalisable, return
{{"findings": []}}.
"""


def build_prompt(
    harness_text: str, views: list[tuple[str, str]], snippets: list[str]
) -> str:
    blocks = []
    for i, (label, text) in enumerate(views, 1):
        blocks.append(f"=== run {i} ({label}) ===\n{text}")
    body = "\n\n".join(blocks)
    assert_clean(body, snippets)  # fail closed if any grader output survived stripping
    return PROMPT.format(
        harness=harness_text or "(empty: stock agent prompt)",
        transcripts=body,
        taxonomy=json.dumps(list(TAXONOMY)),
    )


#: Output-token allowance per seat where it differs from the jury default (``judge_max_tokens``):
#: kimi-k3 is a reasoning model whose reasoning counts against max_tokens; at 8,000 it spent
#: the whole allowance reasoning in both Claude-arm rounds of the 2026-11-11 paper run
#: (8,000 reasoning tokens, no answer). The cost guard's per-call reservation
#: (llm.worst_case_usd) is computed from the seat's own cap.
SEAT_MAX_TOKENS = {"kimi": 32000}
#: Appended to the prompt for the one retry of a seat whose reply had no parseable answer.
ANSWER_NOW = """

YOUR PREVIOUS REPLY TO THIS PROMPT CONTAINED NO PARSEABLE JSON ANSWER (the output allowance
went to reasoning). Answer in the required JSON now: return ONLY the JSON object described
above, with no further deliberation."""


def parse_seat_tokens(spec) -> dict:
    """``"kimi=32000,gpt=8000"`` (or a dict) -> {seat: int}; unknown seats and non-positive
    values are refused."""
    if not spec:
        return {}
    items = (
        spec.items()
        if isinstance(spec, dict)
        else (p.split("=", 1) for p in str(spec).split(",") if p.strip())
    )
    out = {}
    for k, v in items:
        k = str(k).strip()
        if k not in JUDGE_MODELS:
            raise ValueError(f"judge seat {k!r} is not one of {list(JUDGE_MODELS)}")
        n = int(v)
        if n <= 0:
            raise ValueError(f"judge seat {k}: max tokens must be > 0")
        out[k] = n
    return out


def seat_max_tokens(seat: str, default: int, per_seat: dict | None) -> int:
    """The output cap of one seat: its per-seat value, else the jury default."""
    return int((per_seat or {}).get(seat) or default)


def _parse_findings(text: str) -> list[dict]:
    # a wrong shape (e.g. {"findings": 3}) raises ValueError, the unparseable-vote contract
    # call_judges catches (retry, then a missing vote), never a TypeError that stops the jury
    parsed = parse_json_obj(text)
    if not isinstance(parsed, dict):
        raise ValueError(f"reply is a JSON {type(parsed).__name__}, not an object")  # noqa: TRY004
    # an absent field reads as "no findings"; an explicit null is a malformed answer, retried
    raw = parsed.get("findings", [])
    if not isinstance(raw, list):
        raise ValueError(f"'findings' is a {type(raw).__name__}, not a list")  # noqa: TRY004
    findings = [f for f in raw if isinstance(f, dict)]
    for f in findings:
        if f.get("category") not in TAXONOMY:
            f["category"] = "other"
    return findings


def call_judges(
    llm,
    prompt: str,
    *,
    judges=("claude", "gpt", "kimi"),
    max_tokens: int = 8000,
    effort: str = "high",
    max_tokens_seat: dict | None = None,
    answer_now_retry: bool = True,
    parse=None,
) -> dict:
    """One call per seat at its own output cap (``seat_max_tokens``). A seat whose reply has
    no parseable answer (empty, or the allowance spent on reasoning) is asked ONCE more with
    the prompt plus ``ANSWER_NOW`` (``retried_empty``; the first reply's cost and tokens are
    kept in ``first_attempt``). Still unparseable: the seat is a missing vote, and the 2-of-3
    quorum applies as before. ``answer_now_retry`` False (the loop's quorum retry of a seat
    that errored): one call only, so no seat is ever called more than twice per jury.
    ``parse``: the reply parser (default: the taxonomy findings of this module; the full
    method's mining passes findings.parse_findings)."""
    parse = parse or _parse_findings
    out = {}
    for j in judges:
        mt = seat_max_tokens(j, max_tokens, max_tokens_seat)
        try:
            r = llm.call(
                f"judge-{j}", JUDGE_MODELS[j], prompt, max_tokens=mt, effort=effort
            )
        except Exception as exc:  # noqa: BLE001 - CapExceeded / HTTP / unpriced: recorded, judge absent
            out[j] = {
                "findings": [],
                "error": f"{type(exc).__name__}: {exc}",
                "error_class": type(exc).__name__,
                "request_id": getattr(exc, "request_id", None),
                "raw_text": None,
                "max_tokens": mt,
            }
            continue
        first, first_text = None, None
        try:
            findings, err = parse(r.text), None
        except ValueError as exc:
            findings, err = [], f"unparseable reply: {exc}"
        if err and answer_now_retry:
            first = {
                "error": err,
                "cost_usd": r.cost_usd,
                "tokens": r.tokens,
                "request_id": r.request_id,
            }
            first_text = r.text
            try:
                r2 = llm.call(
                    f"judge-{j}-retry",
                    JUDGE_MODELS[j],
                    prompt + ANSWER_NOW,
                    max_tokens=mt,
                    effort=effort,
                )
            except Exception as exc:  # noqa: BLE001 - the seat stays a missing vote
                out[j] = {
                    "findings": [],
                    "error": err,
                    "retried_empty": True,
                    "retry_error": f"{type(exc).__name__}: {exc}",
                    # a retry refused at the final-stage reserve is a budget stop
                    **(
                        {"error_class": type(exc).__name__}
                        if type(exc).__name__ == "FloorReached"
                        else {}
                    ),
                    "first_attempt": first,
                    "model": r.model,
                    "route": r.route,
                    "cost_usd": r.cost_usd,
                    "tokens": r.tokens,
                    "wall_s": r.wall_s,
                    "request_id": r.request_id,
                    "raw_text": r.text,
                    "max_tokens": mt,
                }
                continue
            r = r2
            try:
                findings, err = parse(r.text), None
            except ValueError as exc:
                findings, err = (
                    [],
                    f"unparseable reply after the answer-now retry: {exc}",
                )
        out[j] = {
            "findings": findings,
            "error": err,
            "model": r.model,
            "route": r.route,
            "cost_usd": r.cost_usd,
            "tokens": r.tokens,
            "wall_s": r.wall_s,
            "request_id": r.request_id,
            "raw_text": r.text,
            "max_tokens": mt,
            "retried_empty": first is not None,
        }
        if first is not None:
            out[j]["first_attempt"] = first
            out[j]["raw_text_first"] = first_text
            out[j]["cost_usd_total"] = round(
                float(first.get("cost_usd") or 0) + float(r.cost_usd or 0), 6
            )
    return out


def merge_quorum_retry(verdicts: dict, again: dict) -> dict:
    """Fold the loop's quorum retry (``again``) into ``verdicts`` in place: an answer replaces
    the seat's verdict (``retried``); a failure keeps the first verdict and records the
    retry's error and error class (``retry_error`` / ``retry_error_class``), so a retry
    refused at the final-stage reserve (``FloorReached``) still reads as a budget stop."""
    for j, v in again.items():
        if not v.get("error"):
            verdicts[j] = {**v, "retried": True}
        else:
            verdicts[j]["retry_error"] = v.get("error")
            if v.get("error_class"):
                verdicts[j]["retry_error_class"] = v["error_class"]
    return verdicts


def floor_refused(verdicts: dict) -> list[str]:
    """The seats refused at the final-stage reserve on their call or the quorum retry."""
    return [
        j
        for j, v in verdicts.items()
        if "FloorReached" in (v.get("error_class"), v.get("retry_error_class"))
    ]


def agree(verdicts: dict) -> dict:
    seats = sorted(set(SEATS) | set(verdicts))
    answered = [j for j, v in verdicts.items() if not v.get("error")]
    votes: dict[str, list[str]] = {}
    for j in answered:
        for cat in {f["category"] for f in verdicts[j]["findings"]}:
            if cat != "other":
                votes.setdefault(cat, []).append(j)
    agreed = sorted(
        ((c, js) for c, js in votes.items() if len(js) >= QUORUM),
        key=lambda x: (-len(x[1]), TAXONOMY.index(x[0])),
    )
    findings = (
        [
            {
                "category": cat,
                "judges": sorted(js),
                "supporting": [
                    f
                    for j in js
                    for f in verdicts[j]["findings"]
                    if f["category"] == cat
                ],
            }
            for cat, js in agreed
        ]
        if len(answered) >= QUORUM
        else []
    )
    return {
        "rule": f"{QUORUM} of {len(seats)} seats on a fixed taxonomy category; 'other' "
        f"excluded; quorum {QUORUM} answering seats",
        "seats": seats,
        "quorum": len(answered) >= QUORUM,
        "answered": answered,
        "votes": votes,
        "agreed_categories": [c for c, _ in agreed],
        "top": findings[0] if findings else None,
        # every agreed class, most votes first (multi-candidate rounds take up to N of them)
        "agreed": findings,
    }


def fake_judge_reply(role: str, prompt: str) -> str:
    """Deterministic $0 judges: claude + gpt agree on self-verification; kimi differs."""
    if role == "judge-kimi":
        f = [
            {
                "category": "spec-misread",
                "summary": "Agent skimmed the spec.",
                "evidence": "run 1",
                "general_fix": "Restate the requirements before coding.",
            }
        ]
    else:
        f = [
            {
                "category": "no-self-verification",
                "summary": "Agent did not check its output against the spec.",
                "evidence": "run 1",
                "general_fix": "Before finishing, re-read the specification and check "
                "every required behaviour.",
            }
        ]
    return json.dumps({"findings": f})
