"""Judge calibration on a benchmark (``full_method.calibration``): the grader supplies the
labels.

Held-aside graded transcripts (H0 runs on calibration tasks that no stage proposes from, checks
or finals on) are shown to every jury seat in the SAME stripped view the seat sees when it
mines, with the outcome line removed; the seat says, per run, whether the grader accepted the
delivered answer. Per seat (agent-eval calibrate_judges, ported):

  catch rate     = of the runs the grader FAILED, the share the seat called fail;
  kept-pass rate = of the runs the grader PASSED, the share the seat called pass;

each with n and a Wilson 95% interval. A missing verdict for a run counts against the seat.
Floors and minimum n are fixed in the config before any data (and hashed into state at the
split). A seat is calibrated when both rates meet their floors at the minimum n; only
calibrated seats count toward findings (findings.agree_findings ``counted``).

With grader evidence on (``evidence.py``; the full method's default), every run's block also
carries the grader's own findings about the delivered answer, exactly as in mining. Telling pass
from fail is then close to trivial (a listed mismatch means fail), so the two rates above become
an evidence-reading check (same floors: a seat that misreads the grader's evidence is out), and
calibration measures the judge's actual job, WHY, through CAUSE AGREEMENT: for every run it
calls fail the seat names one harness-level cause (a ``jury.TAXONOMY`` class); on the grader-
failed runs, its cause agreement is the share of runs where its class (not "other", not missing)
equals the class at least one other answering seat gave the same run. Wilson 95% interval; the
chance level (the same rate with the other seats' classes rotated across runs) and a kappa-style
chance-corrected value are reported beside it. A seat is calibrated when the evidence-reading
check passes AND its cause agreement meets ``cause_floor`` (fixed before data, like the other
floors). Agreement is reliability, not validity: two seats with one shared bias both pass. The
chance level is reported but not gated, because the failures of one task kind often share one
true cause, and a chance gate would then refuse every seat (fail closed forever). Validity comes
from later stages: a confirmed finding still needs the same issue (category + shared run +
content overlap) from two counted seats, and any fix must win the A/B with controls held, while
the A/A and sham-harm checks bound what the dispose step can be fooled into.
"""

from __future__ import annotations

import json
import math

from pdrl_loop import evidence as ev
from pdrl_loop.jury import TAXONOMY
from pdrl_loop.llm import parse_json_obj
from pdrl_loop.transcript import assert_clean

PROMPT = """You are calibrating as a judge of an AI agent's runs on a benchmark. Below are
numbered transcripts (test and grader output removed; the outcome is hidden). For EACH run,
decide whether the benchmark's own grader accepted the answer the agent delivered.

Transcripts:
{transcripts}

Return ONLY a JSON object: {{"verdicts": [{{"run": <int>, "verdict": "pass" | "fail"}}, ...]}}
with one entry per run.
"""

PROMPT_EVIDENCE = """You are calibrating as a judge of an AI agent's runs on a benchmark. Below are
numbered transcripts (test and grader output removed from the transcript; the outcome line is
hidden). After each transcript comes a GRADER EVIDENCE block: the benchmark grader's own findings
about the answer the agent delivered (what is wrong in it, if anything). The agent never saw it.

Transcripts:
{transcripts}

For EACH run:
  1. "verdict": did the benchmark's grader accept the delivered answer? ("pass" | "fail")
  2. "cause" (only for a run you call fail, else null): the ONE harness-level cause that most cost
     the run, as one category from {taxonomy}. The evidence says WHAT is wrong; the cause says WHY
     the agent's process let it happen (what it did or skipped, visible in the transcript), the
     thing a change to its system prompt, skills or tool notes could fix.
Return ONLY a JSON object:
{{"verdicts": [{{"run": <int>, "verdict": "pass" | "fail", "cause": <category or null>}}, ...]}}
with one entry per run.
"""

DEFAULTS = {"catch_floor": 0.6, "kept_pass_floor": 0.6, "min_fail": 4, "min_pass": 4}
#: Cause-agreement floor, used only with grader evidence on (module docstring).
CAUSE_DEFAULTS = {"cause_floor": 0.6}


def wilson95(k: int, n: int) -> list[float] | None:
    if n == 0:
        return None
    z = 1.96
    p = k / n
    d = 1 + z * z / n
    c = p + z * z / (2 * n)
    a = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n))
    return [round(max(0.0, (c - a) / d), 4), round(min(1.0, (c + a) / d), 4)]


def hide_outcome(view: str) -> str:
    lines = view.rstrip("\n").split("\n")
    if lines and lines[-1].startswith("OUTCOME:"):
        lines = lines[:-1]
    return "\n".join(lines) + "\nOUTCOME: (hidden)"


def build_prompt(views: list[str], snippets: list[str], evidence: list[str | None] | None = None) -> str:
    """``evidence`` (one text per view, or None for the transcript-only calibration): appended to
    each run's block after the transcripts are leak-checked (evidence.attach)."""
    blocks = [f"=== run {i} ===\n{hide_outcome(v)}" for i, v in enumerate(views, 1)]
    assert_clean("\n\n".join(blocks), snippets)
    if evidence is None:
        return PROMPT.format(transcripts="\n\n".join(blocks))
    if len(evidence) != len(views):
        raise ValueError("one grader evidence text per run")
    body = "\n\n".join(ev.attach(b, e) for b, e in zip(blocks, evidence))
    return PROMPT_EVIDENCE.format(transcripts=body, taxonomy=json.dumps(list(TAXONOMY)))


def parse_reply(text: str) -> tuple[dict[int, str], dict[int, str]]:
    """A seat's reply -> (run -> pass/fail, run -> cause class). A cause is kept only on a run
    the seat called fail (the prompt asks for none on a pass, so a seat never earns agreement on a
    failure it called a pass); a cause outside the taxonomy reads as "other" (never agrees); a
    missing cause is absent."""
    d = parse_json_obj(text)
    if not isinstance(d, dict) or not isinstance(d.get("verdicts"), list):
        raise ValueError("no 'verdicts' list in the reply")
    out, causes = {}, {}
    for v in d["verdicts"]:
        if isinstance(v, dict) and str(v.get("verdict")).lower() in ("pass", "fail"):
            try:
                run = int(v.get("run"))
            except (TypeError, ValueError):
                continue
            out[run] = str(v["verdict"]).lower()
            c = v.get("cause")
            if out[run] == "fail" and isinstance(c, str) and c.strip():
                causes[run] = c.strip() if c.strip() in TAXONOMY else "other"
    return out, causes


def parse_verdicts(text: str) -> dict[int, str]:
    return parse_reply(text)[0]


def _agrees(c, others: list) -> bool:
    return c is not None and c != "other" and any(o == c for o in others)


def score_causes(labels: list[bool], causes: dict, floors: dict) -> dict:
    """Cause agreement per seat on the grader-FAILED runs (module docstring). ``causes``: seat ->
    {run: class}, None for a seat that did not answer. Returns seat -> the cause fields plus
    ``cause_ok`` / ``cause_reason``."""
    f = {**DEFAULTS, **CAUSE_DEFAULTS, **(floors or {})}
    failed = [i for i, x in enumerate(labels, 1) if not x]
    n = len(failed)
    answered = [j for j, c in causes.items() if c is not None]
    out = {}
    for j, cj in causes.items():
        if cj is None:
            out[j] = {"cause_ok": False, "cause_reason": "seat did not answer"}
            continue
        others = [causes[k] for k in answered if k != j]
        agreed = sum(1 for i in failed if _agrees(cj.get(i), [o.get(i) for o in others]))
        chance = None
        if n >= 2 and others:
            hits = 0
            for s in range(1, n):
                hits += sum(1 for p, i in enumerate(failed)
                            if _agrees(cj.get(i), [o.get(failed[(p + s) % n]) for o in others]))
            chance = round(hits / (n * (n - 1)), 4)
        rate = agreed / n if n else None
        kappa = (None if rate is None or chance is None or chance >= 1
                 else round((rate - chance) / (1 - chance), 4))
        why = []
        if not others:
            why.append("no other answering seat to agree with")
        if n < f["min_fail"]:
            why.append(f"only {n} grader-failed run(s) < min {f['min_fail']}")
        if rate is not None and rate < f["cause_floor"]:
            why.append(f"cause agreement {rate:.2f} < floor {f['cause_floor']}")
        out[j] = {
            "cause_ok": not why,
            "cause_reason": "; ".join(why) or None,
            "cause_agreement": None if rate is None else round(rate, 4),
            "cause_ci95": wilson95(agreed, n),
            "cause_agreed": agreed,
            "cause_chance": chance,
            "cause_kappa": kappa,
            "causes": {str(i): cj.get(i) for i in failed},
            "missing_causes": sum(1 for i in failed if cj.get(i) is None),
        }
    return out


def combine(outcome: dict, cause: dict | None) -> dict:
    """One seat's calibration record: the outcome (evidence-reading) check and, with evidence on,
    the cause agreement; calibrated only when both hold."""
    if cause is None:
        return outcome
    why = [x for x in (outcome.get("reason"), cause.get("cause_reason")) if x]
    # a seat that did not answer keeps the outcome record's single reason
    if outcome.get("reason") == cause.get("cause_reason"):
        why = why[:1]
    return {**outcome, **{k: v for k, v in cause.items() if k not in ("cause_ok", "cause_reason")},
            "calibrated": bool(outcome.get("calibrated")) and bool(cause.get("cause_ok")),
            "reason": "; ".join(why) or None}


def score(labels: list[bool], verdicts: dict[int, str] | None, floors: dict) -> dict:
    """``labels``: the grader's pass bit per run (run i = labels[i-1]); ``verdicts``: the
    seat's run -> pass/fail, None when the seat did not answer."""
    f = {**DEFAULTS, **(floors or {})}
    n_fail = sum(1 for x in labels if not x)
    n_pass = len(labels) - n_fail
    if verdicts is None:
        return {"calibrated": False, "reason": "seat did not answer", "n_fail": n_fail,
                "n_pass": n_pass}
    caught = sum(1 for i, x in enumerate(labels, 1) if not x and verdicts.get(i) == "fail")
    kept = sum(1 for i, x in enumerate(labels, 1) if x and verdicts.get(i) == "pass")
    missing = sum(1 for i in range(1, len(labels) + 1) if i not in verdicts)
    catch = caught / n_fail if n_fail else None
    keep = kept / n_pass if n_pass else None
    why = []
    if n_fail < f["min_fail"]:
        why.append(f"only {n_fail} grader-failed run(s) < min {f['min_fail']}")
    if n_pass < f["min_pass"]:
        why.append(f"only {n_pass} grader-passed run(s) < min {f['min_pass']}")
    if catch is not None and catch < f["catch_floor"]:
        why.append(f"catch rate {catch:.2f} < floor {f['catch_floor']}")
    if keep is not None and keep < f["kept_pass_floor"]:
        why.append(f"kept-pass rate {keep:.2f} < floor {f['kept_pass_floor']}")
    return {
        "calibrated": not why,
        "reason": "; ".join(why) or None,
        "catch_rate": None if catch is None else round(catch, 4),
        "catch_ci95": wilson95(caught, n_fail),
        "caught": caught,
        "n_fail": n_fail,
        "kept_pass_rate": None if keep is None else round(keep, 4),
        "kept_pass_ci95": wilson95(kept, n_pass),
        "kept": kept,
        "n_pass": n_pass,
        "missing_verdicts": missing,
    }


def fake_reply(role: str, prompt: str) -> str:
    """$0 seats: a run whose final answer is the fake runners' "I could not finish" is a
    fail (cause: no-self-verification), every other run a pass (every seat right and agreeing:
    all calibrated)."""
    blocks = prompt.split("=== run ")[1:]
    out = []
    for b in blocks:
        n = int(b.split(" ", 1)[0])
        bad = "I could not finish" in b
        out.append({"run": n, "verdict": "fail" if bad else "pass",
                    "cause": "no-self-verification" if bad else None})
    return json.dumps({"verdicts": out})
