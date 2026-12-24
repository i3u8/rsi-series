"""Fixer: one Claude call turns the agreed finding into ONE harness edit plus a declarative
unit test. The loop only calls it when the jury reached 2-of-3 agreement on a finding class
(``loop.stage_fix`` skips the fix and the A/B otherwise, status "skipped_no_consensus");
``propose(agreed=None)`` keeps the generic-hardening fallback for direct callers only.

Checks before a candidate exists:
* the edit touches one editable text file (system_prompt.md, skills/<x>.md, tools.json);
* leak check: no added line and no unit-test string names a dataset task id, module
  name or testbench string (leak.check) -> rejected, and the fixer is asked again with
  the reason (up to ``attempts`` calls in all, each under the cost guard);
* the unit test passes on the candidate and is recorded as discriminating when it
  fails on the incumbent.
"""

from __future__ import annotations

import json
from pathlib import Path

from pdrl_loop.harness import EditRejected, Harness, run_unit_test
from pdrl_loop.leak import LeakTerms, check
from pdrl_loop.llm import parse_json_obj

FIXER_MODEL = "claude-opus-5-5"

PROMPT = """You maintain an AI coding agent's HARNESS (text only: system prompt, skills,
tool notes). Make exactly ONE edit to ONE file that addresses the finding below, in a
way that helps on ANY task of this kind. Never name a specific task, module, file, test
or expected value.

Finding ({source}):
{finding}

Current harness files (path -> content):
{files}

Editable: "system_prompt.md", "tools.json" (shape {{"guidance": {{"<tool>": "<note>"}}}}), or
"skills/<short-name>.md" (new or existing).
{behaviour}{feedback}
Return ONLY a JSON object:
{{"file": "<path>", "new_content": "<the whole new file content>",
  "rationale": "<one sentence>",
  "unit_test": {{"file": "<path or RENDERED>", "must_contain": ["..."], "must_not_contain": []}},
  "expected_behaviour": {{"summary": "...", "all_of": [...], "any_of": [...]}}}}
"""

#: The expected_behaviour instructions both fixers show (behaviour.py: shape, matching).
BEHAVIOUR_INSTRUCTIONS = r"""
With the edit, return "expected_behaviour": the actions a run's transcript must show when the
agent ACTED on your change (not merely read it). It is matched against the agent's own tool
calls (the tool name and its JSON input: commands it runs, file contents it writes) and its own
text, never against tool output. Shape:
  {"summary": "<one sentence>", "all_of": [<pattern>, ...], "any_of": [<pattern>, ...]}
  <pattern> = {"tool": "<regex on the tool name>", "input": "<regex on the tool input>"}
              (one or both keys; both must match the same call) or {"text": "<regex>"}
1 to 6 patterns, case-insensitive, specific to the behaviour your change asks for (a pattern that
matches about any run is rejected). Example for "run a DC sweep of the load":
  {"summary": "runs a DC sweep", "all_of": [{"input": "\\.dc\\s|\\.dc\\("}]}
Same rule as the edit: never name a task, module, file, test or expected value.
"""

#: Shown with the excerpts (behaviour.tool_excerpts) of the agent's own failing runs.
EXCERPTS_HEADER = """
TOOL CALLS THE AGENT ACTUALLY MADE in the failing runs (verbatim excerpts of the tool name
and its JSON input, the exact string an "input" pattern is matched on; task names redacted).
Write your expected_behaviour patterns against THESE idioms: the language, libraries, calls
and commands this agent really uses (for example a Python library API rather than a file
format it never writes). A pattern for an idiom that appears nowhere here will most likely
match no run at all, and a spec that matches no run is discarded as unreliable.
"""


def behaviour_block(excerpts: list[str] | None) -> str:
    """The expected_behaviour instructions plus the agent's real tool-call excerpts."""
    if not excerpts:
        return BEHAVIOUR_INSTRUCTIONS
    return (
        BEHAVIOUR_INSTRUCTIONS
        + EXCERPTS_HEADER
        + "\n".join(f"- {x}" for x in excerpts)
        + "\n"
    )


def fixer_note_block(note: str | None) -> str:
    """The note to the fixer from the previous round's A/B (behaviour.ignored_note)."""
    return f"\nNOTE FROM THE PREVIOUS ROUND'S A/B: {note}.\n" if note else ""


def reply_behaviour(edit: dict, *, required: bool) -> dict | None:
    """The reply's validated expected_behaviour spec (behaviour.validate_spec), None when it
    is omitted and not required; a malformed or (required) missing spec raises ValueError,
    a rejected attempt the fixer is asked again for."""
    from pdrl_loop.behaviour import SpecError, validate_spec

    if "expected_behaviour" not in edit or edit.get("expected_behaviour") is None:
        if required:
            raise SpecError("expected_behaviour is required (see the shape above)")
        return None
    return validate_spec(edit["expected_behaviour"])


GENERIC = {
    "category": "generic-hardening",
    "summary": "No 2-of-3 finding; propose a generic hardening.",
    "general_fix": "Add a short, task-agnostic self-check step before the agent finishes.",
}


def validate_reply_shape(edit: object) -> dict:
    """Check a fixer reply's shape (text and package fixers alike) and return its unit test.
    A malformed reply raises ValueError, which the caller records as a rejected attempt and
    asks again, instead of an AttributeError ending the fix stage (or a must_contain STRING
    being iterated per character by the leak check and the unit test)."""
    if not isinstance(edit, dict):
        raise ValueError("reply is not a JSON object")
    # a default only for an OMITTED field; every supplied value is type-checked (a falsey
    # wrong-type value such as {"file": 0} must not pass as the default target RENDERED)
    test = edit["unit_test"] if "unit_test" in edit else {}
    if not isinstance(test, dict):
        raise ValueError("unit_test must be a JSON object")
    if "file" in test and not isinstance(test["file"], str):
        raise ValueError("unit_test.file must be a string")
    for k in ("must_contain", "must_not_contain"):
        if k not in test:
            continue
        v = test[k]
        if not isinstance(v, list) or not all(isinstance(x, str) for x in v):
            raise ValueError(f"unit_test.{k} must be a list of strings")
    return test


def propose(
    llm,
    incumbent: Harness,
    agreed: dict | None,
    terms: LeakTerms,
    out_dir: Path,
    *,
    attempts: int = 2,
    max_tokens: int = 16000,
    effort: str = "high",
    cand_name: str = "H1",
    surface: dict | None = None,
    require_behaviour: bool = False,
    note: str | None = None,
    excerpts: list[str] | None = None,
    require_discriminating: bool = False,
) -> dict:
    """``require_discriminating`` (full method): the failing-then-passing rule, a candidate
    whose unit test does not FAIL on the incumbent is rejected and the fixer asked again (the
    loop re-checks it at acceptance). ``note``: the previous round's A/B note (behaviour.ignored_note), shown on every
    attempt; ``require_behaviour``: a reply without an expected_behaviour spec is rejected;
    ``excerpts``: the agent's own tool calls in the failing runs (behaviour.tool_excerpts),
    shown so the spec targets the idioms the agent really uses."""
    if getattr(incumbent, "kind", "text") == "agent_packages":
        from pdrl_loop.plugins import load

        return load().propose_package(
            llm,
            incumbent,
            agreed,
            terms,
            out_dir,
            attempts=attempts,
            max_tokens=max_tokens,
            effort=effort,
            cand_name=cand_name,
            surface=surface,
            require_behaviour=require_behaviour,
            note=note,
            excerpts=excerpts,
        )
    from pdrl_loop.behaviour import spec_leak, spec_texts

    finding = agreed or GENERIC
    source = "2-of-3 jury agreement" if agreed else "none agreed: generic hardening"
    note_block = fixer_note_block(note)
    history, feedback = [], ""
    files_json = json.dumps(incumbent.files(), indent=1)
    for i in range(1, attempts + 1):
        prompt = PROMPT.format(
            source=source,
            finding=json.dumps(finding, indent=1)[:6000],
            files=files_json,
            behaviour=behaviour_block(excerpts),
            feedback=note_block + feedback,
        )
        try:
            r = llm.call(
                "fixer", FIXER_MODEL, prompt, max_tokens=max_tokens, effort=effort
            )
        except Exception as exc:  # noqa: BLE001
            history.append({"attempt": i, "error": f"{type(exc).__name__}: {exc}"})
            break
        rec = {
            "attempt": i,
            "model": r.model,
            "route": r.route,
            "cost_usd": r.cost_usd,
            "tokens": r.tokens,
        }
        try:
            edit = parse_json_obj(r.text)
            test = validate_reply_shape(edit)
            spec = reply_behaviour(edit, required=require_behaviour)
            cand_root = Path(out_dir) / "harness" / f"{cand_name}.try{i}"
            cand, diff = incumbent.apply_edit(
                cand_root,
                file=str(edit.get("file", "")),
                new_content=str(edit.get("new_content", "")),
                name=cand_name,
            )
            # Only must_contain strings end up in the harness the agent sees; must_not_contain
            # asserts a term is ABSENT (the fixer obeying "remove term X" writes X there), so it
            # cannot leak and is not scanned.
            # the behaviour spec is scanned too: it must not carry a task id or graded value
            test_strings = [str(s) for s in (test.get("must_contain") or [])]
            leak = spec_leak(
                check(diff, terms, extra_texts=test_strings + spec_texts(spec)),
                spec,
                terms,
            )
            rec.update(
                file=edit.get("file"),
                rationale=edit.get("rationale"),
                diff=diff,
                unit_test=test,
                expected_behaviour=spec,
                leak=leak,
            )
            if not leak["clean"]:
                rec["rejected"] = "leak"
                feedback = (
                    "\nYOUR PREVIOUS EDIT WAS REJECTED: it named dataset-specific terms "
                    f"({', '.join(h['term'] for h in leak['hits'][:10])}). Remove every such term.\n"
                )
                history.append(rec)
                continue
            ut_c = run_unit_test(cand, test)
            ut_i = run_unit_test(incumbent, test)
            rec.update(
                unit_test_candidate=ut_c,
                unit_test_incumbent=ut_i,
                discriminating=bool(ut_c["passed"] and not ut_i["passed"]),
            )
            if not ut_c["passed"]:
                rec["rejected"] = "unit test fails on candidate"
                feedback = f"\nYOUR PREVIOUS UNIT TEST FAILED ON YOUR OWN EDIT: {ut_c}. Fix the edit or the test.\n"
                history.append(rec)
                continue
            if require_discriminating and ut_i["passed"]:
                rec["rejected"] = "unit test does not fail on the incumbent (failing-then-passing rule)"
                feedback = (
                    "\nYOUR PREVIOUS UNIT TEST ALSO PASSES ON THE CURRENT HARNESS, so it does not show "
                    "your change is in place. Write a test that FAILS on the current harness and "
                    "PASSES with your edit.\n"
                )
                history.append(rec)
                continue
            final = Path(out_dir) / "harness" / cand_name
            if final.exists():
                import shutil

                shutil.rmtree(final)
            cand_root.rename(final)
            (Path(out_dir) / "harness" / f"{cand_name}.diff").write_text(diff)
            rec["accepted_as_candidate"] = True
            history.append(rec)
            return {
                "finding_source": source,
                "finding": finding,
                "candidate": str(final),
                "candidate_sha": Harness(final).sha,
                "diff": diff,
                "expected_behaviour": spec,
                "unit_test": test,
                "discriminating": rec["discriminating"],
                "fixer_note": note,
                "attempts": history,
            }
        except (ValueError, EditRejected) as exc:
            rec["rejected"] = f"{type(exc).__name__}: {exc}"
            feedback = f"\nYOUR PREVIOUS REPLY WAS REJECTED: {exc}\n"
            history.append(rec)
    return {
        "finding_source": source,
        "finding": finding,
        "candidate": None,
        "fixer_note": note,
        "attempts": history,
    }


FAKE_BODY = (
    "Before finishing, re-read the specification line by line and check that every "
    "required input, output and behaviour is implemented; run a quick self-check of "
    "your own if a simulator or interpreter is available."
)


def make_fake_fixer(leak_example: str | None):
    """Deterministic $0 fixer. With ``leak_example`` (a real task id) its FIRST reply leaks
    it, proving the leak check rejects it; the retry is clean."""
    state = {"n": 0}

    def reply(role: str, prompt: str) -> str:
        state["n"] += 1
        from pdrl_loop.plugins import available

        plugin = available()
        if (
            plugin is not None and plugin.PKG_MARKER in prompt
        ):  # a plugin's harness kind: the same edit in that harness's shape
            return plugin.fake_package_reply(state["n"], leak_example, prompt)
        body = FAKE_BODY
        if leak_example and state["n"] == 1:
            body += f" For example, {leak_example} needs this."
        # later calls (more rounds / candidates) edit a new skill file, so each is a real change
        name = "self-check" if state["n"] <= 2 else f"self-check-{state['n']}"
        return json.dumps(
            {
                "file": f"skills/{name}.md",
                "new_content": body + "\n",
                "rationale": "Agreed finding: the agent finishes without checking its output.",
                "unit_test": {
                    "file": "RENDERED",
                    "must_contain": ["re-read the specification"],
                    "must_not_contain": [],
                },
                "expected_behaviour": FAKE_BEHAVIOUR,
            }
        )

    return reply


#: The $0 fake fixer's behaviour marker: a self-check run through an interpreter or simulator.
FAKE_BEHAVIOUR = {
    "summary": "runs its own self-check through an interpreter or simulator",
    "any_of": [{"tool": "bash", "input": "python|ngspice|iverilog|vvp"}],
}
