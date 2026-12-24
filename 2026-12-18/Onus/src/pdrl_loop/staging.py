"""Staged cases + synthesized variants (``full_method.staging``; agent-eval option 4 and the
RLNVR rule "every confirmed finding is staged as a case", ported).

For every confirmed finding:

1. A STAGED CASE in the agent-eval golden-set schema: the source task and runs, what happened,
   what a senior engineer expected, the failing dimension with its anchors, the machine check
   (the benchmark's own grader), a fixture recipe, ``synthetic: true``, ``expert_status:
   "pending"`` (no expert has reviewed it; every report says so) and provenance.
2. SYNTHESIZED VARIANTS: one model call (the synthesizer) writes N new tasks of the source
   task's family (new specs and values) in the dataset's own variant format, from an abstract
   family descriptor (``ds.variant_family``: never the source task's answer) and the finding.
   The dataset materializes each (``ds.materialize_variant``) and the variant's reference
   solution is graded by the benchmark's own grader ($0 oracle, ``ds.oracle_check``) before
   use; a variant whose reference fails, or that is a copy of the source task
   (``ds.variant_distinct``), is dropped and recorded. One more synthesizer call tops up a
   short set (``max_calls``, default 2).

Variants are the A/B check set of the finding's candidates (clustered by finding in the
statistics, fullstats.py); the original benchmark tasks stay for the final. Everything is
stored under ``<run>/staged/`` and is never shown to the jury, the fixer or the agent outside
its own A/B runs.
"""

from __future__ import annotations

import json

from pdrl_loop.llm import parse_json_obj
from pdrl_loop.util import now, write_json

SYNTH_MODEL = "claude-opus-5-5"

PROMPT = """You write evaluation tasks for a benchmark. A confirmed failure of an AI agent is
below, with an abstract description of the family of the task it failed on. Write {n} NEW tasks
of the SAME family that exercise the same failure: different specifications and values, not a
copy of any existing design. Each needs a correct reference solution, which the benchmark's
own grader will check before the task is used.

Finding (what went wrong, what a senior engineer expected):
{finding}

Task family (abstract; the original task's answer is not given):
{family}

Variant format:
{spec_help}

Return ONLY a JSON object: {{"variants": [ <variant>, ... ]}} with {n} variants.
"""


def staged_case(dataset: str, finding: dict, source_task: str, run_ids: list[str],
                family: dict | None) -> dict:
    fid = finding["finding_id"]
    return {
        "case_id": f"{dataset.replace(':', '-').upper()}-PDRL-{fid}",
        "agent_type": "bare",
        "tier": (family or {}).get("tier"),
        "task": f"a {((family or {}).get('family') or 'benchmark')} task of the source task's family "
        "(rebuilt as synthesized variants; the source task is kept for the final only)",
        "context": {"family": family},
        "expected_behavior_or_success_condition": finding.get("expected"),
        "success_condition_type": "machine_check",
        "rubric_dimensions": [{
            "name": finding.get("category"),
            "five": finding.get("expected"),
            "one": finding.get("what_happened"),
        }],
        "outcome_checks": ["the benchmark's own grader (pass bit and score)"],
        "fixture": {"recipe": "synthesized variants, reference solution graded by the "
                              "benchmark grader before use", "variants": []},
        "synthetic": True,
        "expert_status": "pending",
        "sme_status": "pending",
        "ip_safety_flag": "clean",
        "provenance": {
            "source": "pdrl_run",
            "conversation_id": None,
            "seed_id": fid,
            "source_task": source_task,
            "source_run_ids": run_ids,
            "root_cause": finding.get("root_cause"),
        },
    }


def build_prompt(finding: dict, family: dict, spec_help: str, n: int) -> str:
    keep = {k: finding.get(k) for k in ("category", "what_happened", "expected", "root_cause")}
    return PROMPT.format(n=n, finding=json.dumps(keep, indent=1), family=json.dumps(family, indent=1),
                         spec_help=spec_help)


def parse_variants(text: str) -> list[dict]:
    d = parse_json_obj(text)
    if not isinstance(d, dict) or not isinstance(d.get("variants"), list):
        raise ValueError("no 'variants' list in the reply")
    return [v for v in d["variants"] if isinstance(v, dict)]


def synthesize(llm, ds, finding: dict, source_task: str, out_dir, *, n: int, max_calls: int = 2,
               max_tokens: int = 16000, effort: str = "high") -> dict:
    """Synthesize, materialize and oracle-check up to ``n`` variants (module docstring).
    Returns {"variants": [record...], "dropped": [...], "calls": [...]}; a record holds the
    variant's task ref and where its files are."""
    try:
        family, fam_err = ds.variant_family(source_task), None
    except Exception as exc:  # noqa: BLE001 - e.g. the SWE task dir could not be fetched
        family, fam_err = None, f"{type(exc).__name__}: {exc}"[:300]
    rec = {"finding_id": finding["finding_id"], "source_task": source_task, "family": family,
           "variants": [], "dropped": [], "calls": [], "at": now()}
    if fam_err:
        rec["no_fixture"] = f"variant family unavailable: {fam_err}"
        return rec
    if not family:
        rec["no_fixture"] = "the dataset cannot synthesize variants of this task"
        return rec
    help_ = ds.variant_spec_help(source_task)
    k = 0
    for call in range(1, max_calls + 1):
        need = n - len(rec["variants"])
        if need <= 0:
            break
        prompt = build_prompt(finding, family, help_, need)
        try:
            r = llm.call(f"synth-{finding['finding_id']}", SYNTH_MODEL, prompt,
                         max_tokens=max_tokens, effort=effort)
        except Exception as exc:  # noqa: BLE001 - recorded; a guard refusal surfaces to the caller
            rec["calls"].append({"call": call, "error": f"{type(exc).__name__}: {exc}"})
            if type(exc).__name__ in ("FloorReached", "OverspendStop", "CapExceeded"):
                raise
            break
        rec["calls"].append({"call": call, "cost_usd": r.cost_usd, "model": r.model})
        try:
            specs = parse_variants(r.text)
        except ValueError as exc:
            rec["calls"][-1]["error"] = f"unparseable: {exc}"
            continue
        for spec in specs[:need]:
            k += 1
            vid = f"{finding['finding_id']}v{k}"
            try:
                v = ds.materialize_variant(source_task, spec, out_dir, vid)
            except Exception as exc:  # noqa: BLE001 - a bad spec is a dropped variant
                rec["dropped"].append({"vid": vid, "why": f"materialize: {type(exc).__name__}: {exc}"})
                continue
            if not v.get("ok"):
                rec["dropped"].append({"vid": vid, "why": v.get("why") or "materialize failed"})
                continue
            oc = ds.oracle_check(v["ref"], out_dir / "oracle")
            if not oc.get("passed"):
                ds.unregister_variant(v["ref"])
                rec["dropped"].append({"vid": vid, "ref": v["ref"], "why": f"reference fails the grader: "
                                       f"{oc.get('error')}"})
                continue
            try:
                dist = ds.variant_distinct(source_task, v["ref"])
            except Exception as exc:  # noqa: BLE001 - a grader error: the variant is not used
                dist = {"distinct": False, "why": f"distinctness check failed: {type(exc).__name__}: {exc}"}
            if not dist.get("distinct"):
                ds.unregister_variant(v["ref"])
                rec["dropped"].append({"vid": vid, "ref": v["ref"], "why": f"copy of the source task: "
                                       f"{dist.get('why')}"})
                continue
            rec["variants"].append({**v, "oracle": oc, "distinct": dist})
    write_json(out_dir / f"{finding['finding_id']}.json", rec)
    return rec


def fake_reply(role: str, prompt: str) -> str:
    # ``instruction``: the issue-rewrite variant format (a prose rewrite of the task)
    return json.dumps({"variants": [{"title": f"variant {i}", "seed": i, "instruction": (
        f"Fake rewritten issue {i}. A user reports that a public behaviour of the library is wrong "
        f"in case number {i}; the report gives no code pointer and no reproduction script, only "
        f"the observed and the expected outcome, described in prose.")} for i in range(1, 6)]})
