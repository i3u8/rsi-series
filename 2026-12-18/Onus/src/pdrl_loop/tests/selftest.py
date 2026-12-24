"""$0 self-checks (no dataset, no network). ``python -m pdrl_loop selftest``."""

from __future__ import annotations

import json
import tempfile
from pathlib import Path

from pdrl_loop.cost import (
    CapExceeded,
    CapUnenforceable,
    CostGuard,
    Unpriced,
    worst_case_usd,
)
from pdrl_loop.harness import EditRejected, Harness, run_unit_test
from pdrl_loop.jury import agree
from pdrl_loop.leak import LeakTerms, add_task_id, add_text, check
from pdrl_loop.llm import LLM, parse_json_obj
from pdrl_loop.stats import criteria, decide, hierarchical_bootstrap_lb, wilson_lcb
from pdrl_loop.transcript import (
    REDACT_MARK,
    STRIP_MARK,
    assert_clean,
    from_stream_json,
    render,
    strip,
)


def _check(name, cond, results):
    results.append((name, bool(cond)))


def core_tests(res, tmp: Path) -> None:
    """v1 checks: cost guard, leak, strip, stats, harness, fixer."""

    # cost guard
    g = CostGuard(1.0, tmp / "ledger.jsonl")
    r1 = g.reserve("a", 0.6)
    try:
        g.reserve("b", 0.5)
        _check("guard refuses over-cap reservation", False, res)
    except CapExceeded:
        _check("guard refuses over-cap reservation", True, res)
    g.settle(r1, 0.2)
    _check(
        "guard settles metered cost",
        abs(g.spent - 0.2) < 1e-9 and g.remaining() > 0.79,
        res,
    )
    g0 = CostGuard(0.0, tmp / "ledger0.jsonl")
    try:
        g0.reserve("paid", 0.0001)
        _check("cap 0 refuses any paid call", False, res)
    except CapExceeded:
        _check("cap 0 refuses any paid call", True, res)
    try:
        worst_case_usd("no-such-model", "x", 10)
        _check("unpriced model refused", False, res)
    except Unpriced:
        _check("unpriced model refused", True, res)
    try:
        LLM(g).call("judge", "gpt-6-sol", "x", max_tokens=10, transport="cli")
        _check("CLI transport refused (no hard cap)", False, res)
    except CapUnenforceable:
        _check("CLI transport refused (no hard cap)", True, res)
    _check(
        "worst case = in + max_out",
        abs(
            worst_case_usd("claude-opus-5-5", "x" * 3000, 1000)
            - ((3000 + 256) * 4 + (1000 + 64) * 20) / 1e6
        )
        < 1e-12,
        res,
    )

    # leak
    t = LeakTerms()
    add_task_id(t, "Prob001_zero")
    add_text(t, "module Dual_Edge_Detector(input clk);", is_test=False)
    add_text(t, '$display("Hint: Output zero has mismatches");', is_test=True)
    _check(
        "leak: task id caught", not check("+Remember Prob001_zero\n", t)["clean"], res
    )
    _check("leak: id prefix caught", not check("+see Prob001 style\n", t)["clean"], res)
    _check(
        "leak: module name caught",
        not check("+name it dual_edge_detector\n", t)["clean"],
        res,
    )
    _check(
        "leak: tb string caught",
        not check("+print Hint: Output zero has mismatches\n", t)["clean"],
        res,
    )
    _check(
        "leak: generic text clean",
        check("+Before finishing, re-read the specification.\n", t)["clean"],
        res,
    )
    _check("leak: removed lines ignored", check("-Prob001_zero\n", t)["clean"], res)
    add_text(t, '$display("overflow"); $display("cnt_q_mismatch");', is_test=True)
    _check(
        "leak: lone plain tb word is vocabulary",
        check("+check overflow and wraparound\n", t)["clean"],
        res,
    )
    _check(
        "leak: tb identifier still caught",
        not check("+watch cnt_q_mismatch\n", t)["clean"],
        res,
    )

    # transcript stripping
    lines = [
        json.dumps(
            {
                "type": "assistant",
                "message": {
                    "content": [
                        {
                            "type": "tool_use",
                            "id": "a",
                            "name": "Bash",
                            "input": {"command": "pytest tests/ -q"},
                        },
                        {
                            "type": "tool_use",
                            "id": "b",
                            "name": "Bash",
                            "input": {"command": "vvp sim"},
                        },
                    ]
                },
            }
        ),
        json.dumps(
            {
                "type": "user",
                "message": {
                    "content": [
                        {
                            "type": "tool_result",
                            "tool_use_id": "a",
                            "content": "SECRET-GRADER-LINE 3 failed",
                        },
                        {
                            "type": "tool_result",
                            "tool_use_id": "b",
                            "content": "Mismatches: 4 in 20 samples\nok",
                        },
                    ]
                },
            }
        ),
    ]
    ev, st = strip(from_stream_json(lines))
    txt = render(ev, outcome="fail")
    _check(
        "strip: test command output removed",
        STRIP_MARK in txt and "SECRET-GRADER-LINE" not in txt,
        res,
    )
    _check(
        "strip: verdict line redacted",
        REDACT_MARK in txt and "Mismatches: 4" not in txt,
        res,
    )
    try:
        assert_clean(
            txt + "Mismatches: 4 in 20 samples", ["Mismatches: 4 in 20 samples"]
        )
        _check("assert_clean fails closed", False, res)
    except RuntimeError:
        _check("assert_clean fails closed", True, res)

    # stats
    _check("wilson lcb 5/5 < 0.9", wilson_lcb(5, 5) < 0.9, res)
    _check("wilson lcb 30/30 >= 0.9", wilson_lcb(30, 30) >= 0.9, res)
    good = {f"t{i}": ([0, 0, 1, 0, 0], [1, 1, 1, 1, 0]) for i in range(10)}
    _check(
        "bootstrap: clear gain has lb > 0",
        hierarchical_bootstrap_lb(good, alpha=0.05, n_boot=500, seed=1)["lower_bound"]
        > 0,
        res,
    )
    null = {f"t{i}": ([1, 0, 1, 0, 1], [1, 0, 1, 0, 1]) for i in range(10)}
    c = criteria(0.05, 500, 1, 0.0, 0.9)
    _check("decide: no gain rejected", not decide(null, [], c)["accept"], res)
    harm = dict(good)
    harm["t0"] = ([1, 1, 1, 1, 1], [0, 0, 0, 0, 0])
    _check(
        "decide: protected-task harm rejected",
        not decide(harm, ["t0"], c)["accept"],
        res,
    )
    _check("decide: clean gain accepted", decide(good, [], c)["accept"], res)

    # jury agreement
    v = {
        "claude": {"findings": [{"category": "spec-misread"}]},
        "gpt": {"findings": [{"category": "spec-misread"}]},
        "kimi": {"findings": [{"category": "tool-misuse"}]},
    }
    _check("agree: 2-of-3 found", agree(v)["top"]["category"] == "spec-misread", res)
    v2 = {
        "claude": {"findings": [{"category": "other"}]},
        "gpt": {"findings": [{"category": "other"}]},
        "kimi": {"findings": [], "error": "x"},
    }
    _check("agree: 'other' never agrees", agree(v2)["top"] is None, res)

    # harness
    h = Harness.create(
        tmp / "H0", system_prompt="BASE PROMPT", name="H0", start_harness={}
    )
    _check("H0 renders byte-identical", h.render() == "BASE PROMPT", res)
    h1, diff = h.apply_edit(
        tmp / "H1", file="skills/x.md", new_content="Check your work.\n", name="H1"
    )
    _check(
        "edit: diff produced and sha changed",
        "+Check your work." in diff and h1.sha != h.sha,
        res,
    )
    _check(
        "unit test: discriminates",
        run_unit_test(h1, {"must_contain": ["Check your work"]})["passed"]
        and not run_unit_test(h, {"must_contain": ["Check your work"]})["passed"],
        res,
    )
    try:
        h.apply_edit(tmp / "H2", file="../evil.py", new_content="x", name="H2")
        _check("edit: path escape rejected", False, res)
    except EditRejected:
        _check("edit: path escape rejected", True, res)
    try:
        h.apply_edit(tmp / "H3", file="tools/run.py", new_content="x", name="H3")
        _check("edit: code file rejected (smoke scope)", False, res)
    except EditRejected:
        _check("edit: code file rejected (smoke scope)", True, res)
    # fixer: a must_not_contain term (absence assertion) is not scanned as a leak
    import json as _json

    from pdrl_loop.fixer import propose as _propose
    from pdrl_loop.llm import LLMResult as _R

    class _FakeLLM:
        def call(self, role, model, prompt, **kw):
            return _R(
                text=_json.dumps(
                    {
                        "file": "system_prompt.md",
                        "new_content": "BASE PROMPT\nSimulate before finishing.\n",
                        "rationale": "r",
                        "unit_test": {
                            "file": "system_prompt.md",
                            "must_contain": ["Simulate before finishing"],
                            "must_not_contain": ["Prob001_zero"],
                        },
                    }
                ),
                model=model,
                route="direct",
                effort="high",
                cost_usd=0.0,
            )

    fx = _propose(_FakeLLM(), h, None, t, tmp / "fixer_mnc", attempts=1)
    _check(
        "fixer: must_not_contain term is not a leak",
        fx.get("candidate") is not None,
        res,
    )
    _check(
        "parse_json_obj fenced",
        parse_json_obj('x ```json\n{"a": 1}\n``` y') == {"a": 1},
        res,
    )


def main() -> int:
    res = []
    tmp = Path(tempfile.mkdtemp(prefix="pdrl-selftest-"))
    core_tests(res, tmp)
    from pdrl_loop.tests.selftest_v2 import run_v2

    run_v2(res, tmp)
    from pdrl_loop.tests.selftest_v3 import run_v3

    run_v3(res, tmp)

    bad = [n for n, ok in res if not ok]
    for n, ok in res:
        print(f"{'PASS' if ok else 'FAIL'}  {n}")
    print(f"{len(res) - len(bad)}/{len(res)} passed")
    return 1 if bad else 0
