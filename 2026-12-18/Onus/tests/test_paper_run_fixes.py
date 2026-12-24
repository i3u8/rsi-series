"""$0 tests for the infra fixes found in the first paper run (2026-11-11).

1. analogcoder-13-6d1a2e8: a kimi-k3 judge call settled above its reservation ($0.228561 >
   $0.217782: 36,172 input tokens for a ~98k-character prompt, 8,003 output tokens for a cap of
   8,000). The overspend stop then refused the round-1 fixer, the fix stage was marked done with
   no candidate ("fixer produced none") and round 1 was lost.
   - the worst case of one call is now a bound (UTF-8 bytes + template overhead, cap + slack);
   - a fixer refused by the cost guard halts the run (the fix stage is not done) and a resume
     runs it again;
   - a run written before that (fix done, every attempt guard-refused, nothing run after it)
     gets its fix and dispose stages reopened on resume.
"""

from __future__ import annotations

import json

from test_full_run import FULL, _two_classes
from test_smoke_v2_fixes import _PaidStub

from pdrl_loop.cost import (
    OUTPUT_SLACK_TOKENS,
    OverspendStop,
    est_tokens,
    load_prices,
    worst_case_usd,
)
from pdrl_loop.fixer import make_fake_fixer
from pdrl_loop.jury import fake_judge_reply
from pdrl_loop.llm import FakeLLM
from pdrl_loop.loop import Loop
from pdrl_loop.tests.selftest_v2 import _cfg
from pdrl_loop.tracking import Tracker


# ---- 1. the worst case of one call is a bound ------------------------------------------------
def test_worst_case_bounds_the_kimi_call_that_overspent():
    prices = load_prices()
    prompt = "x" * 97_734  # the size the old 3-chars-per-token estimate implied
    worst = worst_case_usd("kimi-k3", prompt, 8000, prices)
    assert worst >= 0.228561  # what the call actually settled at
    assert est_tokens(prompt) >= 36_172  # what kimi-k3 counted


def test_prompt_bound_counts_bytes_not_characters():
    assert est_tokens("µ" * 1000) >= 2000  # 2 UTF-8 bytes each
    assert OUTPUT_SLACK_TOKENS >= 3  # kimi billed 3 tokens past its cap


# ---- 2. a guard-refused fixer halts; a resume runs it again ----------------------------------
class _RefuseFixer(FakeLLM):
    """FakeLLM whose fixer call is refused by the cost guard (as an overspend stop does: the
    guard raises before any model call)."""

    def call(self, role, model, prompt, **kw):
        if role == "fixer":
            raise OverspendStop(
                f"{role}:{model}: refused, an earlier call settled above its reservation"
            )
        return super().call(role, model, prompt, **kw)


def _responder(llm_calls):
    fixer = make_fake_fixer(None)

    def responder(role, prompt):
        llm_calls.append(role)
        return (
            fixer(role, prompt) if role == "fixer" else fake_judge_reply(role, prompt)
        )

    return responder


def _loop(out, calls, llm_cls, llm_calls):
    tr = Tracker(out, "stub-1-abcdef0", echo_markers=False)
    lp = Loop(
        _PaidStub(calls),
        _cfg(out, cap_usd=5.0, **{**FULL, "rounds": 1, "max_candidates": 1}),
        tracker=tr,
    )
    lp.llm = llm_cls(lp.guard, _responder(llm_calls), tracker=tr)
    return lp


def test_guard_refused_fixer_halts_and_resume_runs_it(tmp_path):
    out, calls, llm_calls = tmp_path / "run", [], []
    res = _loop(out, calls, _RefuseFixer, llm_calls).run()
    assert res["status"] == "halted" and "refused by the cost guard" in res["halted"]
    st = json.loads((out / "state.json").read_text())
    assert "jury" in st["done"] and "fix" not in st["done"]
    assert not [c for c in calls if c[0].startswith("dispose")]
    res = _loop(out, calls, FakeLLM, llm_calls).run()
    assert res["status"] == "complete", res["halted"]
    assert llm_calls.count("fixer") == 1  # the resumed fixer, made once
    assert llm_calls.count("judge-claude") == 1  # the jury is not repeated
    lp_state = json.loads((out / "state.json").read_text())
    assert lp_state.get("candidate")  # round 1 got its candidate and its A/B
    assert [c for c in calls if c[0].startswith("dispose")]
    assert len(calls) == len(set(calls))


# ---- 3. legacy run: fix marked done after a guard refusal -> reopened ------------------------
def test_legacy_guard_refused_fix_is_reopened_on_resume(tmp_path):
    out, calls, llm_calls = tmp_path / "run", [], []
    _loop(out, calls, _RefuseFixer, llm_calls).run()
    # rewrite the state as the old code left it: fix (and the empty round-1 A/B) done
    p = out / "state.json"
    st = json.loads(p.read_text())
    st["done"] += ["fix"]
    st["candidate"] = None
    st["r1c1_ab_done"] = True
    p.write_text(json.dumps(st))
    fix = json.loads((out / "fix.json").read_text())
    assert fix["attempts"] and fix["attempts"][0]["error"].startswith("OverspendStop")
    res = _loop(out, calls, FakeLLM, llm_calls).run()
    assert res["status"] == "complete", res["halted"]
    st = json.loads(p.read_text())
    assert st.get("fix_reopened") and st.get("candidate")
    assert llm_calls.count("fixer") == 1


def test_fix_is_not_reopened_when_runs_followed_it(tmp_path):
    """A fix that produced no candidate for a real reason, or after which runs were made, is
    never reopened."""
    out, calls, llm_calls = tmp_path / "run", [], []
    res = _loop(out, calls, FakeLLM, llm_calls).run()
    assert res["status"] == "complete"
    before = json.loads((out / "state.json").read_text())
    _loop(out, calls, FakeLLM, llm_calls)._reopen_guard_refused_fix()
    assert json.loads((out / "state.json").read_text()) == before


# ---- 4. the same for a round-2 candidate (old code: round 2 lost as "fixer produced none") ---
class _RefuseSecondFixer(FakeLLM):
    n_fixer = 0

    def call(self, role, model, prompt, **kw):
        if role == "fixer":
            type(self).n_fixer += 1
            if type(self).n_fixer >= 2:
                raise OverspendStop(f"{role}:{model}: refused (overspend stop)")
        return super().call(role, model, prompt, **kw)


def _loop2(out, calls, llm_cls, llm_calls):
    tr = Tracker(out, "stub-1-abcdef0", echo_markers=False)
    lp = Loop(
        _PaidStub(calls),
        _cfg(out, cap_usd=10.0, **{**FULL, "rounds": 2, "max_candidates": 1}),
        tracker=tr,
    )
    # two agreed classes: round 1 tries one, round 2 the other on the same incumbent
    reply = _two_classes([])

    def responder(role, prompt):
        llm_calls.append(role)
        return reply(role, prompt)

    lp.llm = llm_cls(lp.guard, responder, tracker=tr)
    return lp


def test_round2_guard_refused_fixer_halts_then_legacy_state_is_reopened(tmp_path):
    out, calls, llm_calls = tmp_path / "run", [], []
    _RefuseSecondFixer.n_fixer = 0
    res = _loop2(out, calls, _RefuseSecondFixer, llm_calls).run()
    assert res["status"] == "halted" and "refused by the cost guard" in res["halted"]
    p = out / "state.json"
    st = json.loads(p.read_text())
    r2 = st["rounds_log"][1]
    cr = r2["cands"][0]
    assert "candidate" not in cr and not cr["done"]  # new code: not marked done
    # rewrite as the old code left it: candidate None, done, round done, dispose done
    cr.update({"candidate": None, "done": True, "accept": False, "reason": "x"})
    r2["done"] = True
    st["done"] = st["done"] + ["dispose"]
    p.write_text(json.dumps(st))
    n_fix_before = llm_calls.count("fixer")
    res = _loop2(out, calls, FakeLLM, llm_calls).run()
    assert res["status"] == "complete", res["halted"]
    st = json.loads(p.read_text())
    assert st.get("fix_reopened_cands")
    assert st["rounds_log"][1]["cands"][0].get("candidate")
    assert llm_calls.count("fixer") == n_fix_before + 1
    assert len(calls) == len(set(calls))
