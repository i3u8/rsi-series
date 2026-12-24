"""$0 offline checks for the AnalogCoder paper run (2026-11-10): the followed-change measure
(behaviour.py, the fixer's expected_behaviour spec, followed_change per run, the A/B and
results blocks), the fixer note after an ignored candidate, split mode prior (stratified by the
agent's prior H0 pass rate, protected = always-pass search + val tasks), the two paper configs
(floors, identical protocol, the pre-registration hash) and their dry run. No dataset, no
model, no network."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path

import pytest

from pdrl_loop import behaviour, cli, plan
from pdrl_loop.fixer import FAKE_BEHAVIOUR, make_fake_fixer, propose
from pdrl_loop.harness import Harness
from pdrl_loop.leak import LeakTerms
from pdrl_loop.llm import FakeLLM
from pdrl_loop.loop import Halt, Loop, prior_split
from pdrl_loop.results import followed_md
from pdrl_loop.stats import criteria
from pdrl_loop.tests.selftest_v2 import _cfg, _StubDS
from pdrl_loop.util import read_jsonl

REPO = Path(__file__).resolve().parents[1]
CONFIGS = Path(cli.__file__).with_name("configs")
PREREG = REPO / "prereg/analogcoder_2026-11-10.md"


def _line(tool: str | None = None, inp: dict | None = None, text: str | None = None):
    content = []
    if text is not None:
        content.append({"type": "text", "text": text})
    if tool is not None:
        content.append(
            {"type": "tool_use", "id": "x", "name": tool, "input": inp or {}}
        )
    return json.dumps({"type": "assistant", "message": {"content": content}})


def _result(text: str) -> str:
    return json.dumps(
        {
            "type": "user",
            "message": {
                "content": [
                    {"type": "tool_result", "tool_use_id": "x", "content": text}
                ]
            },
        }
    )


# ---- spec shape ------------------------------------------------------------------------------
def test_validate_spec_normalizes_a_good_spec():
    s = behaviour.validate_spec(
        {
            "summary": " runs a DC sweep ",
            "all_of": [{"input": r"\.dc\s", "tool": "bash"}],
            "any_of": [{"text": "sweep"}],
        }
    )
    assert s == {
        "summary": "runs a DC sweep",
        "all_of": [{"input": r"\.dc\s", "tool": "bash"}],
        "any_of": [{"text": "sweep"}],
    }


@pytest.mark.parametrize(
    "spec, why",
    [
        ("runs a sweep", "JSON object"),
        ({"summary": "x"}, "at least one pattern"),
        ({"summary": "", "all_of": [{"text": "sweep"}]}, "summary"),
        ({"summary": "s", "all_of": [{"text": "("}]}, "does not compile"),
        ({"summary": "s", "all_of": [{"text": ".*"}]}, "too broad"),
        ({"summary": "s", "all_of": [{"input": "command"}]}, "too broad"),
        ({"summary": "s", "all_of": [{"tool": ".*"}]}, "too broad"),
        ({"summary": "s", "all_of": [{"text": "a", "tool": "b"}]}, "keys must be"),
        ({"summary": "s", "all_of": [{}]}, "non-empty object"),
        ({"summary": "s", "all_of": {"text": "a"}}, "must be a list"),
        ({"summary": "s", "grader": [], "all_of": [{"text": "a"}]}, "unknown key"),
        ({"summary": "s", "any_of": [{"text": f"w{i}"} for i in range(7)]}, "> 6"),
        ({"summary": "s", "all_of": [{"text": "a" * 201}]}, "longer than"),
        ({"summary": "s", "all_of": [{"input": r"(\w+\s?)+$"}]}, "nested quantifier"),
    ],
)
def test_validate_spec_rejects_bad_shapes(spec, why):
    with pytest.raises(behaviour.SpecError, match=why):
        behaviour.validate_spec(spec)


# ---- matching --------------------------------------------------------------------------------
def test_match_needs_tool_and_input_in_the_same_call_and_skips_tool_output():
    spec = behaviour.validate_spec(
        {"summary": "dc sweep", "all_of": [{"tool": "^bash$", "input": r"\.dc\s"}]}
    )
    split = [
        _line("Bash", {"command": "ls"}),
        _line("Write", {"content": ".dc V1 0 1 0.1"}),
        _result(".dc V1 0 1 0.1 printed by a tool"),  # output is never matched
    ]
    assert not behaviour.match(spec, behaviour.actions_from_lines(split))["followed"]
    same = [_line("Bash", {"command": "ngspice -b tb.cir # .dc V1 0 1 0.1"})]
    assert behaviour.match(spec, behaviour.actions_from_lines(same))["followed"]


def test_match_all_of_and_any_of_and_text():
    spec = behaviour.validate_spec(
        {
            "summary": "writes and runs a testbench",
            "all_of": [{"tool": "write", "input": "testbench"}],
            "any_of": [{"input": "ngspice"}, {"text": "sweep done"}],
        }
    )
    only_write = [_line("Write", {"file_path": "testbench.cir"})]
    assert not behaviour.match(spec, behaviour.actions_from_lines(only_write))[
        "followed"
    ]
    both = only_write + [_line(text="Sweep done, results look sane")]
    assert behaviour.match(spec, behaviour.actions_from_lines(both))["followed"]


def test_followed_reads_the_raw_transcript_else_the_session(tmp_path):
    raw = tmp_path / "raw.jsonl"
    raw.write_text(_line("Bash", {"command": "python check.py"}) + "\n")
    specs = [FAKE_BEHAVIOUR]
    assert behaviour.followed({"transcript_raw": str(raw)}, specs)["value"] is True
    sess = tmp_path / "s.jsonl"
    sess.write_text(_line("Bash", {"command": "cat x"}) + "\n")
    assert (
        behaviour.followed({"transcript_session": [str(sess)]}, specs)["value"] is False
    )
    assert behaviour.followed({}, specs) == {"value": None, "reason": "no transcript"}
    assert behaviour.followed({"transcript_raw": str(raw)}, [])["value"] is None


def test_summarize_and_ignored_note():
    b = [{"followed_change": v} for v in (True, False, False, None)] + [
        {"followed_change": True, "infra_error": True}
    ]
    fc = behaviour.summarize(b, [], FAKE_BEHAVIOUR, {"applies": False})
    assert (fc["n_scored_b"], fc["n_matched"], fc["n_followed"]) == (4, 3, 1)
    assert fc["rate"] == pytest.approx(0.3333) and fc["in_context_rate"] is None
    assert fc["in_context_basis"] == "not audited"
    rend = behaviour.summarize(b, [], FAKE_BEHAVIOUR, {"applies": False}, rendered=True)
    assert rend["in_context_rate"] == 1.0 and rend["in_context_basis"].startswith(
        "rendered"
    )
    note = behaviour.ignored_note(fc, {"applies": False})
    assert note.startswith(
        "previous change was in context but not acted on in 2/3 runs"
    )
    assert "required step" in note
    # in context per the audit, followed in >= half: no note; never in context: no note
    ok = {**fc, "rate": 0.5}
    assert behaviour.ignored_note(ok, {"applies": True, "in_context": True}) is None
    assert behaviour.ignored_note(fc, {"applies": True, "in_context": False}) is None
    assert behaviour.ignored_note({**fc, "rate": None, "n_matched": 0}, {}) is None


# ---- fixer -----------------------------------------------------------------------------------
class _Replies:
    def __init__(self, replies):
        self.replies, self.prompts = list(replies), []

    def __call__(self, role, prompt):
        self.prompts.append(prompt)
        return self.replies.pop(0)


def _h0(tmp_path) -> Harness:
    return Harness.create(
        tmp_path / "H0", system_prompt="base prompt", name="H0", start_harness={}
    )


def _reply(**extra):
    return json.dumps(
        {
            "file": "system_prompt.md",
            "new_content": "base prompt\nRun a DC sweep of the load before you finish.\n",
            "rationale": "r",
            "unit_test": {"file": "RENDERED", "must_contain": ["DC sweep"]},
            **extra,
        }
    )


def test_fixer_requires_a_valid_spec_and_leak_checks_it(tmp_path):
    from pdrl_loop.cost import CostGuard

    terms = LeakTerms()
    terms.ids.add("p12")
    spec_leak = {"summary": "fixes p12", "all_of": [{"input": r"\.dc\s"}]}
    spec_ok = {"summary": "runs a DC sweep", "all_of": [{"input": r"\.dc\s"}]}
    rep = _Replies(
        [
            _reply(),  # no spec: rejected (required)
            _reply(expected_behaviour=spec_leak),  # names a task id: leak
            _reply(expected_behaviour=spec_ok),
        ]
    )
    llm = FakeLLM(CostGuard(0.0, tmp_path / "l.jsonl", fake=True), rep)
    res = propose(
        llm,
        _h0(tmp_path),
        {"category": "c", "summary": "s"},
        terms,
        tmp_path / "out",
        attempts=3,
        require_behaviour=True,
        note="previous change was in context but not acted on in 4/5 runs; x",
    )
    at = res["attempts"]
    assert "expected_behaviour is required" in at[0]["rejected"]
    assert at[1]["rejected"] == "leak" and at[1]["leak"]["hits"][0]["term"] == "p12"
    assert res["expected_behaviour"] == behaviour.validate_spec(spec_ok)
    assert res["fixer_note"].startswith("previous change")
    # the note and the spec instructions reach EVERY attempt's prompt, never grader output
    assert all("NOTE FROM THE PREVIOUS ROUND'S A/B" in p for p in rep.prompts)
    assert all('"expected_behaviour"' in p for p in rep.prompts)


def test_spec_leak_checks_what_a_regex_matches():
    terms = LeakTerms()
    terms.ids |= {"p12", "p1"}
    terms.modules.add("Opamp")
    terms.specs.add("required_gain")
    clean = {"clean": True, "hits": [], "n_hits": 0}

    def hits(rx):
        spec = behaviour.validate_spec({"summary": "s", "all_of": [{"input": rx}]})
        return [h["term"] for h in behaviour.spec_leak(clean, spec, terms)["hits"]]

    assert hits("p(?:12)") == ["p12"]  # names the task without spelling it
    assert sorted(hits(r"p\d+")) == ["p1", "p12"]
    assert hits("op[a]mp") == ["Opamp"] and hits("required_ga.n") == ["required_gain"]
    assert (
        hits(r"\.dc\s") == [] and hits("amp") == []
    )  # a substring of a module is fine
    assert behaviour.spec_leak(clean, None, terms) is clean


def test_fixer_spec_optional_unless_required(tmp_path):
    from pdrl_loop.cost import CostGuard

    llm = FakeLLM(CostGuard(0.0, tmp_path / "l.jsonl", fake=True), _Replies([_reply()]))
    res = propose(llm, _h0(tmp_path), None, LeakTerms(), tmp_path / "o", attempts=1)
    assert res["candidate"] and res["expected_behaviour"] is None
    # the fake fixer always carries one (both harness shapes)
    assert json.loads(make_fake_fixer(None)("fixer", "p"))["expected_behaviour"]


# ---- split mode prior ------------------------------------------------------------------------
CLAUDE_PRIOR = {
    "p1": {"n": 3, "passes": 3}, "p3": {"n": 1, "passes": 1}, "p4": {"n": 1, "passes": 1},
    "p5": {"n": 3, "passes": 3}, "p7": {"n": 3, "passes": 3}, "p8": {"n": 3, "passes": 0},
    "p9": {"n": 3, "passes": 1}, "p10": {"n": 3, "passes": 3}, "p11": {"n": 1, "passes": 1},
    "p12": {"n": 3, "passes": 0}, "p14": {"n": 3, "passes": 3}, "p15": {"n": 3, "passes": 3},
    "p16": {"n": 1, "passes": 1}, "p21": {"n": 1, "passes": 1}, "p22": {"n": 3, "passes": 2},
}  # fmt: skip
POOL = [f"p{i}" for i in list(range(1, 18)) + [21, 22]]


def test_prior_split_sizes_protected_and_determinism():
    sp = prior_split(POOL, 4, 5, 10, 20261110, CLAUDE_PRIOR)
    assert [len(sp[k]) for k in ("search", "val", "test")] == [4, 5, 10]
    assert not set(sp["test"]) & set(sp["search"] + sp["val"]) and not sp["unused"]
    assert sp == prior_split(list(reversed(POOL)), 4, 5, 10, 20261110, CLAUDE_PRIOR)
    # protected: exactly the search + val tasks with prior pass rate 1 (unknown never)
    want = [
        t
        for t in sp["search"] + sp["val"]
        if t in CLAUDE_PRIOR and CLAUDE_PRIOR[t]["passes"] == CLAUDE_PRIOR[t]["n"]
    ]
    assert sp["protected"] == want and "p2" not in sp["protected"]
    assert sp["prior"]["p2"] == {
        "n": 0, "passes": 0, "pass_rate": None, "stratum": "unknown"
    }  # fmt: skip


def test_prior_split_deals_headroom_tasks_to_every_split():
    """The strata are laid out from the lowest prior pass rate up, so the few tasks with a
    prior failure reach search, val AND test (a name-ordered layout left search without one:
    the jury then has nothing to explain)."""
    for seed in range(20):
        sp = prior_split(POOL, 4, 5, 10, seed, CLAUDE_PRIOR)
        for k in ("search", "val", "test"):
            assert any(
                t in CLAUDE_PRIOR and CLAUDE_PRIOR[t]["passes"] < CLAUDE_PRIOR[t]["n"]
                for t in sp[k]
            ), (seed, k, sp[k])


def test_prior_split_never_shrinks():
    with pytest.raises(Halt, match="never shrinks") as ei:
        prior_split(POOL[:18], 4, 5, 10, 1, CLAUDE_PRIOR)
    assert ei.value.error_class == "SplitTooSmall"


def test_criteria_prior_mode_is_its_own_rule():
    c = criteria(0.05, 2000, 1, 0.2, 0.9, protected_mode="prior")
    assert c["protected_mode"] == "prior" and "prior H0 record" in c["protected_rule"]
    assert "protected_lcb" not in c


# ---- the loop end to end ($0) ----------------------------------------------------------------
PRIOR = {
    "t1": {"n": 2, "passes": 2}, "t2": {"n": 2, "passes": 0}, "t3": {"n": 2, "passes": 1},
    "t4": {"n": 1, "passes": 0}, "t5": {"n": 2, "passes": 2}, "t6": {"n": 2, "passes": 2},
    "t7": {"n": 2, "passes": 2},
}  # fmt: skip
FAILS = {"t2", "t3", "t4"}


class _BehaviourDS(_StubDS):
    """Stub dataset: the headroom tasks fail in every arm (so every candidate is rejected),
    and a candidate (arm B) run shows the fake fixer's behaviour (a python self-check) only
    in rep 0 of k_ab 3: in context (text harness) but acted on in 1 of 3 runs."""

    def __init__(self):
        super().__init__(fail_tasks=FAILS)

    def runner(self, *, fake, out, guard, cfg):
        inner = super().runner(fake=fake, out=out, guard=guard, cfg=cfg)

        class R:
            def run(self, ref, harness, *, stage, arm, rep):
                from pdrl_loop.adapters import save_transcripts

                rec = inner.run(ref, harness, stage=stage, arm=arm, rep=rep)
                acted = arm == "B" and rep == 0
                lines = [
                    _line(
                        "Bash", {"command": "python self_check.py" if acted else "ls"}
                    ),
                    json.dumps({"type": "result", "result": "done"}),
                ]
                return save_transcripts(out, rec, lines)

        return R()


def _paper_loop(tmp_path, monkeypatch, note=True):
    prompts = []
    real = make_fake_fixer

    def spy(example):
        f = real(example)

        def reply(role, prompt):
            prompts.append(prompt)
            return f(role, prompt)

        return reply

    monkeypatch.setattr("pdrl_loop.loop.make_fake_fixer", spy)
    cfg = _cfg(
        tmp_path / "run",
        n_search=2,
        n_val=3,
        n_test=3,
        smoke_pool=False,
        search_from_h0_fails=False,
        split_mode="prior",
        protected_mode="prior",
        prior_h0={"by_task": PRIOR, "model": "m", "identity": {"agent": "bare"}},
        k_search=1,
        k_ab=3,
        k_final=1,
        rounds=2,
        max_candidates=1,
        tolerance=0.2,
        require_behaviour_spec=True,
        fixer_ignored_note=note,
        fixer_attempts=2,
        est_llm_usd=0.0,
    )
    lp = Loop(_BehaviourDS(), cfg)
    return lp, lp.run(), prompts


def test_without_the_note_flag_an_ignored_class_is_not_retried(tmp_path, monkeypatch):
    lp, res, prompts = _paper_loop(tmp_path, monkeypatch, note=False)
    out = tmp_path / "run"
    ab = json.loads((out / "ab_report.json").read_text())
    assert ab["fixer_note_next_round"]  # recorded, but not armed
    assert "fixer_note" not in lp.state and not (out / "rounds/r2c1_fix.json").exists()
    assert not [p for p in prompts if "NOTE FROM" in p]


def test_loop_records_followed_change_and_notes_the_next_fixer(tmp_path, monkeypatch):
    lp, res, prompts = _paper_loop(tmp_path, monkeypatch)
    out = tmp_path / "run"
    sp = json.loads((out / "split.json").read_text())
    assert (
        sp["split_mode"] == "prior" and sp["prior"]["t2"]["stratum"] == "pass_rate 0.00"
    )
    for k in ("search", "val", "test"):  # one headroom task in each split
        assert len(FAILS & set(sp["split"][k])) == 1, (k, sp["split"])
    runs = read_jsonl(out / "runs.jsonl")
    by = {}
    for r in runs:
        by.setdefault((r["stage"].split("_")[0], r["arm"]), []).append(
            r["followed_change"]
        )
    # null for H0, the A/B control arm and the final (H-PD = H0); bool for every B run
    assert set(by[("h0", "H0")]) == {None} and set(by[("dispose", "A")]) == {None}
    assert set(by[("final", "current")]) == {None}
    assert set(by[("dispose", "B")]) == {True, False}
    ab = json.loads((out / "ab_report.json").read_text())
    fc = ab["followed_change"]
    n_b = 3 * len(ab["ab_tasks"])
    assert (fc["n_scored_b"], fc["n_followed"]) == (n_b, len(ab["ab_tasks"]))
    assert fc["rate"] == pytest.approx(1 / 3, abs=1e-3) and fc["control_rate"] == 0.0
    assert fc["in_context_rate"] == 1.0  # text harness: rendered into the prompt
    assert fc["spec"] == behaviour.validate_spec(FAKE_BEHAVIOUR)
    # protected = the always-pass search + val tasks, both arms run them beside val
    prot = [t for t in sp["split"]["search"] + sp["split"]["val"] if t not in FAILS]
    assert sp["split"]["protected"] == [t for t in prot if PRIOR.get(t, {}).get("n")]
    assert set(ab["ab_tasks"]) == set(sp["split"]["val"]) | set(
        sp["split"]["protected"]
    )
    assert ab["criteria"]["protected_mode"] == "prior"
    # rejected + in context + followed in 1/3 < 1/2: the round-2 fixer gets the note, and
    # the class it already tried on this incumbent is retried once for it
    assert ab["decision"]["accept"] is False
    assert ab["fixer_note_next_round"].startswith(
        f"previous change was in context but not acted on in {2 * n_b // 3}/{n_b} runs"
    )
    r2 = json.loads((out / "rounds" / "r2c1_fix.json").read_text())
    assert r2["fixer_note"] == ab["fixer_note_next_round"] and r2["candidate"]
    noted = [p for p in prompts if "NOTE FROM THE PREVIOUS ROUND'S A/B" in p]
    assert noted and all("t2" not in p.split("NOTE FROM")[1][:200] for p in noted)
    assert not [p for p in prompts[:2] if "NOTE FROM" in p]  # round 1: no note
    # round 2 ignored its candidate too: a fresh, unused note from that A/B
    assert lp.state["fixer_note"]["from_ab"] == "dispose_r2c1"
    # results.json / results.md carry the measure per A/B
    rj = json.loads((out / "results.json").read_text())
    fr = rj["results"]["followed_change"]
    assert [x["ab_stage"] for x in fr["ab"]] == ["dispose", "dispose_r2c1"]
    assert fr["ab"][0]["rate"] == pytest.approx(1 / 3, abs=1e-3)
    md = (out / "results.md").read_text()
    assert "Followed change (secondary)" in md and "control 0.00" in md


def test_final_hpd_specs_are_the_accepted_changes(tmp_path):
    lp = Loop(_StubDS(), _cfg(tmp_path / "r"))
    lp.state.update(H0=str(_h0(tmp_path).root))
    cand = Harness.create(
        tmp_path / "H1", system_prompt="other", name="H1", start_harness={}
    )
    spec = behaviour.validate_spec(FAKE_BEHAVIOUR)
    lp.state["behaviour_specs"] = {cand.sha: spec}
    lp.state["accepted_changes"] = [{"sha": cand.sha}]
    assert lp._behaviour_specs_for("final", "current", cand) == [spec]
    assert lp._behaviour_specs_for("final", "H0", lp.h("H0")) is None
    assert lp._behaviour_specs_for("final", "current", lp.h("H0")) is None
    assert lp._behaviour_specs_for("dispose_r2c1", "B", cand) == [spec]
    assert lp._behaviour_specs_for("dispose_r2c1", "A", cand) is None
    assert lp._behaviour_specs_for("search_r2", "inc", cand) is None


def test_audited_follow_rate_counts_only_in_context_runs():
    """Aida+: a B run that never had the change in context can only score false; the rate
    and the note's N/M count the in-context runs (the all-scored rate is kept beside)."""
    b = [
        {"run_id": "r1", "followed_change": True},
        {"run_id": "r2", "followed_change": False},
        {"run_id": "r3", "followed_change": False},
        {"run_id": "r4", "followed_change": False},
    ]
    ctx = {
        "applies": True,
        "in_context": True,
        "n_scored": 4,
        "n_in_context": 2,
        "runs": [
            {"run_id": r, "in_context": r in ("r1", "r2")}
            for r in "r1 r2 r3 r4".split()
        ],
    }
    fc = behaviour.summarize(b, [], FAKE_BEHAVIOUR, ctx)
    assert (fc["n_matched"], fc["n_followed"], fc["rate"]) == (2, 1, 0.5)
    assert fc["rate_all_scored"] == 0.25 and fc["in_context_rate"] == 0.5
    assert (
        behaviour.ignored_note(fc, ctx) is None
    )  # 1 of 2 in-context runs acted: not < 1/2


def test_ignored_class_is_retried_first_then_never_again(tmp_path):
    lp = Loop(_StubDS(), _cfg(tmp_path / "r"))
    h = _h0(tmp_path)
    lp.state.update(H0=str(h.root), incumbent=str(h.root))
    lp.state["tried"] = [{"category": "A", "incumbent_sha": h.sha}]
    found = [{"category": "B"}, {"category": "A"}]
    assert lp._untried(found, set())["category"] == "B"  # no note: A was tried here
    lp.state["fixer_note"] = {"note": "n", "round": 1, "category": "A", "used_by": None}
    assert lp._untried(found, set())["category"] == "A"  # the note's class goes first
    lp.state["fixer_note"]["used_by"] = "r2c1"
    assert lp._untried(found, set())["category"] == "B"  # one retry only


def test_resumed_fixer_call_gets_its_note_again(tmp_path, monkeypatch):
    """The note is marked used before the fixer call; a halt inside that call and a resume
    repeat the same call (same tag), which must still carry the note."""
    seen = []

    def fake_propose(*_a, note=None, **_k):
        seen.append(note)
        return {"candidate": None, "attempts": []}

    monkeypatch.setattr("pdrl_loop.loop.propose", fake_propose)
    lp = Loop(_StubDS(), _cfg(tmp_path / "r"))
    h = _h0(tmp_path)
    lp.state.update(H0=str(h.root), incumbent=str(h.root))
    lp.state["fixer_note"] = {"note": "n", "round": 1, "category": "A", "used_by": None}
    lp._fix({"category": "A"}, "H2", "r2c1")
    lp._fix({"category": "A"}, "H2", "r2c1")  # the resumed repeat
    lp._fix({"category": "A"}, "H3", "r3c1")  # a later call: used up
    assert seen == ["n", "n", None]


def test_followed_md_lines():
    assert followed_md(None) == [] and followed_md({"ab": [], "final_hpd": {}}) == []
    lines = followed_md(
        {
            "ab": [
                {
                    "ab_stage": "dispose", "candidate": "H1", "behaviour": "dc sweep",
                    "n_followed": 1, "n_matched": 4, "rate": 0.25,
                    "in_context_rate": 1.0, "control_rate": 0.0, "accept": False,
                    "fixer_note_next_round": "previous change ...",
                }
            ],
            "final_hpd": {"n_followed": 3, "n_matched": 6, "rate": 0.5},
        }
    )  # fmt: skip
    assert (
        "followed 1/4 (0.25); in context 1.00; control 0.00; not accepted" in lines[2]
    )
    assert lines[-1] == "- final H-PD: followed 3/6 (0.50)"


# ---- configs, pre-registration, dry run -------------------------------------------------------
def _load(name):
    return json.loads((CONFIGS / f"{name}.json").read_text())


def test_paper_config_pins_the_protocol_and_the_prereg():
    # The registered protocol is shared with the plugin-agent arm's config (kept in the
    # monorepo); this repo carries the bare-Claude arm only.
    a = c = _load("paper_analogcoder_claude")
    # full benchmark: search = check = the agent's own headroom tasks, final = all 19
    assert c["sizes"] == "4/4/19"
    assert a["expect_pool"] == POOL and a["n_protected"] == 3
    assert a["rounds"] == 2 and a["max_candidates"] == 1
    assert (a["k_ab"], a["k_final"], a["split_mode"], a["protected_mode"]) == (
        5, 5, "full_benchmark", "full_benchmark",
    )  # fmt: skip
    assert "Split mode: full_benchmark (in-sample)" in PREREG.read_text()
    assert "no fix can be accepted" not in PREREG.read_text().lower()
    assert a["require_behaviour_spec"] is True
    assert (c["agent"], c["model"], c["effort"]) == ("bare", "claude-opus-5-5", "high")
    sha = hashlib.sha256(PREREG.read_bytes()).hexdigest()
    assert c["prereg_sha256"] == sha
    assert (REPO / c["prereg_path"]) == PREREG
    pc = c["prior_h0"]["ext:analogcoder"]
    assert pc["only_runs"] == ["analogcoder-6-4121224"] and len(pc["by_task"]) == 15


def _main(argv, capsys):
    rc = cli.main(argv)
    return rc, capsys.readouterr()


def _oracle(tmp_path) -> Path:
    att = [{"task_ref": t, "passed": True} for t in POOL] + [
        {"task_ref": t, "passed": False} for t in ("p18", "p19", "p20")
    ]
    p = tmp_path / "oracle.json"
    p.write_text(json.dumps({"default_exclude": ["p23", "p24"], "attempts": att}))
    return p


@pytest.mark.parametrize(
    "config, cap, model",
    [("paper_analogcoder_claude", 120, "claude-opus-5-5")],
)  # fmt: skip
def test_paper_dry_run_prints_splits_rates_power_and_caps(
    tmp_path, monkeypatch, capsys, config, cap, model
):
    def no_dataset(*_a, **_k):
        raise FileNotFoundError("no grader venv here")

    monkeypatch.setattr("pdrl_loop.adapters.make_dataset", no_dataset)
    argv = ["run", "--adapter", "ext:analogcoder", "--config", config, "--cap-usd",
            str(cap), "--dry-run", "--oracle-run", str(_oracle(tmp_path)),
            "--runs-root", str(tmp_path / "store"), "--repo", str(REPO)]  # fmt: skip
    rc, io = _main(argv, capsys)
    assert rc == 0, io.err
    o = io.out
    assert f"model={model}" in o and "split_mode=full_benchmark" in o
    assert "test (19): " in o and "FULL BENCHMARK, in-sample" in o
    assert "registered sizes match: True" in o and "registered pool matches: True" in o
    assert "p12 0/" in o  # prior pass rates shown per task
    assert "a real fix CAN be accepted" in o and "CANNOT" not in o
    assert "three fixed in k_ab-1 of k_ab runs" in o and ": accepted" in o
    assert "'k_ab': 5, 'k_final': 5" in o and "rounds=2:" in o and "rounds=3:" not in o
    assert "final 190 = " in o  # 2 arms x 19 tasks x k_final 5
    assert f"cap ${cap:.2f}" in o and "(document verified: True)" in o
    # the caps fit both rounds even at the high per-run estimate
    assert "fits low/high: True/True" in o.split("rounds=1: ")[1].splitlines()[0]
    assert "fits low/high: True/True" in o.split("rounds=2: ")[1].splitlines()[0]


# The most expensive PASSING runs on record (~/pdrl-runs runs.jsonl, read 2026-11-10; the
# prereg section 10 derivation). Aida+: analogcoder-10-4a1af41 h0 p15 (the smoke runs
# analogcoder-8/-9 had no passes). Claude: analogcoder-6-4121224 final p22, then $0.378.
MAX_PASS_USD = {
    "paper_analogcoder_aidaplus": 0.649128,
    "paper_analogcoder_claude": 0.674573,
}
SECOND_PASS_USD_CLAUDE = 0.378016


def test_final_ceiling_covers_the_most_expensive_passing_run():
    # the registered rule: 1.25 x the max passing cost, rounded up to the cent; effective
    # final ceiling = min(run ceiling, final_reserve_run_usd) (loop._final_run_ceiling).
    # Claude: the rule ($0.85) does not fit the $120 limit (registered limitation, prereg
    # section 11): the ceiling sits above every pass but the single $0.675 outlier
    c = _load("paper_analogcoder_claude")
    fc = min(c["final_reserve_run_usd"], c["run_ceiling_usd"])
    assert SECOND_PASS_USD_CLAUDE < fc < MAX_PASS_USD["paper_analogcoder_claude"]
    text = PREREG.read_text()
    assert "$0.82" in text and "$0.42" in text and "1 of its 179 passes" in text
    assert "Aida+ ceiling ($0.82) is above every prior Aida+ run" in text


def test_floors_are_enforced_for_the_paper_configs(capsys):
    for flag, val in (("--k-final", "2"), ("--k-ab", "4"), ("--sizes", "4/5/9")):
        rc, io = _main(
            ["run", "--adapter", "ext:analogcoder", "--config",
             "paper_analogcoder_claude", "--cap-usd", "60", "--dry-run", flag, val],
            capsys,
        )  # fmt: skip
        assert rc == 2 and "full-run floors" in io.err, (flag, io.err)


def test_prior_h0_identity_and_prereg_hash_are_checked(tmp_path, capsys):
    with pytest.raises(ValueError, match="identity"):
        cli.load_prior_h0(
            _load("paper_analogcoder_claude")["prior_h0"]["ext:analogcoder"],
            agent="AidaPlus",
            model="prod",
        )
    with pytest.raises(ValueError, match="model"):
        cli.load_prior_h0(
            _load("paper_analogcoder_claude")["prior_h0"]["ext:analogcoder"],
            agent="bare",
            model="claude-opus-4-1",
        )
    with pytest.raises(ValueError, match="needs --prior-h0"):
        cli.load_prior_h0(None, agent="bare", model="m")
    for bad in (
        {"t": {"n": None, "passes": 0}},
        {"t": [2, 1]},
        {"t": {"n": 1, "passes": 2}},
    ):
        with pytest.raises(ValueError, match="by_task"):
            cli.load_prior_h0({"by_task": bad}, agent="bare", model="m")
    rc, io = _main(
        ["run", "--adapter", "ext:analogcoder", "--config", "paper_analogcoder_claude",
         "--cap-usd", "60", "--dry-run", "--prereg-sha256", "0" * 64],
        capsys,
    )  # fmt: skip
    assert rc == 2 and "the protocol changed after registration" in io.err


def test_prereg_check_gates_the_launch(tmp_path, capsys):
    for name in ("paper_analogcoder_claude",):
        rc, io = _main(["prereg-check", "--config", name, "--repo", str(REPO)], capsys)
        assert rc == 0 and json.loads(io.out)["verified"] is True
    bad = {**_load("paper_analogcoder_claude"), "prereg_sha256": "0" * 64}
    p = tmp_path / "bad.json"
    p.write_text(json.dumps(bad))
    rc, io = _main(["prereg-check", "--config", str(p), "--repo", str(REPO)], capsys)
    assert rc == 3 and "changed after registration" in io.out
    # the document absent (e.g. a tree without it): refused at launch, not passed as null
    rc, io = _main(
        ["prereg-check", "--config", str(p), "--repo", str(tmp_path)], capsys
    )
    assert rc == 3 and "not found" in io.out
    rc, io = _main(["prereg-check", "--config", "full_analogcoder"], capsys)
    assert rc == 0  # a config that pins none
    sh = (REPO / "fleet/launch_run.sh").read_text()
    assert "prereg-check --config" in sh and "exit 3" in sh


def test_acceptance_power_needs_three_moved_val_tasks():
    cfg = {"k_ab": 5, "alpha": 0.05, "n_boot": 2000, "seed": 20261110, "tolerance": 0.2}
    prior = {f"v{i}": {"n": 2, "passes": 2} for i in range(5)}
    one = {**prior, "v0": {"n": 2, "passes": 0}}
    assert plan.acceptance_power(cfg, sorted(one), one)["can_accept"] is False
    three = {**one, "v1": {"n": 2, "passes": 0}, "v2": {"n": 2, "passes": 1}}
    pw = plan.acceptance_power(cfg, sorted(three), three)
    assert pw["can_accept"] is True and pw["val_headroom_tasks"] == ["v0", "v1", "v2"]


