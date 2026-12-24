"""$0 offline checks of split mode full_benchmark (in-sample, full-benchmark scoring as in
MILO; user decision 2026-11-10) and of the PR #8127 review fixes: the launch gate's option
spellings, the spec regex guard and the match time limit, the fixer note's class, and the
power gate in prereg-check and at the split. No dataset, no model, no network."""

from __future__ import annotations

import hashlib
import json
import random
import subprocess
import time
from pathlib import Path

import pytest
from test_fleet_scripts import FLEET, _stubbed
from test_paper_analogcoder import CLAUDE_PRIOR, CONFIGS, POOL, REPO, _h0, _line, _main

from pdrl_loop import behaviour, cli, plan
from pdrl_loop.fixer import FAKE_BEHAVIOUR
from pdrl_loop.loop import (
    FULL_BENCHMARK_MARKER,
    Halt,
    Loop,
    check_floors,
    check_overlap,
    full_benchmark_allowed,
    full_benchmark_split,
)
from pdrl_loop.results import FULL_BENCHMARK_LABEL
from pdrl_loop.stats import criteria, decide
from pdrl_loop.tests.selftest_v2 import _cfg, _StubDS
from pdrl_loop.util import read_jsonl

PREREG_OK = {
    "path": "prereg.md",
    "sha256": "ab" * 32,
    "verified": None,
    "declares_full_benchmark": True,
}


def _load(name):
    return json.loads((CONFIGS / f"{name}.json").read_text())


# ---- the split ---------------------------------------------------------------------------------
def test_full_benchmark_split_groups_protected_and_determinism():
    sp = full_benchmark_split(POOL, 3, 20261110, CLAUDE_PRIOR)
    g = sp["groups"]
    assert g["headroom"] == ["p8", "p9", "p12", "p22"]
    assert g["no_prior"] == ["p2", "p6", "p13", "p17"]  # deterministic rule: final only
    assert sp["search"] == sp["val"] == g["headroom"]
    assert sp["test"] == POOL  # every task scored, natural order
    assert len(sp["protected"]) == 3 and not set(sp["protected"]) & set(sp["val"])
    # always-pass with the most prior runs first (3/3), never a no-record task
    assert all(CLAUDE_PRIOR[t] == {"n": 3, "passes": 3} for t in sp["protected"])
    assert sp == full_benchmark_split(list(reversed(POOL)), 3, 20261110, CLAUDE_PRIOR)


def test_full_benchmark_split_halts_without_headroom_or_protected():
    allpass = {t: {"n": 2, "passes": 2} for t in POOL}
    with pytest.raises(Halt, match="no task with a prior H0 failure") as ei:
        full_benchmark_split(POOL, 3, 1, allpass)
    assert ei.value.error_class == "SplitTooSmall"
    for n in (0, 12):  # Claude has 11 always-pass tasks
        with pytest.raises(Halt, match="always-pass"):
            full_benchmark_split(POOL, n, 1, CLAUDE_PRIOR)


def test_overlap_allowed_only_in_declared_full_benchmark_mode():
    sp = full_benchmark_split(POOL, 3, 20261110, CLAUDE_PRIOR)
    split = {k: sp[k] for k in ("search", "val", "test", "protected")}
    with pytest.raises(Halt, match="only --smoke allows that") as ei:
        check_overlap(split, smoke=False)  # every other mode keeps the guard
    assert ei.value.error_class == "SplitOverlap"
    check_overlap(split, smoke=False, full_benchmark=True)
    for bad, why in (
        ({**split, "protected": split["val"][:1]}, "also in the check split"),
        ({**split, "search": split["val"][:1]}, "search must equal"),
        ({**split, "test": split["test"][:5]}, "must be in the final"),
    ):
        with pytest.raises(Halt, match=why):
            check_overlap(bad, smoke=False, full_benchmark=True)
    fb = {"split_mode": "full_benchmark"}
    assert full_benchmark_allowed({**fb, "prereg": PREREG_OK})
    unknown = {k: v for k, v in PREREG_OK.items() if k != "declares_full_benchmark"}
    for pr in (None, unknown, {**PREREG_OK, "declares_full_benchmark": False},
               {**PREREG_OK, "refused": "x"}, {"path": "p"}):  # fmt: skip
        assert not full_benchmark_allowed({**fb, "prereg": pr})
    assert not full_benchmark_allowed({"split_mode": "prior", "prereg": PREREG_OK})
    assert check_floors(
        {"profile": "full-x", "split_mode": "full_benchmark", "n_test": 19,
         "k_final": 5, "k_ab": 5, "tolerance": 0.2, "n_protected": 0}
    ) == ["split_mode full_benchmark without a protected task (n_protected < 1)"]  # fmt: skip


# ---- acceptance under the registered rule -------------------------------------------------------
@pytest.mark.parametrize("name", ["paper_analogcoder_claude"])
def test_a_real_fix_can_be_accepted_and_identical_arms_never(name):
    c = _load(name)
    by_task = c["prior_h0"]["ext:analogcoder"]["by_task"]
    sp = full_benchmark_split(c["expect_pool"], c["n_protected"], c["seed"], by_task)
    head, prot = sp["val"], sp["protected"]
    crit = criteria(c["alpha"], c["n_boot"], c["seed"], c["tolerance"], 0.9,
                    protected_mode="full_benchmark")  # fmt: skip
    # a change that fixes 3 headroom tasks in 4 of 5 runs (control: 1 of 5), the other
    # headroom tasks equal, every protected task one regression in five: ACCEPTED
    pairs = {t: ([1, 0, 1, 0, 0], [1, 0, 1, 0, 0]) for t in head}
    for t in head[:3]:
        pairs[t] = ([1, 0, 0, 0, 0], [1, 1, 1, 1, 0])
    for t in prot:
        pairs[t] = ([1] * 5, [1, 1, 1, 1, 0])
    dec = decide(pairs, prot, crit, gain_tasks=head)
    assert dec["accept"], dec
    # one task fixed perfectly is not enough (registered limitation)
    one = {**pairs, **{t: ([1, 0, 1, 0, 0],) * 2 for t in head[1:3]}}
    one[head[0]] = ([0] * 5, [1] * 5)
    assert not decide(one, prot, crit, gain_tasks=head)["accept"]
    # identical arms are never accepted, whatever the pass pattern
    rng = random.Random(7)
    for _ in range(200):
        same = {}
        for t in head + prot:
            a = [rng.randint(0, 1) for _ in range(5)]
            same[t] = (a, list(a))
        assert not decide(same, prot, crit, gain_tasks=head)["accept"]
    # the dry run's power check agrees
    pw = plan.acceptance_power(c, head, by_task)
    assert pw["can_accept"] and pw["three_fixed_most_runs"]["accept"]


# ---- the loop end to end ($0) -----------------------------------------------------------------
PRIOR_T = {
    "t1": {"n": 2, "passes": 2}, "t2": {"n": 2, "passes": 0}, "t3": {"n": 2, "passes": 1},
    "t4": {"n": 1, "passes": 0}, "t5": {"n": 3, "passes": 3}, "t6": {"n": 2, "passes": 2},
    "t7": {"n": 3, "passes": 3},
}  # fmt: skip
HEAD_T = ["t2", "t3", "t4"]
POOL_T = [
    f"t{i}" for i in range(1, 9)
]  # the stub's pool (t9 excluded); t8 has no record


def _fb_cfg(out: Path, **kw):
    c = dict(
        n_search=3,
        n_val=3,
        n_test=8,
        n_protected=2,
        smoke_pool=False,
        search_from_h0_fails=False,
        split_mode="full_benchmark",
        protected_mode="full_benchmark",
        prior_h0={"by_task": PRIOR_T, "model": "m", "identity": {"agent": "bare"}},
        prereg=PREREG_OK,
        expect_pool=POOL_T,
        k_search=1,
        k_ab=2,
        k_final=1,
        rounds=1,
        max_candidates=1,
        tolerance=0.2,
        require_behaviour_spec=True,
        est_llm_usd=0.0,
    )
    c.update(kw)
    return _cfg(out, **c)


def test_loop_full_benchmark_scores_every_task_in_sample(tmp_path, monkeypatch):
    monkeypatch.setattr("pdrl_loop.results.is_smoke", lambda *_a: False)  # 8 tasks
    out = tmp_path / "run"
    lp = Loop(_StubDS(fail_tasks=HEAD_T), _fb_cfg(out))
    res = lp.run()
    assert res["status"] == "complete", res
    sp = json.loads((out / "split.json").read_text())
    assert sp["split_mode"] == "full_benchmark" and sp["in_sample"] is True
    assert sp["split"]["search"] == sp["split"]["val"] == HEAD_T
    assert sp["split"]["protected"] == ["t5", "t7"]  # most prior runs first
    assert sp["groups"]["no_prior"] == ["t8"] and sp["power"]["can_accept"]
    runs = read_jsonl(out / "runs.jsonl")
    fin = {r["task"] for r in runs if r["stage"] == "final"}
    assert fin == set(POOL_T)  # the final scores the whole pool, search tasks included
    assert {r["task"] for r in runs if r["stage"] == "h0"} == set(HEAD_T)
    ab = json.loads((out / "ab_report.json").read_text())
    # the A/B: the check (headroom) tasks + the protected ones, both arms
    assert ab["ab_tasks"] == HEAD_T + ["t5", "t7"] and ab["val_tasks"] == HEAD_T
    assert ab["criteria"]["protected_mode"] == "full_benchmark"
    assert ab["protected"] == ["t5", "t7"]
    assert "fixed subset of the always-pass" in ab["protected_source"]
    rj = json.loads((out / "results.json").read_text())["results"]
    assert rj["in_sample"] is True and rj["label"] == FULL_BENCHMARK_LABEL
    bd = rj["breakdown"]
    assert {k: v["tasks"] for k, v in bd.items()} == {
        "headroom": HEAD_T, "always_pass": ["t1", "t5", "t6", "t7"], "no_prior": ["t8"],
    }  # fmt: skip
    assert bd["headroom"]["final"]["h0"]["pass_rate"] == 0.0
    assert bd["always_pass"]["final"]["h0"]["pass_rate"] == 1.0
    md = (out / "results.md").read_text()
    assert FULL_BENCHMARK_LABEL in md and "Breakdown of the same final" in md


@pytest.mark.parametrize(
    "kw, cls, why",
    [
        ({"prereg": None}, "SplitOverlap", "pinned pre-registration"),
        ({"prereg": {**PREREG_OK, "declares_full_benchmark": False}}, "SplitOverlap",
         "pinned pre-registration"),
        ({"n_test": 7}, "SplitMismatch", "not the registered"),
        ({"expect_pool": POOL_T[:-1]}, "SplitMismatch", "not the registered pool"),
    ],
)  # fmt: skip
def test_loop_full_benchmark_halts_before_any_run(tmp_path, kw, cls, why):
    lp = Loop(_StubDS(fail_tasks=HEAD_T), _fb_cfg(tmp_path / "r", **kw))
    with pytest.raises(Halt, match=why) as ei:
        lp.stage_split()
    assert ei.value.error_class == cls
    assert not (tmp_path / "r" / "runs.jsonl").exists()


def test_power_gate_halts_an_unpowered_full_profile_split(tmp_path):
    one = {t: {"n": 2, "passes": 2} for t in POOL_T}
    one["t2"] = {"n": 5, "passes": 4}  # one check task, control mostly passing
    kw = dict(prior_h0={"by_task": one, "model": "m", "identity": {}}, profile="full-x")
    lp = Loop(_StubDS(), _fb_cfg(tmp_path / "a", n_search=1, n_val=1, **kw))
    with pytest.raises(Halt, match="no change can be accepted") as ei:
        lp.stage_split()
    assert ei.value.error_class == "UnpoweredProtocol"
    lp = Loop(
        _StubDS(),
        _fb_cfg(tmp_path / "b", n_search=1, n_val=1, allow_unpowered=True, **kw),
    )
    lp.stage_split()  # a registered, deliberate choice
    sp = json.loads((tmp_path / "b" / "split.json").read_text())
    assert sp["power"]["can_accept"] is False
    # the same gate guards split mode prior
    cfg = _cfg(tmp_path / "c", n_search=2, n_val=3, n_test=3, smoke_pool=False,
               search_from_h0_fails=False, split_mode="prior", protected_mode="prior",
               profile="full-x", k_ab=5, prior_h0={"by_task": one})  # fmt: skip
    with pytest.raises(Halt, match="no change can be accepted"):
        Loop(_StubDS(), cfg).stage_split()


# ---- CLI: refusals and the launch gate ----------------------------------------------------------
def _doc_repo(tmp_path, text: str) -> tuple[Path, str]:
    repo = tmp_path / "repo"
    (repo / "pre").mkdir(parents=True)
    (repo / "pre" / "doc.md").write_text(text)
    return repo, hashlib.sha256(text.encode()).hexdigest()


def test_cli_refuses_full_benchmark_without_a_declaring_prereg(tmp_path, capsys):
    base = ["run", "--adapter", "ext:analogcoder", "--config", "paper_analogcoder_claude",
            "--cap-usd", "60", "--dry-run"]  # fmt: skip
    rc, io = _main(base + ["--prereg-path", "", "--prereg-sha256", ""], capsys)
    assert rc == 2 and "split mode full_benchmark" in io.err
    repo, sha = _doc_repo(tmp_path, "# a protocol without the mode line\n")
    rc, io = _main(
        base
        + ["--repo", str(repo), "--prereg-path", "pre/doc.md", "--prereg-sha256", sha],
        capsys,
    )
    assert rc == 2 and FULL_BENCHMARK_MARKER in io.err
    # the document absent here (the VM): an ad hoc path / hash never vouches for itself
    rc, io = _main(
        base + ["--repo", str(tmp_path / "none"), "--prereg-sha256", "cd" * 32], capsys
    )
    assert rc == 2 and "split mode full_benchmark" in io.err


def test_a_shipped_config_vouches_for_its_absent_document(tmp_path):
    import argparse

    c = _load("paper_analogcoder_claude")
    ns = argparse.Namespace(
        config="paper_analogcoder_claude",
        prereg_path=c["prereg_path"],
        prereg_sha256=c["prereg_sha256"],
    )
    assert (
        "shipped config paper_analogcoder_claude.json"
        in cli.shipped_config_declares(ns)
    )
    assert cli.shipped_config_declares(argparse.Namespace(**{**vars(ns), "prereg_sha256": "cd" * 32})) is None  # fmt: skip
    p = tmp_path / "copy.json"  # a config outside the shipped dir never vouches
    p.write_text(json.dumps(c))
    assert cli.shipped_config_declares(argparse.Namespace(**{**vars(ns), "config": str(p)})) is None  # fmt: skip
    # ...and every shipped full_benchmark config pins a document that declares the mode
    for f in sorted(CONFIGS.glob("*.json")):
        d = json.loads(f.read_text())
        if d.get("split_mode") == "full_benchmark":
            doc = (REPO / d["prereg_path"]).read_bytes()
            assert hashlib.sha256(doc).hexdigest() == d["prereg_sha256"], f.name
            assert FULL_BENCHMARK_MARKER in doc.decode(), f.name


def test_prereg_check_refuses_undeclared_mode_and_unpowered_split(tmp_path, capsys):
    rc, io = _main(["prereg-check", "--config", "paper_analogcoder_claude", "--repo",
                    str(REPO)], capsys)  # fmt: skip
    rec = json.loads(io.out)
    assert rc == 0 and rec["declares_full_benchmark"] is True
    assert rec["power"]["ext:analogcoder"]["can_accept"] is True
    repo, sha = _doc_repo(tmp_path, "# a protocol without the mode line\n")
    c = {**_load("paper_analogcoder_claude"), "prereg_path": "pre/doc.md",
         "prereg_sha256": sha}  # fmt: skip
    p = tmp_path / "undeclared.json"
    p.write_text(json.dumps(c))
    rc, io = _main(["prereg-check", "--config", str(p), "--repo", str(repo)], capsys)
    assert rc == 3 and "declares" in json.loads(io.out)["refused"]
    # an unpowered registered split (one headroom task): refused unless deliberately allowed
    repo, sha = _doc_repo(tmp_path / "x", FULL_BENCHMARK_MARKER + "\n")
    one = {t: {"n": 2, "passes": 2} for t in POOL}
    one["p12"] = {"n": 5, "passes": 4}  # one check task, control mostly passing
    ph = {**c["prior_h0"]["ext:analogcoder"], "by_task": one}
    c = {**c, "prereg_sha256": sha, "prior_h0": {"ext:analogcoder": ph}}
    p.write_text(json.dumps(c))
    rc, io = _main(["prereg-check", "--config", str(p), "--repo", str(repo)], capsys)
    assert rc == 3 and "cannot accept any change" in json.loads(io.out)["refused"]
    rc, io = _main(["prereg-check", "--config", str(p), "--repo", str(repo),
                    "--allow-unpowered"], capsys)  # fmt: skip
    assert rc == 0


def _launch(env, *args):
    return subprocess.run(
        ["bash", str(FLEET / "launch_run.sh"), "pdrl-eda", "ext:verilogeval", *args],
        capture_output=True,
        text=True,
        env=env,
        timeout=60,
    )


@pytest.mark.parametrize(
    "opt", ["--co", "--con", "--conf", "--confi", "--con=x", "--conf=x", "--confi=x"]
)
def test_launch_refuses_an_abbreviated_config_option(tmp_path, opt):
    env, stub = _stubbed(tmp_path)
    args = [opt] if "=" in opt else [opt, "x"]
    p = _launch(env, *args, "--cap-usd", "0")
    assert p.returncode == 3 and "spell the option --config" in p.stderr
    assert not (stub / "ssh.log").exists()  # refused before anything was shipped


def test_launch_runs_the_prereg_gate_for_config_equals(tmp_path):
    env, stub = _stubbed(tmp_path)
    _launch(env, "--config=paper_analogcoder_claude", "--cap-usd", "0")
    log = (stub / "py.log").read_text()
    assert "prereg-check --config paper_analogcoder_claude" in log


# ---- spec regex guard and match time limit -------------------------------------------------------
@pytest.mark.parametrize(
    "rx",
    [r"(a|aa)+$", r"(\w|\d)*x", r"(?:run|sweep){2,}", r".*run.*sweep", r".+a.{3,}b",
     r"\\.*run\\.*sweep"],  # an escaped backslash before a real wildcard still counts
)  # fmt: skip
def test_spec_guard_refuses_slow_regexes(rx):
    with pytest.raises(behaviour.SpecError, match="backtracking"):
        behaviour.validate_spec({"summary": "s", "all_of": [{"text": rx}]})


@pytest.mark.parametrize(
    "rx",
    [r"(?:ngspice|simx) -b", r"\.dc\s.*sweep", r"(ab)+c", r"run[.*]x[.*]y",
     r"\.dc.*\.sweep"],  # literal dots and [.*] classes are not wildcards
)  # fmt: skip
def test_spec_guard_keeps_plain_regexes(rx):
    behaviour.validate_spec({"summary": "s", "all_of": [{"text": rx}]})


def test_match_has_a_hard_time_limit(tmp_path):
    raw = tmp_path / "raw.jsonl"
    raw.write_text(_line(text="a" * 40 + "b") + "\n" + _line(text="ran a sweep") + "\n")
    rec = {"transcript_raw": str(raw)}
    slow = {
        "summary": "s",
        "all_of": [{"text": r"^(a+)+$"}],
        "any_of": [],
    }  # unvalidated
    t0 = time.monotonic()
    got = behaviour.followed(rec, [slow], timeout_s=1.0)
    assert got["value"] is None and got["reason"].startswith("match_timeout")
    assert time.monotonic() - t0 < 10
    ok = {"summary": "s", "all_of": [{"text": "sweep"}], "any_of": []}
    assert behaviour.followed(rec, [ok])["value"] is True  # the child answers normally


def test_a_failing_matcher_never_loses_the_paid_run(tmp_path, monkeypatch):
    def boom(*_a, **_k):
        raise RuntimeError("matcher died")

    monkeypatch.setattr("pdrl_loop.loop.behaviour_followed", boom)
    out = tmp_path / "run"
    res = Loop(_StubDS(fail_tasks=HEAD_T), _fb_cfg(out)).run()
    assert res["status"] == "complete", res
    b = [r for r in read_jsonl(out / "runs.jsonl") if r["arm"] == "B"]
    assert b and all(r["followed_change"] is None for r in b)
    assert all(
        r["followed_change_detail"]["reason"].startswith("match_error") for r in b
    )


# ---- the fixer note goes to its own class only --------------------------------------------------
def test_fixer_note_only_reaches_the_fixer_of_its_class(tmp_path, monkeypatch):
    seen = []

    def fake_propose(*_a, note=None, **_k):
        seen.append(note)
        return {"candidate": None, "attempts": []}

    monkeypatch.setattr("pdrl_loop.loop.propose", fake_propose)
    lp = Loop(_StubDS(), _cfg(tmp_path / "r"))
    h = _h0(tmp_path)
    lp.state.update(H0=str(h.root), incumbent=str(h.root))
    lp.state["fixer_note"] = {"note": "n", "round": 1, "category": "A", "used_by": None}
    lp._fix({"category": "B"}, "H2", "r2c1")  # another class never saw that change
    assert lp.state["fixer_note"]["used_by"] is None
    lp._fix({"category": "A"}, "H3", "r2c2")
    assert seen == [None, "n"] and lp.state["fixer_note"]["used_by"] == "r2c2"
    lp.state["fixer_note"] = {"note": "n", "round": 1, "used_by": None}  # untagged
    lp._fix({"category": "A"}, "H4", "r3c1")
    assert seen[-1] is None


def test_the_note_is_tagged_with_its_class_when_it_is_written(tmp_path, monkeypatch):
    """A halt between the A/B and the caller's tag must not strand the note: _ab writes the
    class into it (the late tag is a no-op)."""
    from test_paper_analogcoder import _paper_loop

    monkeypatch.setattr(Loop, "_note_category", lambda *_a, **_k: None)
    lp, _res, _prompts = _paper_loop(tmp_path, monkeypatch)
    out = tmp_path / "run"
    r2 = json.loads((out / "rounds" / "r2c1_fix.json").read_text())
    ab = json.loads((out / "ab_report.json").read_text())
    assert r2["fixer_note"] == ab["fixer_note_next_round"]  # still delivered
    assert lp.state["fixer_note"]["category"]


def test_fake_behaviour_spec_still_passes_the_tighter_guard():
    behaviour.validate_spec(FAKE_BEHAVIOUR)
    assert cli.config_power({"split_mode": "default"}) is None
    assert cli.config_power(
        {"split_mode": "prior", "expect_pool": POOL, "prior_h0": {"by_task": {}}}
    ) == {"prior_h0": {"can_accept": False, "error": "invalid literal for int() with "
                       "base 10: 'None'"}}  # fmt: skip


def test_summary_marks_in_sample_rows(monkeypatch):
    from pdrl_loop.results import summary_md

    monkeypatch.setattr("pdrl_loop.results.table_row", lambda *_a, **_k: ["row"])
    monkeypatch.setattr("pdrl_loop.results.md_table", lambda rows, *_a: "TABLE")

    res = {"in_sample": True, "final": {}, "dataset": "ext:analogcoder"}
    s = {"generated_utc": "t", "rows": [{"dataset": "ext:analogcoder", "run_id": "ac-1",
         "results": res}], "citations": []}  # fmt: skip
    md = summary_md(s)
    assert FULL_BENCHMARK_LABEL in md and "(ac-1)" in md
    assert FULL_BENCHMARK_LABEL not in summary_md(
        {**s, "rows": [{**s["rows"][0], "results": {**res, "in_sample": False}}]}
    )


def test_dry_run_on_a_host_without_the_document_uses_the_shipped_config(
    tmp_path, monkeypatch, capsys
):
    from test_paper_analogcoder import _oracle

    def no_dataset(*_a, **_k):
        raise FileNotFoundError("no grader venv here")

    monkeypatch.setattr("pdrl_loop.adapters.make_dataset", no_dataset)
    rc, io = _main(
        ["run", "--adapter", "ext:analogcoder", "--config", "paper_analogcoder_claude",
         "--cap-usd", "60", "--dry-run", "--oracle-run", str(_oracle(tmp_path)),
         "--runs-root", str(tmp_path / "store"), "--repo", str(tmp_path / "vm")],
        capsys,
    )  # fmt: skip
    assert rc == 0, io.err
    assert "(document verified: None)" in io.out and "FULL BENCHMARK" in io.out
