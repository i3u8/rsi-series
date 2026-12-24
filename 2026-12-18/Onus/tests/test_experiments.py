"""$0 checks of the experiment catalogue (docs/experiments.md): every shipped config loads and
dry-runs from the repository's own paths (the published oracle file), the held-out split,
and scripts/run_experiment.sh argument handling
(paid kinds refused without --cap and --yes-spend; --print-only never calls the cloud)."""

from __future__ import annotations

import os
import shutil
import subprocess
from pathlib import Path

import pytest

from pdrl_loop import cli
from pdrl_loop.loop import Halt, held_out_split, parse_held_out_test

REPO = Path(__file__).resolve().parents[1]
CONFIGS = REPO / "src" / "pdrl_loop" / "configs"
ORACLES = REPO / "results" / "oracle_2026-11-11"
SCRIPT = REPO / "scripts" / "run_experiment.sh"
EXT = ("analogcoder",)

#: (config, adapters it is meant for, cap for the dry run)
MATRIX = [
    ("screen_claude", [f"ext:{b}" for b in EXT], 200),
    ("smoke_v2", [f"ext:{b}" for b in EXT], 50),
    ("full_claude", [f"ext:{b}" for b in EXT], 400),
    ("full_analogcoder", ["ext:analogcoder"], 120),
    ("paper_analogcoder_claude", ["ext:analogcoder"], 120),
]


def test_every_shipped_config_is_in_the_matrix():
    shipped = {p.stem for p in CONFIGS.glob("*.json")}
    assert shipped == {c for c, _a, _cap in MATRIX}


def _dry(config, adapter, cap, tmp_path, monkeypatch, capsys, extra=()):
    def no_dataset(*_a, **_k):
        raise FileNotFoundError("no benchmark clone here")

    # no clone here: the plan falls back to the oracle file
    monkeypatch.setattr("pdrl_loop.adapters.make_dataset", no_dataset)
    argv = ["run", "--adapter", adapter, "--config", config, "--cap-usd", str(cap),
            "--dry-run", "--runs-root", str(tmp_path / "store"), *extra]  # fmt: skip
    argv += ["--oracle-run", str(ORACLES / f"oracle_{adapter[4:]}.json")]
    if config == "smoke_v2":
        argv += ["--model", "claude-opus-5-5"]
    rc = cli.main(argv)
    return rc, capsys.readouterr()


@pytest.mark.parametrize(
    "config, adapter, cap", [(c, a, cap) for c, ads, cap in MATRIX for a in ads]
)
def test_config_dry_runs_from_repo_paths(config, adapter, cap, tmp_path, monkeypatch, capsys):
    rc, io = _dry(config, adapter, cap, tmp_path, monkeypatch, capsys)
    assert rc == 0, io.err
    assert "DRY RUN ($0, no agent run, no model call)" in io.out
    assert f"dataset={adapter}" in io.out


def _by_task(n_head=21, n_pass=60):
    bt = {f"h{i}": {"n": 2, "passes": i % 2} for i in range(n_head)}
    bt.update({f"a{i}": {"n": 2, "passes": 2} for i in range(n_pass)})
    return bt


def test_held_out_split_shape_and_determinism():
    bt = _by_task()
    sp = held_out_split(sorted(bt), 11, 10, 10, 3, 7, bt)
    assert sp == held_out_split(sorted(bt, reverse=True), 11, 10, 10, 3, 7, bt)
    assert sp["search"] == sp["val"] and len(sp["val"]) == 11
    assert len(sp["test"]) == 20 and len(sp["protected"]) == 3
    assert set(sp["val"]) | set(sp["test_groups"]["headroom"]) == {t for t in bt if t[0] == "h"}
    assert all(t.startswith("a") for t in sp["test_groups"]["always_pass"] + sp["protected"])
    assert not set(sp["test"]) & (set(sp["val"]) | set(sp["protected"]))
    # the headroom deal is stratified by prior pass rate (0/2 and 1/2 in both splits)
    rates = {t: bt[t]["passes"] for t in sp["val"]}
    assert set(rates.values()) == {0, 1}
    assert held_out_split(sorted(bt), 11, 10, 10, 3, 8, bt)["val"] != sp["val"]


def test_held_out_split_never_shrinks():
    bt = _by_task(n_head=15)
    with pytest.raises(Halt):
        held_out_split(sorted(bt), 11, 10, 10, 3, 7, bt)
    bt = _by_task(n_pass=12)
    with pytest.raises(Halt):
        held_out_split(sorted(bt), 11, 10, 10, 3, 7, bt)
    assert parse_held_out_test("10/10") == (10, 10)
    for bad in ("10", "a/b", "0/10"):
        with pytest.raises(ValueError):
            parse_held_out_test(bad)


# ---- scripts/run_experiment.sh ---------------------------------------------------------------
BASH = shutil.which("bash")


def _sh(*args, env=None):
    e = {**os.environ, "PDRL_PY_LOCAL": str(Path(os.sys.executable)), **(env or {})}
    return subprocess.run([BASH, str(SCRIPT), *args], capture_output=True, text=True, env=e,
                          cwd=REPO, timeout=120)  # fmt: skip


@pytest.mark.skipif(BASH is None, reason="bash not installed")
@pytest.mark.parametrize(
    "args, why",
    [
        ((), "usage"),
        (("analogcoder",), "usage"),
        (("nosuch", "screen"), "unknown benchmark"),
        (("sganalog", "screen"), "unknown benchmark"),
        (("analogcoder", "nosuch"), "unknown kind"),
        (("analogcoder", "functional"), "unknown kind"),
        (("analogcoder", "screen"), "pass --cap USD"),
        (("analogcoder", "full", "--yes-spend"), "pass --cap USD"),
        (("analogcoder", "screen", "--cap", "45"), "add --yes-spend"),
        (("analogcoder", "screen", "--cap", "abc", "--yes-spend"), "--cap must be a number"),
        (("analogcoder", "screen", "--cap", "0", "--yes-spend"), "must be > 0"),
        (("analogcoder", "smoke", "--cap", "9", "--yes-spend", "--task-list", "/no/such/file"), "no such file"),
        (("analogcoder", "screen", "--bogus"), "unknown option"),
        (("analogcoder", "plan", "--for", "nosuch"), "--for must be"),
    ],
)
def test_entry_script_refusals(args, why):
    p = _sh(*args, "--print-only") if len(args) >= 2 else _sh(*args)
    assert p.returncode == 2, (p.stdout, p.stderr)
    assert why in p.stderr
    assert "gcloud" not in p.stdout


@pytest.mark.skipif(BASH is None, reason="bash not installed")
def test_entry_script_print_only_paid_path():
    p = _sh("analogcoder", "screen", "--cap", "45", "--yes-spend", "--print-only",
            "--", "--exclude", "p1,p2")  # fmt: skip
    assert p.returncode == 0, p.stderr
    out = p.stdout
    order = ["net_fw.sh", "create_vm.sh", "provision_vm.sh", "verify_eda.sh", "push_keys.sh",
             "api_preflight.sh", "--dry-run", "launch_run.sh", "follow_run.sh", "teardown_sync.sh",
             "teardown_all.sh", "teardown_verify.sh"]  # fmt: skip
    pos = [out.find(s) for s in order]
    assert all(i >= 0 for i in pos) and pos == sorted(pos), list(zip(order, pos))
    launch = next(ln for ln in out.splitlines() if "launch_run.sh" in ln)
    for s in ("pdrl-analogcoder-screen", "ext:analogcoder", "--config screen_claude", "--cap-usd 45",
              "--oracle-run", "--exclude p1\\,p2"):  # fmt: skip
        assert s in launch, (s, launch)
    p = _sh("analogcoder", "smoke", "--cap", "9", "--yes-spend", "--print-only")
    assert p.returncode == 0, p.stderr
    launch = next(ln for ln in p.stdout.splitlines() if "launch_run.sh" in ln)
    assert "--config smoke_v2" in launch and "claude-opus-5-5" in launch
    p = _sh("analogcoder", "paper", "--cap", "120", "--yes-spend", "--print-only")
    assert p.returncode == 0 and "--config paper_analogcoder_claude" in p.stdout


@pytest.mark.skipif(BASH is None, reason="bash not installed")
def test_entry_script_plan_runs_the_dry_run(tmp_path):
    p = _sh("analogcoder", "plan", "--for", "full", "--cap", "120",
            env={"PDRL_STORE": str(tmp_path), "EXT_BENCH_ROOT": str(tmp_path / "none")})  # fmt: skip
    assert p.returncode == 0, p.stderr
    assert "DRY RUN ($0" in p.stdout and "dataset=ext:analogcoder" in p.stdout
    assert "rounds=4:" in p.stdout
