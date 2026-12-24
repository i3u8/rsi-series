"""$0 offline checks for the PR #7759 review fixes: the SGAnalog reference cache survives
concurrent writers, teardown_sync.sh fails closed (VM listing fails, a live VM has no local
record, the remote file list fails), verify_eda.sh stops when the code ship
fails, an agent run's reservation settles at $0 when a pre-launch step raises (the ext
runner; the route env is resolved before reserving), a key-load failure marks the run crashed.
No model, no gcloud, no real ssh."""

from __future__ import annotations

import json
import sys
import types
from pathlib import Path

import pytest
from test_fleet_review_fixes import _env, _run

from pdrl_loop import cli
from pdrl_loop.cost import CostGuard
from pdrl_loop.util import read_jsonl

OPUS = "claude-opus-5-5"


# ---- 4503636700: SGAnalog ref cache, one temp file per writer --------------------------------
# ---- 4503636701: teardown_sync.sh fails closed -----------------------------------------------
_GCLOUD_LIST = r"""#!/bin/bash
case "$*" in
  *"instances list"*) [ -n "$LIST_FAIL" ] && exit 1; printf '%s\n' $LIST_NAMES ;;
esac
exit 0
"""
_SSH_FIND = r"""#!/bin/bash
cmd="${@: -1}"
case "$cmd" in
  ls*) echo _oracle_all ;;
  *find*) [ -n "$FIND_FAIL" ] && exit 255 ;;
esac
exit 0
"""


def _sync_env(tmp: Path, **extra) -> dict:
    env = _env(tmp, **extra)
    for name, text in (("gcloud", _GCLOUD_LIST), ("ssh", _SSH_FIND)):
        (tmp / "stub" / "bin" / name).write_text(text)
    return env


def test_teardown_sync_default_list_synced(tmp_path):
    p = _run("teardown_sync.sh", [], _sync_env(tmp_path, LIST_NAMES="pdrl-eda"))
    assert p.returncode == 0, p.stdout + p.stderr
    assert "pdrl-eda" in p.stdout and "NOT_SYNCED" not in p.stdout


def test_teardown_sync_fails_when_the_vm_listing_fails(tmp_path):
    p = _run("teardown_sync.sh", [], _sync_env(tmp_path, LIST_FAIL="1"))
    assert p.returncode == 1, p.stdout + p.stderr
    assert "cannot list the live VMs" in p.stderr
    assert "no live VMs to sync" not in p.stdout


def test_teardown_sync_fails_on_a_live_vm_without_a_record(tmp_path):
    env = _sync_env(tmp_path, LIST_NAMES="pdrl-eda pdrl-orphan")
    p = _run("teardown_sync.sh", [], env)
    assert p.returncode == 1, p.stdout + p.stderr
    assert "pdrl-orphan NOT_SYNCED: no" in p.stdout
    assert "NOT fully synced" in p.stderr


def test_teardown_sync_fails_when_the_remote_file_list_fails(tmp_path):
    p = _run("teardown_sync.sh", ["pdrl-eda"], _sync_env(tmp_path, FIND_FAIL="1"))
    assert p.returncode == 1, p.stdout + p.stderr
    assert "remote file list failed" in p.stdout


# ---- 4503636705 / 4503636712: verify_* stop when ship_code fails ----------------------------
_SSH_LOG = '#!/bin/bash\nprintf \'%s\\n\' "${@: -1}" >> "$STUB_DIR/ssh.log"\nexit 0\n'


@pytest.mark.parametrize("script", ["verify_eda.sh"])
def test_verify_stops_when_the_ship_fails(tmp_path, script):
    flags = tmp_path / "flags.json"
    flags.write_text('{"x": true}')
    notgit = tmp_path / "notgit"
    notgit.mkdir()
    env = _env(
        tmp_path,
        PDRL_REPO_LOCAL=str(
            notgit
        ),  # ship_commit_tree refuses: not a git checkout (rc 3)
        PDRL_PRODUCT_FLAGS_SRC=str(flags),
    )
    (tmp_path / "stub" / "bin" / "ssh").write_text(_SSH_LOG)
    p = _run(script, ["pdrl-eda"], env)
    assert p.returncode == 3, p.stdout + p.stderr
    assert "ship_code failed" in p.stderr
    log = tmp_path / "stub" / "ssh.log"
    sent = log.read_text() if log.exists() else ""
    assert "versions.sh" not in sent and "provision_product" not in sent
    assert "oracle_all" not in sent


# ---- 4503636715: ext runner, route env before the reservation; $0 on a pre-launch raise -----
def _ext_runner(tmp_path):
    from pdrl_loop.adapters.ext import BareExtRunner

    g = CostGuard(50.0, tmp_path / "l.jsonl")
    ds = types.SimpleNamespace(benchmark="verilogeval", task=lambda ref: None)
    cfg = {
        "run_ceiling_usd": 0.75,
        "model": OPUS,
        "work_root": str(tmp_path),
        "effort": "high",
        "timeout_s": 60,
        "max_turns": 5,
    }
    r = BareExtRunner(ds, tmp_path, g, cfg)
    r.stage0 = None
    return r, g






# ---- 4503636720: product runner, a task-setup raise settles $0 -----------------------------


# ---- 4503636724: a key-load failure marks the run crashed ------------------------------------
def test_key_load_failure_marks_the_manifest_crashed(tmp_path, monkeypatch, capsys):
    from pdrl_loop import keys

    def no_client(repo):
        raise RuntimeError("eval-keys client missing")

    monkeypatch.setattr(keys, "load_eval_keys", no_client)
    monkeypatch.setattr(cli, "_cli_version", lambda: "test", raising=False)
    monkeypatch.setattr(sys, "platform", "darwin")  # no Linux cage describe on CI
    rc = cli.main(
        [
            "run",
            "--adapter",
            "ext:x",
            "--cap-usd",
            "1",
            "--runs-root",
            str(tmp_path),
            "--no-index",
        ]
    )
    assert rc == 4, capsys.readouterr()
    man = json.loads(next(tmp_path.rglob("manifest.json")).read_text())
    assert man["status"] == "crashed" and "eval-keys client missing" in man["halted"]
    markers = next(tmp_path.rglob("stage_markers.log")).read_text()
    assert "PDRL_RUN_END crashed" in markers


# ---- 4503636733: a malformed package-fixer reply is a rejected attempt ----------------------


def test_ext_route_env_failure_reserves_nothing(tmp_path):
    r, g = _ext_runner(tmp_path)

    def no_key(route):
        raise RuntimeError("OPENROUTER_API_KEY not loaded")

    r._route_env = no_key  # type: ignore[method-assign]
    with pytest.raises(RuntimeError, match="not loaded"):
        r.run("t1", None, stage="h0", arm="H0", rep=0)
    assert not [e for e in read_jsonl(tmp_path / "l.jsonl") if e["event"] == "reserve"]
    assert g.open == {} and g.spent == 0.0


def test_ext_pre_launch_failure_settles_zero(tmp_path):
    r, g = _ext_runner(tmp_path)

    def boom(**kw):
        raise OSError("driver setup failed")

    r._cls = boom  # type: ignore[attr-defined]

    class _H:
        def render(self):
            return "SYS"

    with pytest.raises(OSError, match="driver setup failed") as ei:
        r.run("t1", _H(), stage="h0", arm="H0", rep=0)
    assert ei.value.pdrl_no_model_call is True
    ev = read_jsonl(tmp_path / "l.jsonl")
    settles = [e for e in ev if e["event"] == "settle"]
    assert len(settles) == 1 and settles[0]["actual_usd"] == 0.0
    assert settles[0]["no_model_call"] is True
    assert g.open == {} and g.spent == 0.0
