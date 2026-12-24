"""Discriminating tests: the reaper never kills a process it cannot prove is the task's.

Live incident (2026-10-16): ``IsolationManifest.self_heal`` at every runner start reaped
crashed entries by the PIDs in their pid files; those PIDs had been REUSED by other live
benchmark runs (a uv / python harness), which were SIGKILLed with their whole trees.
Now a pid-file root is trusted only with the task tag in its environment or a task
marker in its argv, and not when it started before the task's entry; descendants are
walked from verified roots only; refused PIDs are recorded. Each test fails on the
harness before the fix. Run from the repo root:.
"""
from __future__ import annotations

import json
import os
import subprocess
import sys
import time

import pytest

from pdrl_bench.ext_common import isolation as iso

darwin_only = pytest.mark.skipif(sys.platform != "darwin", reason="procargs / ps lstart are macOS here")


def _dead_pid() -> int:
    p = subprocess.Popen([sys.executable, "-c", "pass"])
    p.wait()
    return p.pid


def _crashed_entry(manifest: iso.IsolationManifest, tag: str, pid_file, markers=(), started=None) -> None:
    manifest.record(tag, pid_file=str(pid_file), markers=list(markers), modes={})
    data = json.loads(manifest.path.read_text())
    data[tag]["owner_pid"] = _dead_pid()
    if started is not None:
        data[tag]["started"] = started
    manifest.path.write_text(json.dumps(data))


def _sleeper(*args, env=None) -> subprocess.Popen:
    return subprocess.Popen(["/bin/sh", "-c", "sleep 60 & wait", *args], env=env or dict(os.environ))


@darwin_only
def test_self_heal_never_kills_a_reused_pid_or_its_tree(tmp_path):
    """The live case: the pid file names a PID now owned by an unrelated live run."""
    unrelated = _sleeper()  # another run's harness: no task tag, no task marker
    time.sleep(0.3)
    kids = [int(x) for x in subprocess.run(["/usr/bin/pgrep", "-P", str(unrelated.pid)],
                                           capture_output=True, text=True).stdout.split()]
    pid_file = tmp_path / "cli.pids"
    pid_file.write_text(f"{unrelated.pid}\n")
    manifest = iso.IsolationManifest(tmp_path / "manifest.json")
    _crashed_entry(manifest, "xb-reused", pid_file, markers=[str(tmp_path / "agent_cli")])
    try:
        healed = manifest.self_heal()
        assert unrelated.poll() is None, "an unverified pid-file PID was killed"
        assert all(_alive(k) for k in kids), "its children were killed"
        rec = healed[0]
        assert rec["killed"] == [] and [s["pid"] for s in rec["skipped_suspect_pids"]] == [unrelated.pid]
        assert "reused" in rec["skipped_suspect_pids"][0]["why"]
        assert manifest.entries() == {}
    finally:
        unrelated.kill()
        unrelated.wait()


def _alive(pid: int) -> bool:
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    return True


@darwin_only
def test_a_root_that_started_before_the_entry_is_not_trusted(tmp_path):
    marker = str(tmp_path / "agent_cli")
    early = _sleeper(marker)  # identity looks right but it predates the task's entry
    time.sleep(0.3)
    r = iso.ProcessReaper(tag="xb-early", pid_file=None, markers=[marker], not_before=time.time() + 60)
    try:
        cmd = {pid: c for pid, _pp, c in iso._ps()}[early.pid]
        st = {pid: s for pid, _pp, s, _c in iso._ps_full()}[early.pid]
        assert st is not None and r.verify_root(early.pid, cmd, st) is not None
        assert iso.ProcessReaper(tag="xb-early", pid_file=None, markers=[marker],
                                 not_before=time.time() - 60).verify_root(early.pid, cmd, st) is None
    finally:
        early.kill()
        early.wait()


@darwin_only
def test_a_verified_root_still_takes_its_whole_tree(tmp_path):
    """The genuine crash case keeps working: a tagged CLI and its children are reaped."""
    manifest = iso.IsolationManifest(tmp_path / "manifest.json")
    pid_file = tmp_path / "cli.pids"
    manifest.record("xb-real", pid_file=str(pid_file), markers=[], modes={})
    data = json.loads(manifest.path.read_text())
    data["xb-real"]["owner_pid"] = _dead_pid()
    manifest.path.write_text(json.dumps(data))
    # A non-platform binary (like the agent CLI): its environment is readable, so the tag
    # proves identity. (A platform binary such as /bin/sh hides its env: unverifiable.)
    root = subprocess.Popen([sys.executable, "-c", "import subprocess,time; subprocess.Popen(['/bin/sleep','60']); "
                             "time.sleep(60)"], env={**os.environ, iso.TAG_ENV: "xb-real"})
    pid_file.write_text(f"{root.pid}\n")
    time.sleep(0.3)
    kids = [int(x) for x in subprocess.run(["/usr/bin/pgrep", "-P", str(root.pid)],
                                           capture_output=True, text=True).stdout.split()]
    try:
        healed = manifest.self_heal()
        assert root.pid in healed[0]["killed"] and set(kids) <= set(healed[0]["killed"])
        root.wait(timeout=5)
    finally:
        if root.poll() is None:
            root.kill()


def test_self_heal_skips_an_entry_whose_owner_runner_is_alive(tmp_path):
    manifest = iso.IsolationManifest(tmp_path / "manifest.json")
    manifest.record("xb-live", pid_file=None, markers=[], modes={})
    data = json.loads(manifest.path.read_text())
    owner = subprocess.Popen([sys.executable, "-c", "import time; time.sleep(30)"])
    data["xb-live"]["owner_pid"] = owner.pid
    manifest.path.write_text(json.dumps(data))
    try:
        assert manifest.self_heal() == [] and "xb-live" in manifest.entries()
    finally:
        owner.kill()
        owner.wait()


@darwin_only
def test_an_early_root_is_not_reaped_through_the_marker_scan_either(tmp_path):
    """reap(), not just verify_root: a root rejected for its start time is never signalled."""
    marker = str(tmp_path / "agent_cli")
    early = subprocess.Popen([sys.executable, "-c", "import time; time.sleep(60)", marker])
    time.sleep(0.3)
    pid_file = tmp_path / "cli.pids"
    pid_file.write_text(f"{early.pid}\n")
    r = iso.ProcessReaper(tag="xb-early2", pid_file=str(pid_file), markers=[marker], not_before=time.time() + 60)
    try:
        assert r.reap(grace_s=0.2) == [] and early.poll() is None
        assert early.pid in r.skipped and "before the task's entry" in r.skipped[early.pid]["why"]
    finally:
        early.kill()
        early.wait()


@darwin_only
def test_tag_must_match_exactly_not_as_a_prefix(tmp_path):
    other = subprocess.Popen([sys.executable, "-c", "import time; time.sleep(60)"],
                             env={**os.environ, iso.TAG_ENV: "xb-run-10"})
    time.sleep(0.3)
    try:
        assert other.pid not in iso.ProcessReaper(tag="xb-run-1", pid_file=None, markers=[]).candidates()
        assert other.pid in iso.ProcessReaper(tag="xb-run-10", pid_file=None, markers=[]).candidates()
    finally:
        other.kill()
        other.wait()


def test_marker_must_match_a_whole_path():
    r = iso.ProcessReaper(tag="", pid_file=None, markers=["/x/runs/t1__r0/agent_cli"])
    assert r._identity(1, "sandbox-exec -f /x/runs/t1__r0/agent_cli/sandbox.sb claude")
    assert not r._identity(1, "python /x/runs/t1__r0/agent_cli_other/run.py")


def test_unknown_start_time_is_not_trusted_once_the_entry_time_is_known():
    r = iso.ProcessReaper(tag="", pid_file=None, markers=["/x/agent_cli"], not_before=time.time())
    assert "unavailable" in r.verify_root(1, "claude /x/agent_cli", None)
    assert iso.ProcessReaper(tag="", pid_file=None, markers=["/x/agent_cli"]).verify_root(
        1, "claude /x/agent_cli", None) is None
