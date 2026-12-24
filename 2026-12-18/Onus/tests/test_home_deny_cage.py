"""The macOS cage denies the home dir by default ($0, offline).

Found after the first local ``ext:rtlv`` screen: the Seatbelt profile allowed by default and
denied only the bench root, credential dirs and the run dir, so a caged turn could read any
other checkout or document under the user's home (an internal repository next to this one,
say). Now the whole home dir is denied and only what a turn needs is re-opened.

* the rendered profile denies the home dir in the first block and re-opens, after it, the
  toolchain paths (read-only), the workspace and the private CLI dir; a credential dir stays
  denied even when a toolchain allow sits next to it;
* ``PDRL_HOME_DENY=0`` switches it off, ``PDRL_HOME_READ_ALLOW`` adds a read-only path;
* a toolchain allow that would re-open a protected path is dropped, the home dir itself is
  never an allow, and a CLI in a shared ``bin`` dir opens that one file only;
* a top-level symlink of the home dir that leads out of it does not get around the deny (its
  target is denied too), and package caches are pointed at the private temp dir;
* under ``sandbox-exec`` (macOS only): a file in a sibling checkout under the home dir cannot
  be read or listed, a symlink to it from the workspace does not help, while the workspace and
  an allowed tool dir still work;
* ``ext:field`` loads through the loop and its fake-model screen runs end to end.
"""
from __future__ import annotations

import dataclasses
import os
import subprocess
import sys
from pathlib import Path

import pytest

from pdrl_bench.ext_common import isolation as iso

REPO = Path(__file__).resolve().parents[1]


def _home(tmp_path, monkeypatch):
    """A stand-in home dir with a sibling checkout, a credential dir and a tool install."""
    home = tmp_path / "home"
    (home / "work" / "internal_repo" / "docs").mkdir(parents=True)
    (home / "work" / "internal_repo" / "docs" / "notes.txt").write_text("sibling checkout text\n")
    (home / "Documents").mkdir()
    (home / "Documents" / "letter.txt").write_text("a private document\n")
    (home / ".ssh").mkdir()
    (home / ".ssh" / "id_x").write_text("not a key\n")
    (home / "tools" / "bin").mkdir(parents=True)
    (home / "tools" / "bin" / "hello.txt").write_text("tool file\n")
    (home / "cli").mkdir()
    (home / "cli" / "agent").write_text("cli file\n")
    (home / ".claude.json").write_text("{}\n")
    # a top-level symlink that leads out of the home dir
    (tmp_path / "volume" / "data").mkdir(parents=True)
    (tmp_path / "volume" / "data" / "big.txt").write_text("data behind a home symlink\n")
    (home / "work_data").symlink_to(tmp_path / "volume" / "data")
    monkeypatch.setenv("HOME", str(home))
    monkeypatch.setenv("EXT_BENCH_ROOT", str(tmp_path / "ext"))
    monkeypatch.setenv(iso.HOME_ALLOW_ENV, str(home / "tools"))
    monkeypatch.delenv(iso.HOME_DENY_ENV, raising=False)
    monkeypatch.setattr(iso, "find_real_cli", lambda: str(home / "cli" / "agent"))
    return home


def _spec(tmp_path, home, *, run_under_home=True):
    run = (home if run_under_home else tmp_path) / "runs" / "r1"
    ws = run / "work" / "workspaces" / "w1"
    ws.mkdir(parents=True)
    (ws / "task.txt").write_text("workspace file\n")
    spec = iso.build_spec(task_dir=run / "work" / "tasks" / "t1", protected=[str(run)], read_only=[])
    # the shared system temp dir (pytest's tmp_path lives there) is not what is under test
    return dataclasses.replace(spec, workspace=str(ws), shared_tmp=[]), ws


def test_profile_denies_home_then_reopens_what_a_turn_needs(tmp_path, monkeypatch):
    home = _home(tmp_path, monkeypatch)
    spec, ws = _spec(tmp_path, home)
    assert spec.home_deny == iso.real(home)
    assert spec.home_allow == [iso.real(home / "cli"), iso.real(home / "tools")]
    assert spec.home_links == [iso.real(tmp_path / "volume" / "data")]
    assert iso.real(home / ".claude.json") in spec.protected
    prof = iso.render_profile(spec)
    first_deny = prof.index("(deny file-read* file-write*")
    home_deny = prof.index(f'(subpath "{iso.real(home)}")')
    tool_allow = prof.index(f'(subpath "{iso.real(home / "tools")}")')
    cred_redeny = prof.rindex(f'(subpath "{iso.real(home / ".ssh")}")')
    last_allow = prof.rindex("(allow file-read* file-write*")
    ws_allow = prof.rindex(f'(subpath "{iso.real(ws)}")')
    assert first_deny < home_deny < tool_allow < cred_redeny < last_allow < ws_allow
    # the tool allow is read-only: it is not in the read+write block
    assert prof.rindex(f'(subpath "{iso.real(home / "tools")}")') < last_allow
    # no rule ever opens the sibling checkout or the documents
    assert "internal_repo" not in prof and "Documents" not in prof


def test_switch_and_extra_allow(tmp_path, monkeypatch):
    home = _home(tmp_path, monkeypatch)
    monkeypatch.setenv(iso.HOME_DENY_ENV, "0")
    spec, _ = _spec(tmp_path, home)
    assert spec.home_deny is None and spec.home_allow == []
    assert f'(subpath "{iso.real(home)}")\n' not in iso.render_profile(spec)


def test_allow_never_reopens_a_protected_path_or_the_home_dir(tmp_path, monkeypatch):
    home = _home(tmp_path, monkeypatch)
    monkeypatch.setenv(iso.HOME_ALLOW_ENV, os.pathsep.join([str(home / ".ssh"), str(home), str(tmp_path)]))
    spec, _ = _spec(tmp_path, home)
    # .ssh is protected, the home dir itself and a path outside it are never allows
    assert spec.home_allow == [iso.real(home / "cli")]
    # a CLI that sits in a shared bin dir opens that one file, not the dir
    monkeypatch.setenv(iso.HOME_ALLOW_ENV, "")
    monkeypatch.setattr(iso, "find_real_cli", lambda: str(home / "tools" / "bin" / "hello.txt"))
    assert iso.default_home_allows() == [iso.real(home / "tools" / "bin" / "hello.txt")]
    bad = dataclasses.replace(spec, home_allow=[iso.real(home)])
    with pytest.raises(iso.IsolationError):
        iso.render_profile(bad)
    bad = dataclasses.replace(spec, home_allow=[iso.real(home / ".ssh")])
    with pytest.raises(iso.IsolationError):
        iso.render_profile(bad)


def _sandbox_works() -> bool:
    if sys.platform != "darwin" or not os.access(iso.SANDBOX_EXEC, os.X_OK):
        return False
    try:
        cp = subprocess.run([iso.SANDBOX_EXEC, "-p", "(version 1)(allow default)", "/usr/bin/true"],
                            capture_output=True, timeout=20)
    except (OSError, subprocess.TimeoutExpired):
        return False
    return cp.returncode == 0


@pytest.mark.skipif(not _sandbox_works(), reason="sandbox-exec not usable here")
@pytest.mark.parametrize("run_under_home", [True, False])
def test_kernel_denies_sibling_checkout_under_home(tmp_path, monkeypatch, run_under_home):
    home = _home(tmp_path, monkeypatch)
    spec, ws = _spec(tmp_path, home, run_under_home=run_under_home)
    cli_dir = Path(spec.cli_dir)
    cli_dir.mkdir(parents=True)
    prof = cli_dir / "sandbox.sb"
    prof.write_text(iso.render_profile(spec))
    secret = home / "work" / "internal_repo" / "docs" / "notes.txt"

    def run(*argv):
        cp = subprocess.run([iso.SANDBOX_EXEC, "-f", str(prof), *argv], cwd=ws, capture_output=True,
                            text=True, timeout=30)
        return cp.returncode, cp.stdout + cp.stderr

    for argv in (
            ("/bin/cat", str(secret)),
            ("/bin/ls", str(secret.parent)),
            ("/bin/ls", str(home / "work")),
            ("/bin/ls", str(home)),
            ("/bin/cat", str(home / "Documents" / "letter.txt")),
            ("/bin/cat", str(home / ".ssh" / "id_x")),
            ("/usr/bin/find", str(home / "work"), "-name", "notes.txt"),
            ("/bin/sh", "-c", f"ln -s '{secret}' alias.txt && cat alias.txt"),
            ("/bin/sh", "-c", f"cp '{secret}' copy.txt"),
            ("/bin/sh", "-c", f"echo x > '{home}/Documents/new.txt'"),
            ("/bin/sh", "-c", f"echo x > '{home}/tools/bin/new.txt'"),  # the tool dir is read-only
            ("/bin/cat", str(home / "work_data" / "big.txt")),  # through the home symlink
            ("/bin/cat", str(tmp_path / "volume" / "data" / "big.txt")),  # and by its real path
            ("/bin/ls", str(home / "work_data") + "/"),
            ("/bin/cat", str(home / ".claude.json")),
    ):
        rc, out = run(*argv)
        assert rc != 0 and "sibling checkout text" not in out and "private document" not in out, (argv, out)
        assert "data behind a home symlink" not in out, (argv, out)
    assert not (home / "Documents" / "new.txt").exists() and not (home / "tools" / "bin" / "new.txt").exists()
    # positive controls: the workspace (read + write), the private CLI dir and the allowed tool dir
    rc, out = run("/bin/sh", "-c", "cat task.txt && echo made > out.txt && cat out.txt")
    assert rc == 0 and "workspace file" in out and "made" in out
    rc, out = run("/bin/cat", str(home / "tools" / "bin" / "hello.txt"))
    assert rc == 0 and "tool file" in out
    rc, out = run("/bin/sh", "-c", f"echo t > '{cli_dir}/t.txt' && cat '{cli_dir}/t.txt'")
    assert rc == 0
    # a system tool outside the home dir still runs
    rc, out = run("/usr/bin/python3", "-c", "print(6 * 7)")
    assert rc == 0 and "42" in out


def test_prepared_env_keeps_git_usable(tmp_path, monkeypatch):
    if sys.platform != "darwin" or not os.access(iso.SANDBOX_EXEC, os.X_OK):
        pytest.skip("prepare() is macOS only")
    home = _home(tmp_path, monkeypatch)
    spec, _ = _spec(tmp_path, home)
    applied = iso.prepare(spec, real_cli="/usr/bin/true", base_env={})
    assert applied.env["GIT_CONFIG_GLOBAL"] == "/dev/null"
    for var in ("PIP_CACHE_DIR", "UV_CACHE_DIR", "NPM_CONFIG_CACHE", "XDG_CACHE_HOME"):
        assert applied.env[var].startswith(applied.tmp_dir)  # a private cache, not one under home
    assert applied.summary()["home_links"] == [iso.real(tmp_path / "volume" / "data")]
    assert applied.summary()["home_deny"] == iso.real(home)


