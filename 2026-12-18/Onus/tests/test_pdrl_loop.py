"""PD-RL loop self-checks as pytest ($0, offline: no dataset, no paid call, loopback only).

Run from the repo root:  uv run pytest -q
Each group below is one ``python -m pdrl_loop selftest`` group; a failing check is named
in the assertion message. The same checks run on every fleet VM after provisioning.
"""

from __future__ import annotations

import os
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

from pdrl_loop.tests import selftest, selftest_v2

PDRL = Path(__file__).resolve().parents[1]
REPO = PDRL

GROUPS = {
    "core": selftest.core_tests,
    "sandbox": selftest_v2.sandbox_tests,
    "tracking": selftest_v2.tracking_tests,
    "loop": selftest_v2.loop_tests,
    "guard": selftest_v2.guard_tests,
    "hygiene": selftest_v2.hygiene_tests,
}


@pytest.mark.parametrize("group", list(GROUPS))
def test_selftest_group(group, tmp_path, monkeypatch):
    # the loop records the fleet-provided repo identity when present; keep the run local
    for k in ("PDRL_REPO_SHA", "PDRL_REPO_DIRTY", "PDRL_VM_NAME"):
        monkeypatch.delenv(k, raising=False)
    res: list[tuple[str, bool]] = []
    GROUPS[group](res, tmp_path)
    assert res, f"{group}: no checks ran"
    bad = [n for n, ok in res if not ok]
    assert not bad, f"{group}: {len(bad)}/{len(res)} checks failed: {bad}"


def test_selftest_cli_entrypoint():
    """``python -m pdrl_loop selftest`` (what provision_vm.sh runs on a VM) exits 0."""
    env = {**os.environ, "PYTHONPATH": str(PDRL / "src")}
    for k in ("PDRL_REPO_SHA", "PDRL_REPO_DIRTY", "PDRL_VM_NAME"):
        env.pop(k, None)
    p = subprocess.run(
        [sys.executable, "-m", "pdrl_loop", "selftest"],
        capture_output=True,
        text=True,
        env=env,
        timeout=600,
        stdin=subprocess.DEVNULL,
    )
    assert p.returncode == 0, p.stdout[-3000:] + p.stderr[-3000:]
    assert " passed" in p.stdout.splitlines()[-1]


def test_repo_info_from_git_records_sha_and_dirty(tmp_path, monkeypatch):
    from pdrl_loop.tracking import repo_info

    if not shutil.which("git"):
        pytest.skip("git not installed")
    monkeypatch.delenv("PDRL_REPO_SHA", raising=False)
    g = [
        "git",
        "-C",
        str(tmp_path),
        "-c",
        "user.email=t@example.invalid",
        "-c",
        "user.name=t",
    ]
    subprocess.run([*g, "init", "-q"], check=True)
    (tmp_path / "a.txt").write_text("a\n")
    subprocess.run([*g, "add", "a.txt"], check=True)
    subprocess.run([*g, "commit", "-q", "-m", "a"], check=True)
    head = subprocess.run(
        [*g, "rev-parse", "HEAD"], capture_output=True, text=True, check=True
    ).stdout.strip()
    clean = repo_info(tmp_path)
    assert (
        clean["git_sha"] == head
        and clean["dirty"] is False
        and clean["source"] == "git"
    )
    # an untracked file at the repo root (a PR-body draft) is repo-wide dirt only: the run's
    # code tree (src/) is clean
    (tmp_path / "b.txt").write_text("untracked\n")
    root_only = repo_info(tmp_path, run_dir=tmp_path / "run")
    assert root_only["dirty"] is False and root_only["dirty_repo"] is True
    assert not (tmp_path / "run" / "repo_state").exists()


def test_repo_info_prefers_fleet_env(tmp_path, monkeypatch):
    """On a VM the repo tree ships without .git; the launcher's sha/dirty come via env."""
    from pdrl_loop.tracking import repo_info

    monkeypatch.setenv("PDRL_REPO_SHA", "0123456789abcdef0123456789abcdef01234567")
    monkeypatch.setenv("PDRL_REPO_DIRTY", "1")
    r = repo_info(tmp_path)
    assert (
        r["git_sha"] == "0123456789abcdef0123456789abcdef01234567"
        and r["dirty"] is True
    )
    monkeypatch.setenv("PDRL_REPO_DIRTY", "0")
    assert repo_info(tmp_path)["dirty"] is False


def test_repo_info_without_git_is_explicit(tmp_path, monkeypatch):
    from pdrl_loop.tracking import repo_info

    monkeypatch.delenv("PDRL_REPO_SHA", raising=False)
    monkeypatch.setenv("GIT_CEILING_DIRECTORIES", str(tmp_path.parent))
    r = repo_info(tmp_path)
    assert r["git_sha"] is None and r["dirty"] is None and r["source"] == "unavailable"


def test_cli_defaults_derive_from_package_location(monkeypatch):
    import importlib

    from pdrl_loop import cli

    monkeypatch.delenv("PDRL_REPO", raising=False)
    monkeypatch.delenv("PDRL_RUNS_ROOT", raising=False)
    importlib.reload(cli)
    try:
        assert Path(cli.DEFAULT_REPO) == REPO
        assert (Path(cli.DEFAULT_REPO) / "src" / "pdrl_loop").is_dir()
        assert Path(cli.DEFAULT_RUNS_ROOT) == Path.home() / "pdrl-runs"
    finally:
        monkeypatch.undo()
        importlib.reload(cli)


@pytest.mark.skipif(not shutil.which("bash"), reason="bash not installed")
def test_fleet_common_paths(tmp_path):
    """common.sh derives code paths from its own location and keeps state under PDRL_STATE."""
    store = tmp_path / "store"
    out = subprocess.run(
        [
            "bash",
            "-c",
            'source "$1"; printf "%s\\n" "$PDRL_FLEET" "$PDRL_LOOP" "$PDRL_REPO_LOCAL" '
            '"$PDRL_STATE" "$PDRL_VMS" "$KEY" "$KNOWN" "$PDRL_EXT_SRC" "$PDRL_FLEET_STORE"',
            "_",
            str(PDRL / "fleet" / "common.sh"),
        ],
        capture_output=True,
        text=True,
        timeout=30,
        stdin=subprocess.DEVNULL,
        env={
            "PATH": os.environ.get("PATH", ""),
            "HOME": str(tmp_path),
            "PDRL_STORE": str(store),
        },
    )
    assert out.returncode == 0, out.stderr
    fleet, loop, repo, state, vms, key, known, ext, fstore = out.stdout.splitlines()
    assert (
        Path(fleet) == PDRL / "fleet"
        and Path(loop) == PDRL / "src"
        and Path(repo) == REPO
    )
    assert (
        Path(state) == store / "_fleet_state"
        and Path(vms) == store / "_fleet_state" / "vms"
    )
    assert (
        Path(key).parent == store / "_fleet_state" / "keys"
        and Path(known).parent == Path(key).parent
    )
    assert Path(ext) == store / "_ext_bench_root" and Path(fstore) == store / "_fleet"
    assert oct((store / "_fleet_state").stat().st_mode & 0o777) == "0o700"


#: user-home / session-scratch path fragments (spelled split so this file passes its own check)
NEEDLES = ("/Us" + "ers/", "/private/tmp/claude" + "-5", "claude" + "-501", "/home/" + "abdu", "-Us" + "ers-")


def test_no_machine_specific_paths_in_code():
    """Committed code carries no user-home / session-scratch paths (env vars with defaults only)."""
    bad = []
    for p in PDRL.rglob("*"):
        if (
            p.is_file()
            and p.suffix in (".py", ".sh", ".json", ".md")
            and not {"__pycache__", ".venv", ".git", ".ruff_cache"} & set(p.parts)
        ):
            t = p.read_text(errors="replace")
            for needle in NEEDLES:
                if needle in t:
                    bad.append(f"{p.relative_to(PDRL)}: {needle}")
    assert not bad, bad


def test_gitignore_keeps_state_and_secrets_out():
    if not shutil.which("git"):
        pytest.skip("git not installed")
    probe = [
        "fleet/keys/pdrl_ed25519",
        "fleet/vms/pdrl-eda.ip",
        "fleet/vms/pdrl-eda.provision.log",
        "loop/pdrl_loop/__pycache__/x.pyc",
        "x/model_keys.env",
        "known_hosts",
        "cvdp-5-8dc0759/manifest.json",
        "index.jsonl",
        "_fleet_state/keys/k",
    ]
    p = subprocess.run(
        ["git", "-C", str(PDRL), "check-ignore", "--no-index", *probe],
        capture_output=True,
        text=True,
        timeout=30,
    )
    if p.returncode == 128:
        pytest.skip("not inside a git checkout")
    ignored = set(p.stdout.split())
    assert ignored == set(probe), sorted(set(probe) - ignored)
