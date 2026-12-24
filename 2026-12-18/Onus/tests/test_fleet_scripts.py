"""$0 offline checks of the fleet shell scripts: syntax, common.sh sourced from bash AND zsh
(no BASH_SOURCE error, no `set -e` leaking into an interactive zsh), the teardown routing of
VM run-store entries, the helper set (dry run, oracle, verify), and launch_run / follow_run /
run_detached against stub ssh, rsync and driver python on PATH. No gcloud, no real ssh."""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
from pathlib import Path

import pytest

FLEET = Path(__file__).resolve().parents[1] / "fleet"
PERSONAL = (
    "/Us" + "ers/"
)  # a Mac home path (spelled so this file passes the same check)
SCRIPTS = sorted(FLEET.glob("*.sh")) + sorted((FLEET / "remote").glob("*.sh"))


@pytest.mark.parametrize(
    "script", SCRIPTS, ids=lambda p: p.relative_to(FLEET).as_posix()
)
def test_bash_syntax(script):
    p = subprocess.run(["bash", "-n", str(script)], capture_output=True, text=True)
    assert p.returncode == 0, p.stderr


def test_helpers_present_and_stale_dryrun_gone():
    for rel in (
        "dryrun_vm.sh",
        "verify_eda.sh",
        "remote/oracle_all.py",
    ):
        assert (FLEET / rel).is_file(), rel
    assert not (FLEET / "dryrun_all.sh").exists()
    dry = (FLEET / "dryrun_vm.sh").read_text()
    assert "--config smoke_v2" in dry and "_dryrun_vm" in dry and PERSONAL not in dry
    for rel in (
        "verify_eda.sh",
        "remote/oracle_all.py",
        "dryrun_vm.sh",
    ):
        assert PERSONAL not in (FLEET / rel).read_text(), rel


def _env(tmp: Path) -> dict:
    env = {k: v for k, v in os.environ.items() if not k.startswith("PDRL_")}
    env.update(
        HOME=str(tmp),
        PDRL_STORE=str(tmp / "store"),
        PDRL_FLEET_ENV=str(tmp / "no-fleet.env"),
        PDRL_PROJECT="test-project",
        PDRL_ACCOUNT="fleet@test-project.iam.example",
    )
    return env


# store_dest with a stub vssh: "fake-run" has a fake_model manifest, "paid-run" does not
_ROUTES = (
    'vssh() { case "$2" in *fake-run*) echo true ;; *) echo false ;; esac; }; '
    "for d in _dryrun_vm _oracle_all fake-run paid-run; do store_dest pdrl-eda $d; done"
)


@pytest.mark.parametrize("shell", ["bash", "zsh"])
def test_common_sourced_from_shell_and_routes(shell, tmp_path):
    if not shutil.which(shell):
        pytest.skip(f"{shell} not installed")
    cmd = f"source {FLEET / 'common.sh'}; echo FLEET=$PDRL_FLEET; {_ROUTES}; "
    if shell == "zsh":  # an error after sourcing must not end an interactive zsh
        cmd += "false; echo still-here"
    p = subprocess.run(
        [shell, "-c", cmd], capture_output=True, text=True, env=_env(tmp_path)
    )
    assert p.returncode == 0, p.stderr
    assert "parameter not set" not in p.stderr and "BASH_SOURCE" not in p.stderr
    lines = p.stdout.split()
    store = tmp_path / "store"
    assert f"FLEET={FLEET}" in lines
    assert lines[-4 if shell == "bash" else -5 :][:4] == [
        f"{store}/_dryrun_vm",
        f"{store}/_oracle_all/pdrl-eda",
        f"{store}/_dryrun_vm/fake-run",
        f"{store}/paid-run",
    ]
    if shell == "zsh":
        assert lines[-1] == "still-here"


# ---- launch / follow with stubbed ssh, rsync and driver python on PATH (no network) ----
# ssh stub: logs each remote command (NUL-separated) and answers the few the scripts ask;
# a `tail -n +K -F` call N replays stub/tail_N.out and exits with stub/tail_N.rc (default 255).
_SSH_STUB = r"""#!/bin/bash
S="$STUB_DIR"; cmd="${@: -1}"
printf '%s\0' "$cmd" >> "$S/ssh.log"
case "$cmd" in
  *"mkdir ~/pdrl/code/"*) echo /home/pdrl; if [ -f "$S/prev" ]; then cat "$S/prev"; fi ;;
  *code-hash*) echo abc1234 ;;
  *"tail -n +"*)
    n=$(( $(cat "$S/tail_n" 2>/dev/null || echo 0) + 1 )); echo "$n" > "$S/tail_n"
    if [ -f "$S/tail_$n.out" ]; then cat "$S/tail_$n.out"; fi
    exit "$(cat "$S/tail_$n.rc" 2>/dev/null || echo 255)" ;;
  *"cat >"*) cat > /dev/null ;;
  *launched*) echo "launched pid 42" ;;
esac
exit 0
"""
_RSYNC_STUB = '#!/bin/bash\nprintf \'%s\\n\' "$*" >> "$STUB_DIR/rsync.log"\nexit 0\n'
_PY_STUB = (
    "#!/bin/bash\n"
    'printf \'%s\\n\' "$*" >> "$STUB_DIR/py.log"\n'
    'case "$*" in *run-id*) echo verilogeval-1-abc1234 ;; esac\n'
)


def _stubbed(tmp: Path) -> tuple[dict, Path]:
    stub = tmp / "stub"
    (stub / "bin").mkdir(parents=True)
    for name, text in (("ssh", _SSH_STUB), ("rsync", _RSYNC_STUB), ("py", _PY_STUB)):
        p = stub / "bin" / name
        p.write_text(text)
        p.chmod(0o755)
    env = _env(tmp)
    env.update(
        STUB_DIR=str(stub),
        PATH=f"{stub / 'bin'}:{env['PATH']}",
        PDRL_PY=str(stub / "bin" / "py"),
        PDRL_REPO_LOCAL=str(_git_repo(tmp / "repo")),
    )
    vms = tmp / "store" / "_fleet_state" / "vms"
    vms.mkdir(parents=True)
    (vms / "pdrl-eda.ip").write_text("10.0.0.9\n")
    (vms / "pdrl-eda.json").write_text('{"name":"pdrl-eda","zone":"us-west1-b"}\n')
    return env, stub


def _git_repo(repo: Path) -> Path:
    """A committed checkout shaped like this repo (src/ is what ships)."""
    files = {
        "src/pdrl_loop/x.py": "X = 1\n",
        "src/pdrl_bench/y.py": "Y = 1\n",
        "README.md": "readme\n",
        "pyproject.toml": "[tool.uv]\n",
    }
    for rel, text in files.items():
        (repo / rel).parent.mkdir(parents=True, exist_ok=True)
        (repo / rel).write_text(text)
    vcs = shutil.which("git")
    for args in (
        ["init", "-q"],
        ["add", "-A"],
        ["-c", "user.name=t", "-c", "user.email=t@example.com", "commit", "-qm", "c1"],
    ):
        subprocess.run([vcs, *args], cwd=repo, check=True, capture_output=True)
    return repo


def _ssh_cmds(stub: Path) -> list[str]:
    log = stub / "ssh.log"
    return [c for c in log.read_text().split("\0") if c] if log.exists() else []


def _launch(env: dict) -> dict:
    p = subprocess.run(
        ["bash", str(FLEET / "launch_run.sh"), "pdrl-eda", "ext:verilogeval"]
        + ["--cap-usd", "0"],
        capture_output=True,
        text=True,
        env=env,
        timeout=60,
    )
    assert p.returncode == 0, p.stderr
    assert p.stdout.split()[-1] == "verilogeval-1-abc1234"
    run = Path(env["PDRL_STORE"]) / "verilogeval-1-abc1234"
    return json.loads((run / "launch.json").read_text())


def test_launch_ships_to_a_fresh_versioned_code_dir(tmp_path):
    """Each launch ships into its own ~/pdrl/code/<hash>-.../ (mkdir without -p, so an existing
    dir a running job uses is refused), never rsyncs --delete into the shared ~/pdrl/{loop,
    fleet}, and the detached job runs from that dir; a second launch hard-links from `current`
    into a NEW dir instead of rewriting the first."""
    env, stub = _stubbed(tmp_path)
    first = _launch(env)["code_dir"]
    assert re.fullmatch(r"/home/pdrl/pdrl/code/abc1234-[0-9TZ]+-\d+-\d+", first), first
    (stub / "prev").write_text(
        first + "\n"
    )  # the VM's `current` now points at launch 1
    (Path(env["PDRL_STORE"]) / "verilogeval-1-abc1234").rename(tmp_path / "run1")
    second = _launch(env)["code_dir"]
    assert second != first and second.startswith("/home/pdrl/pdrl/code/abc1234-")

    rsyncs = (stub / "rsync.log").read_text().splitlines()
    assert len(rsyncs) == 4, rsyncs
    dest_re = r"pdrl@10\.0\.0\.9:pdrl/code/abc1234-[^/]+/(loop|fleet/remote)/"
    for line in rsyncs:
        assert re.fullmatch(dest_re, line.split()[-1]), line
    assert not any("--link-dest" in r for r in rsyncs[:2])  # launch 1: no previous dir
    assert rsyncs[0].split()[-2].endswith("/src/")  # src/ ships as the VM's loop/
    for r, rel in zip(rsyncs[2:], ("loop", "fleet/remote")):
        assert f"--link-dest={first}/{rel}/" in r, r
        assert second.rsplit("/", 1)[1] in r.split()[-1], r

    cmds = _ssh_cmds(stub)
    for code in (first, second):
        cid = code.rsplit("/", 1)[1]
        assert any(f"mkdir ~/pdrl/code/{cid};" in c for c in cmds), cid
        assert not any(f"mkdir -p ~/pdrl/code/{cid};" in c for c in cmds)
        assert any(f"cd {code}/loop" in c and "code-hash" in c for c in cmds)
        start = [
            c for c in cmds if "setsid nohup" in c and f"PDRL_CODE_DIR={code} " in c
        ]
        assert len(start) == 1, cmds
        assert (
            f"bash {code}/fleet/remote/run_detached.sh verilogeval-1-abc1234"
            in start[0]
        )
        assert f"ln -sfn {code} ~/pdrl/code/.current." in start[0]
    assert not any("~/pdrl/fleet/remote/run_detached.sh" in c for c in cmds)
    assert not any("cd ~/pdrl/loop" in c for c in cmds)


def test_run_detached_runs_from_the_launch_code_dir(tmp_path):
    """run_detached.sh imports from PDRL_CODE_DIR (cwd, PYTHONPATH, PDRL_REPO) and records the
    repo sha shipped with THAT dir, not the shared ~/pdrl tree box_env.sh points at."""
    env, stub = _stubbed(tmp_path)
    home = tmp_path
    (home / "pdrl" / "loop").mkdir(parents=True)
    code = home / "pdrl" / "code" / "abc1234-x"
    (code / "loop").mkdir(parents=True)
    (code / "repo_env.sh").write_text(
        "export PDRL_REPO_SHA=launchsha PDRL_REPO_DIRTY=0\n"
    )
    (home / "keys.env").write_text("")
    probe = stub / "bin" / "py"
    probe.write_text(
        '#!/bin/bash\nprintf "cwd=%s\\npp=%s\\nrepo=%s\\nsha=%s\\n" "$PWD" "$PYTHONPATH" '
        '"$PDRL_REPO" "$PDRL_REPO_SHA" > "$STUB_DIR/probe"\n'
    )
    (home / "pdrl" / "box_env.sh").write_text(
        f"export PDRL_REPO=$HOME/pdrl PDRL_RUNS_ROOT={tmp_path / 'runs'}\n"
        "export PDRL_REPO_SHA=sharedsha PDRL_KEYS_FILE=$HOME/keys.env\n"
        "export PYTHONPATH=$HOME/pdrl/loop\n"
        f"export PDRL_PY={probe}\n"
    )
    env["PDRL_CODE_DIR"] = str(code)
    p = subprocess.run(
        ["bash", str(FLEET / "remote" / "run_detached.sh"), "r-1-abc1234", "ext:x"],
        capture_output=True,
        text=True,
        env=env,
        cwd=tmp_path,
        timeout=30,
    )
    assert p.returncode == 0, p.stdout + p.stderr
    got = dict(ln.split("=", 1) for ln in (stub / "probe").read_text().splitlines())
    assert Path(got["cwd"]).resolve() == (code / "loop").resolve()
    assert got["pp"] == f"{code}/loop"
    assert got["repo"] == f"{code}" and got["sha"] == "launchsha"


def _follow(env: dict, **knobs) -> subprocess.CompletedProcess:
    env = dict(env, PDRL_FOLLOW_BACKOFF_S="0")
    env.update({f"PDRL_FOLLOW_{k}": str(v) for k, v in knobs.items()})
    return subprocess.run(
        ["bash", str(FLEET / "follow_run.sh"), "pdrl-eda", "verilogeval-1-abc1234"],
        capture_output=True,
        text=True,
        env=env,
        timeout=60,
    )


def _syncs(env: dict) -> list[dict]:
    log = Path(env["PDRL_STORE"]) / "verilogeval-1-abc1234" / "mac_sync.jsonl"
    return [json.loads(ln) for ln in log.read_text().splitlines()]


def test_follow_refollows_after_a_drop_without_replaying_markers(tmp_path):
    env, stub = _stubbed(tmp_path)
    # call 1: one marker, then the stream drops (rc 255); call 2: the rest and the end marker
    (stub / "tail_1.out").write_text("PDRL_STAGE_DONE propose ok\n")
    (stub / "tail_2.out").write_text("PDRL_STAGE_DONE dispose ok\nPDRL_RUN_END done\n")
    (stub / "tail_2.rc").write_text("0")
    p = _follow(env)
    assert p.returncode == 0, p.stderr
    tails = [c for c in _ssh_cmds(stub) if "tail -n +" in c]
    assert len(tails) == 2, tails
    assert "tail -n +1 -F" in tails[0] and "tail -n +2 -F" in tails[1], tails
    after = [s["after"] for s in _syncs(env)]
    assert (
        after.count("PDRL_STAGE_DONE propose ok") == 1
    )  # not re-synced on the re-follow
    assert "PDRL_STAGE_DONE dispose ok" in after and after[-1] == "PDRL_RUN_END done"
    assert "index-append" in (stub / "py.log").read_text()


@pytest.mark.parametrize(
    "knobs,calls",
    [({"MAX_TRIES": 3}, 3), ({"MAX_WALL_S": 0}, 1)],
    ids=["tries", "wall"],
)
def test_follow_gives_up_bounded_and_always_syncs(tmp_path, knobs, calls):
    env, stub = _stubbed(tmp_path)  # every ssh tail fails at once (VM unreachable)
    p = _follow(env, **knobs)
    assert p.returncode == 2, p.stderr
    assert len([c for c in _ssh_cmds(stub) if "tail -n +" in c]) == calls
    assert _syncs(env)[-1]["after"] == "stream lost"
    assert not (stub / "py.log").exists()  # no index entry for an unfinished run
