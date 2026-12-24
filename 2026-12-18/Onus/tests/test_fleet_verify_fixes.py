"""Fleet fixes found while preparing the vlm040 functional run ($0, no gcloud, no real ssh).

* verify_eda.sh exits non-zero, with a closing summary of the failed steps, when any step fails
  (it used to print "rc=1" and exit 0, so a broken VM still looked verified);
* the remote cage probes run without model keys (verify runs before push_keys.sh; sourcing the
  missing ~/.pdrl/model_keys.env under set -e killed them with rc=1 before the probe ran);
* create_vm.sh drops a stale known_hosts pin for a reused ephemeral IP;
* provision_vm.sh's first ssh also retries a banner-exchange timeout (slow pd-standard boot).
"""

from __future__ import annotations

import os
import subprocess
from pathlib import Path

import pytest
from test_fleet_scripts import _env, _git_repo

FLEET = Path(__file__).resolve().parents[1] / "fleet"

# ssh stub: logs each remote command; a command matching $FAIL_PAT exits 5; the grade-parallel
# oracle prints its comparison line ($IDENT, default true).
_SSH = r"""#!/bin/bash
cmd="${@: -1}"
printf '%s\0' "$cmd" >> "$STUB_DIR/ssh.log"
case "$cmd" in *"cat >"*) cat > /dev/null ;; esac
if [[ -n "${FAIL_PAT:-}" && "$cmd" == *"$FAIL_PAT"* ]]; then echo "stub failure" >&2; exit 5; fi
case "$cmd" in *grade_parallel*) echo "{\"verdicts_identical\": ${IDENT:-true}}" ;; esac
exit 0
"""


def _verify(tmp: Path, **extra) -> subprocess.CompletedProcess:
    stub = tmp / "stub"
    (stub / "bin").mkdir(parents=True, exist_ok=True)
    for name, text in (("ssh", _SSH), ("rsync", "#!/bin/bash\nexit 0\n")):
        p = stub / "bin" / name
        if not p.exists():  # a test may plant its own stub first
            p.write_text(text)
            p.chmod(0o755)
    env = _env(tmp)
    env.update(
        STUB_DIR=str(stub),
        PATH=f"{stub / 'bin'}:{env['PATH']}",
        PDRL_REPO_LOCAL=str(_git_repo(tmp / "repo")),
        **extra,
    )
    vms = tmp / "store" / "_fleet_state" / "vms"
    vms.mkdir(parents=True)
    (vms / "pdrl-eda.ip").write_text("10.0.0.9\n")
    (vms / "pdrl-eda.json").write_text('{"name":"pdrl-eda","zone":"us-west1-b"}\n')
    return subprocess.run(
        ["bash", str(FLEET / "verify_eda.sh"), "pdrl-eda"],
        capture_output=True, text=True, env=env, timeout=120,
    )


def test_verify_eda_passes_when_every_step_passes(tmp_path):
    p = _verify(tmp_path)
    assert p.returncode == 0, p.stdout + p.stderr
    assert "verify_eda: all steps passed" in p.stdout and "FAILED" not in p.stdout
    assert "PDRL_ORACLE_DIR=" in p.stdout


@pytest.mark.parametrize(
    "knobs, want",
    [
        ({"FAIL_PAT": "cage_tools_probe.sh ext:analogcoder"}, "cage_tools analogcoder rc=5"),
        ({"FAIL_PAT": "remote/cage_check.sh ext:analogcoder"}, "cage_check analogcoder rc=5"),
        ({"FAIL_PAT": "oracle_all.py ext:analogcoder /"}, "oracle analogcoder rc=5"),
        ({"IDENT": "false"}, "grade_parallel analogcoder verdicts_identical=false"),
    ],
)
def test_verify_eda_exits_nonzero_and_names_each_failed_step(tmp_path, knobs, want):
    p = _verify(tmp_path, **knobs)
    assert p.returncode == 1, p.stdout + p.stderr
    last = [ln for ln in p.stdout.splitlines() if ln.startswith("verify_eda: FAILED")]
    assert len(last) == 1 and want in last[0], p.stdout
    assert "all steps passed" not in p.stdout
    # every step still ran (the records of the others are kept) and the oracle hint still prints
    assert "ac_diag rc=0" in p.stdout and "PDRL_ORACLE_DIR=" in p.stdout


def test_verify_eda_counts_a_failed_record_sync(tmp_path):
    stub = tmp_path / "stub" / "bin"
    stub.mkdir(parents=True)
    # rsync fails only for the oracle record pull (the ship_code pushes still succeed)
    (stub / "rsync").write_text('#!/bin/bash\n[[ "$*" == *"work_*"* ]] && exit 23\nexit 0\n')
    (stub / "rsync").chmod(0o755)
    p = _verify(tmp_path)
    assert p.returncode == 1, p.stdout + p.stderr
    assert "sync oracle rc=23" in p.stdout


# ---- run_experiment.sh against stub fleet scripts: a failed verify stops before any launch ----
_FLEET_STUB = '#!/bin/bash\necho "$(basename "$0") $*" >> "$STUB_DIR/calls.log"\n'


def _experiment(tmp: Path, bench: str, verify_body: str, kind: str = "verify",
                extra: tuple[str, ...] = ()) -> tuple[subprocess.CompletedProcess, list[str]]:
    root = tmp / "repo"
    (root / "scripts").mkdir(parents=True)
    (root / "fleet").mkdir()
    (root / "scripts" / "run_experiment.sh").write_text(
        (FLEET.parent / "scripts" / "run_experiment.sh").read_text())
    for name in ("net_fw", "create_vm", "provision_vm", "push_keys", "api_preflight", "launch_run",
                 "follow_run", "teardown_sync", "teardown_all", "teardown_verify"):
        (root / "fleet" / f"{name}.sh").write_text(_FLEET_STUB)
    (root / "fleet" / "verify_eda.sh").write_text(_FLEET_STUB + verify_body)
    (root / "src" / "pdrl_loop" / "configs").mkdir(parents=True)
    (root / "src" / "pdrl_loop" / "configs" / "smoke_v2.json").write_text("{}\n")
    env = {k: v for k, v in os.environ.items() if not k.startswith("PDRL_")}
    env.update(STUB_DIR=str(tmp), TMPDIR=str(tmp))
    args = [bench, kind, *extra]
    p = subprocess.run(["bash", str(root / "scripts" / "run_experiment.sh"), *args],
                       capture_output=True, text=True, env=env, timeout=60)
    calls = (tmp / "calls.log").read_text().splitlines()
    return p, [c.split()[0] for c in calls]


def test_run_experiment_dies_on_a_failed_verify_and_still_tears_down(tmp_path):
    bench, tag = "analogcoder", "verify_eda"
    body = f'echo "cage_check analogcoder rc=1"\necho "{tag}: FAILED 1 step(s): cage_check analogcoder rc=1"\nexit 1\n'
    p, calls = _experiment(tmp_path, bench, body)
    assert p.returncode == 2, p.stdout + p.stderr
    assert f"verify failed on pdrl-{bench}-verify: {tag}: FAILED 1 step(s)" in p.stderr
    assert calls[-3:] == ["teardown_sync.sh", "teardown_all.sh", "teardown_verify.sh"]


def test_run_experiment_names_why_when_verify_dies_before_its_summary(tmp_path):
    body = 'echo "verify_eda: ship_code failed (rc=1); not verifying stale code" >&2\nexit 3\n'
    p, _calls = _experiment(tmp_path, "analogcoder", body)
    assert p.returncode == 2
    assert "verify failed on pdrl-analogcoder-verify: verify_eda: ship_code failed" in p.stderr


def test_a_paid_kind_never_reaches_keys_or_launch_after_a_failed_verify(tmp_path):
    body = 'echo "verify_eda: FAILED 1 step(s): oracle analogcoder rc=1"\nexit 1\n'
    p, calls = _experiment(tmp_path, "analogcoder", body, kind="smoke", extra=("--cap", "1", "--yes-spend"))
    assert p.returncode == 2, p.stdout + p.stderr
    assert not {"push_keys.sh", "api_preflight.sh", "launch_run.sh"} & set(calls)
    assert calls[-1] == "teardown_verify.sh"


def test_run_experiment_passes_through_a_clean_verify(tmp_path):
    p, calls = _experiment(tmp_path, "analogcoder", 'echo "verify_eda: all steps passed"\n')
    assert p.returncode == 0, p.stdout + p.stderr
    assert "verify_eda.sh" in calls and "push_keys.sh" not in calls


def _remote_probe(tmp: Path, script: str, keys: str | None) -> tuple[subprocess.CompletedProcess, str]:
    home = tmp / "home"
    (home / "pdrl" / "loop").mkdir(parents=True)
    out = tmp / "py_env"
    py = tmp / "py"
    py.write_text(f'#!/bin/bash\necho "key=${{ANTHROPIC_API_KEY:-none}}" > {out}\n')
    py.chmod(0o755)
    keyfile = home / ".pdrl" / "model_keys.env"
    if keys is not None:
        keyfile.parent.mkdir(parents=True)
        keyfile.write_text(keys)
    (home / "pdrl" / "box_env.sh").write_text(
        f"export PDRL_PY={py} PDRL_REPO=$HOME/pdrl PDRL_KEYS_FILE={keyfile}\n"
    )
    env = {k: v for k, v in os.environ.items() if k != "ANTHROPIC_API_KEY"}
    env["HOME"] = str(home)
    p = subprocess.run(
        ["bash", str(FLEET / "remote" / script), "ext:analogcoder", str(tmp / "out")],
        capture_output=True, text=True, env=env, timeout=30,
    )
    return p, out.read_text() if out.exists() else ""


@pytest.mark.parametrize("script", ["cage_check.sh", "cage_tools_probe.sh"])
def test_remote_probe_runs_without_keys_and_says_so(tmp_path, script):
    p, seen = _remote_probe(tmp_path, script, None)
    assert p.returncode == 0, p.stderr
    assert "no model keys on this VM" in p.stderr and "skipping the key-injection check" in p.stderr
    assert seen.strip() == "key=none"


@pytest.mark.parametrize("script", ["cage_check.sh", "cage_tools_probe.sh"])
def test_remote_probe_loads_keys_when_present(tmp_path, script):
    p, seen = _remote_probe(tmp_path, script, "export ANTHROPIC_API_KEY=sk-test-not-real\n")
    assert p.returncode == 0, p.stderr
    assert "no model keys" not in p.stderr and seen.strip() == "key=sk-test-not-real"


def test_paid_run_still_requires_keys():
    """run_detached.sh (the paid job) keeps the hard key load: a run without keys must not start."""
    s = (FLEET / "remote" / "run_detached.sh").read_text()
    assert 'set -a; . "$PDRL_KEYS_FILE"; set +a' in s


def test_create_vm_forgets_a_reused_ip_and_first_ssh_retries_timeouts():
    cv = (FLEET / "create_vm.sh").read_text()
    i_ip, i_rm = cv.index('echo "$IP" > "$PDRL_VMS/$NAME.ip"'), cv.index('ssh-keygen -R "$IP" -f "$KNOWN"')
    assert i_ip < i_rm
    pv = (FLEET / "provision_vm.sh").read_text()
    assert "grep -q -E 'Permission denied \\(publickey|timed out'" in pv
