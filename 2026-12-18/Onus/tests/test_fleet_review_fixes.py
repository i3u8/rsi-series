"""$0 offline checks for the PR #7716 review fixes (fleet scripts), against stub gcloud, ssh and
rsync on PATH: create_vm.sh with the max-run-duration opt-out under the system bash, a VM whose
setup fails after `instances create` is deleted before the next zone is tried, teardown_sync.sh
fails when a VM is not fully pulled, and api_preflight.sh pulls the record then exits with the
preflight's status. No gcloud, no real ssh."""

from __future__ import annotations

import os
import shutil
import subprocess
from pathlib import Path

import pytest

FLEET = Path(__file__).resolve().parents[1] / "fleet"
# macOS /bin/bash is 3.2, where "${EMPTY[@]}" under set -u is an unbound-variable error
BASH = "/bin/bash" if Path("/bin/bash").exists() else shutil.which("bash")

# gcloud stub: logs each call; FAIL_ON="<subcommand words>@<zone>" makes that call fail
_GCLOUD = r"""#!/bin/bash
args="$*"
printf '%s\n' "$args" >> "$STUB_DIR/gcloud.log"
for f in $FAIL_ON; do
  sub="${f%@*}"; zone="${f#*@}"; sub="${sub//_/ }"
  case "$args" in *"$sub"*"--zone $zone"*) exit 1 ;; esac
done
case "$args" in
  *"instances describe"*) echo 10.0.0.7 ;;
  *"disks describe"*) echo ubuntu-2404 ;;
esac
exit 0
"""
_SSH = r"""#!/bin/bash
cmd="${@: -1}"
case "$cmd" in
  ls*) [ -n "$LS_FAIL" ] && exit 255; echo _oracle_all ;;
  *preflight*) exit "${PREFLIGHT_RC:-0}" ;;
esac
exit 0
"""
_RSYNC = '#!/bin/bash\nprintf \'%s\\n\' "$*" >> "$STUB_DIR/rsync.log"\nexit "${RSYNC_RC:-0}"\n'


def _env(tmp: Path, **extra) -> dict:
    stub = tmp / "stub"
    (stub / "bin").mkdir(parents=True, exist_ok=True)
    for name, text in (("gcloud", _GCLOUD), ("ssh", _SSH), ("rsync", _RSYNC)):
        p = stub / "bin" / name
        p.write_text(text)
        p.chmod(0o755)
    env = {k: v for k, v in os.environ.items() if not k.startswith("PDRL_")}
    env.update(
        HOME=str(tmp),
        PDRL_STORE=str(tmp / "store"),
        STUB_DIR=str(stub),
        PATH=f"{stub / 'bin'}:{env['PATH']}",
        FAIL_ON="",
        PDRL_FLEET_ENV=str(tmp / "no-fleet.env"),
        PDRL_PROJECT="test-project",
        PDRL_ACCOUNT="fleet@test-project.iam.example",
    )
    env.update(extra)
    vms = tmp / "store" / "_fleet_state" / "vms"
    vms.mkdir(parents=True, exist_ok=True)
    (vms / "pdrl-eda.ip").write_text("10.0.0.9\n")
    return env


def _gcloud(tmp: Path) -> list[str]:
    log = tmp / "stub" / "gcloud.log"
    return log.read_text().splitlines() if log.exists() else []


def _run(script: str, args: list[str], env: dict) -> subprocess.CompletedProcess:
    return subprocess.run(
        [BASH, str(FLEET / script), *args],
        capture_output=True,
        text=True,
        env=env,
        timeout=60,
    )


def test_create_vm_with_max_run_duration_off(tmp_path):
    env = _env(tmp_path, PDRL_MAX_RUN_DURATION="")
    p = _run("create_vm.sh", ["pdrl-x", "eda", "n2-standard-8", "us-west1-b"], env)
    assert p.returncode == 0, p.stderr
    create = next(c for c in _gcloud(tmp_path) if "instances create" in c)
    assert "--max-run-duration" not in create
    assert not any("instances delete" in c for c in _gcloud(tmp_path))


def test_create_vm_deletes_its_vm_when_setup_fails(tmp_path):
    env = _env(tmp_path, FAIL_ON="disks_add-labels@us-west1-b")
    p = _run("create_vm.sh", ["pdrl-x", "eda", "n2-standard-8", "us-west1-b"], env)
    assert p.returncode != 0
    calls = _gcloud(tmp_path)
    deletes = [c for c in calls if "instances delete" in c]
    assert len(deletes) == 1 and "pdrl-x --zone us-west1-b" in deletes[0], calls


def test_create_vm_deletes_nothing_when_create_itself_fails(tmp_path):
    env = _env(tmp_path, FAIL_ON="instances_create@us-west1-b")
    p = _run("create_vm.sh", ["pdrl-x", "eda", "n2-standard-8", "us-west1-b"], env)
    assert p.returncode != 0
    assert not any("instances delete" in c for c in _gcloud(tmp_path))


def test_create_fleet_cleans_the_failed_zone_before_the_next(tmp_path):
    env = _env(tmp_path, FAIL_ON="instances_describe_pdrl-eda@us-west1-b")
    p = _run("create_fleet.sh", [], env)
    assert p.returncode == 0, p.stdout + p.stderr
    calls = _gcloud(tmp_path)
    deletes = [c for c in calls if "instances delete" in c]
    assert len(deletes) == 1 and "pdrl-eda --zone us-west1-b" in deletes[0], calls
    assert "CREATED pdrl-eda in us-west1-a" in p.stdout


@pytest.mark.parametrize(
    "knob,rc,marker",
    [
        ({}, 0, None),
        ({"LS_FAIL": "1"}, 1, "NOT_SYNCED"),
        ({"RSYNC_RC": "23"}, 1, "rsync_rc=23"),
    ],
    ids=["synced", "unreachable", "rsync-error"],
)
def test_teardown_sync_fails_when_a_vm_is_not_fully_pulled(tmp_path, knob, rc, marker):
    env = _env(tmp_path, **knob)
    p = _run("teardown_sync.sh", ["pdrl-eda"], env)
    assert p.returncode == rc, p.stdout + p.stderr
    if marker:
        assert marker in p.stdout and "NOT fully synced" in p.stderr


@pytest.mark.parametrize("prc", [0, 1])
def test_api_preflight_pulls_the_record_then_exits_with_its_status(tmp_path, prc):
    env = _env(tmp_path, PREFLIGHT_RC=str(prc))
    p = _run("api_preflight.sh", ["pdrl-eda"], env)
    assert p.returncode == prc, p.stderr
    pulls = (tmp_path / "stub" / "rsync.log").read_text().splitlines()
    assert any(
        "_preflight/" in ln and ln.split()[-1].endswith("/pdrl-eda/") for ln in pulls
    )
