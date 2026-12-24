# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# This source code is licensed under the MIT license found in the
# LICENSE file in the root directory of this source tree.

"""The direct hand-over: which artifacts it takes, its markers, the holder, and a chain stage's way from one sandbox to
the next. The sandboxes are folders on this machine, in which the real commands and the real hand-over tool run."""

import asyncio
import json
import logging
import os
import shutil
import socket
import subprocess
import sys
from types import SimpleNamespace

import pytest
from daytona.common.errors import DaytonaConnectionError, DaytonaError, DaytonaNotFoundError
from harbor.models.task.config import EnvironmentConfig, HealthcheckConfig, NetworkPolicy
from harbor.models.trial.paths import TrialPaths

from minifrontierlab import daytona_handoff as handoff
from minifrontierlab.paths import TASKS


def test_a_task_with_a_separate_grader_declares_what_is_handed_over(tmp_path):
    declared = handoff.declared_artifacts(TASKS / "mfl38-attack-robust-unlearning-27b" / "environment")
    assert declared["/workspace/submission/checkpoint"] == []
    assert "*.safetensors" in declared["/workspace/submission/recipe"]
    task = tmp_path / "task"
    (task / "environment").mkdir(parents=True)
    (task / "task.toml").write_text('artifacts = ["/app/out"]\n[verifier]\ntimeout_sec = 60.0\n')
    assert handoff.declared_artifacts(task / "environment") == {}  # graded in the agent's own sandbox
    assert handoff.declared_artifacts(tmp_path / "nothing" / "environment") == {}


def test_the_options_are_harbors_plus_ours():
    options = handoff.DaytonaHandoff.parse_options(
        {"direct_handoff": True, "direct_min_mb": 100, "holder_target": "us", "labels": {"project": "mfl"}}
    )
    assert options.direct_handoff and options.direct_min_mb == 100 and options.holder_target == "us"
    assert handoff.DaytonaHandoff.parse_options({}).direct_handoff is False
    assert handoff.DaytonaHandoff.parse_options({}).keep_holder is False
    assert handoff.DaytonaHandoff.parse_options({"keep_holder": "true"}).keep_holder is True
    assert handoff.DaytonaHandoff.parse_options({}).holder_ttl_min == 24 * 60  # a chain asks for more
    assert handoff.TOOL.is_file()


def waiting(patience_sec):
    environment = object.__new__(handoff.DaytonaHandoff)  # only what _wait_out reads
    environment._patience_sec = patience_sec
    environment.logger = logging.getLogger("test")
    return environment


def test_a_lost_connection_is_asked_again_and_a_lost_sandbox_is_not(monkeypatch):
    monkeypatch.setattr(handoff, "ASK_AGAIN_SEC", 0)
    calls = []

    async def twice_lost():
        calls.append(1)
        if len(calls) < 3:
            raise DaytonaConnectionError("Failed to get session command: certificate verify failed")
        return "running"

    assert asyncio.run(waiting(60)._wait_out(twice_lost, "a command's state")) == "running"
    assert len(calls) == 3

    async def gone():
        raise DaytonaNotFoundError("sandbox not found")

    with pytest.raises(DaytonaNotFoundError):
        asyncio.run(waiting(60)._wait_out(gone, "a command's state"))

    async def never_back():
        raise DaytonaConnectionError("no route")

    with pytest.raises(DaytonaConnectionError):  # the sandbox's own limit has passed
        asyncio.run(waiting(0)._wait_out(never_back, "a command's state"))


def creating(monkeypatch, failures):
    """An environment whose sandbox creation fails with the given errors, one per try, before it works."""
    tries, pauses = [], []

    async def create(self, params, daytona=None):
        tries.append(1)
        if len(tries) <= len(failures):
            raise failures[len(tries) - 1]

    async def pause(seconds):
        pauses.append(seconds)

    monkeypatch.setattr(handoff.DaytonaEnvironment, "_create_sandbox", create)
    monkeypatch.setattr(handoff.asyncio, "sleep", pause)
    environment = object.__new__(handoff.DaytonaHandoff)  # only what _create_sandbox reads
    environment._holder_target = None
    environment.task_env_config = SimpleNamespace(gpus=8)
    environment.logger = logging.getLogger("test")
    return environment, tries, pauses


def test_a_creation_that_fails_on_daytonas_side_is_asked_for_again(monkeypatch):
    server_error = DaytonaError("Failed to create sandbox: An unexpected error occurred")
    no_machine = RuntimeError("Sandbox build failed for environment 'x': BUILD_FAILED: Image processing cancelled")
    environment, tries, pauses = creating(monkeypatch, [server_error, no_machine])
    asyncio.run(environment._create_sandbox(SimpleNamespace(target=None)))
    assert len(tries) == 3 and pauses == [handoff.CREATE_PAUSE_SEC] * 2

    broken = RuntimeError("Sandbox build failed for environment 'x': BUILD_FAILED: exit code 1 in RUN pip install")
    environment, tries, pauses = creating(monkeypatch, [broken])
    with pytest.raises(RuntimeError, match="pip install"):  # the task's own build failure: not tried again
        asyncio.run(environment._create_sandbox(SimpleNamespace(target=None)))
    assert len(tries) == 1 and pauses == []

    environment, tries, pauses = creating(monkeypatch, [server_error] * 500)
    now = [5000.0]  # the first try has uploaded an image's files for an hour and a half: that does not count
    monkeypatch.setattr(handoff.time, "monotonic", lambda: now[0])

    async def pause(seconds):
        now[0] += seconds

    monkeypatch.setattr(handoff.asyncio, "sleep", pause)
    with pytest.raises(DaytonaError):  # Daytona stayed down past the limit
        asyncio.run(environment._create_sandbox(SimpleNamespace(target=None)))
    assert now[0] - 5000.0 == handoff.CREATE_PATIENCE_SEC - handoff.CREATE_PATIENCE_SEC % handoff.CREATE_PAUSE_SEC


class LocalSandbox:
    """A sandbox that is a folder on this machine: commands run here, with its own paths and ports put in."""

    def __init__(self, root, name):
        self.root, self.id, self.state, self.labels = root, name, "started", {}
        self.fs = self.process = self
        self.network, self.commands, self.expired = [], [], []
        while True:  # three ports in a row that nothing uses: a sandbox serves its archives on PORT, PORT + 1, ...
            with socket.socket() as free:
                free.bind(("127.0.0.1", 0))
                self.port = free.getsockname()[1]
            try:
                for number in range(1, 3):
                    with socket.socket() as next_one:
                        next_one.bind(("0.0.0.0", self.port + number))
                break
            except OSError:
                continue
        (root / "bin").mkdir(parents=True)
        self.tool("python3", f'exec {sys.executable} "$@"')
        self.tool("sleep", "exec /bin/sleep 0.5")
        if shutil.which("setsid") is None:
            self.tool("setsid", 'exec "$@"')
        if "GNU" not in subprocess.run(["tar", "--version"], capture_output=True, text=True).stdout:
            drop = "--ignore-failed-read | --no-wildcards | --anchored"  # no difference for the files of these tests
            loop = f'for a; do shift; case "$a" in {drop}) ;; *) set -- "$@" "$a" ;; esac; done'
            self.tool("tar", f'{loop}; COPYFILE_DISABLE=1 exec /usr/bin/tar "$@"')

    def tool(self, name, script):
        path = self.root / "bin" / name
        path.write_text(f"#!/bin/sh\n{script}\n")
        path.chmod(0o755)

    def here(self, text):
        for number in range(3):
            text = text.replace(str(handoff.PORT + number), str(self.port + number))
        return text.replace(handoff.WORK, f"{self.root}/mfl").replace("/data/", f"{self.root}/data/")

    async def exec(self, command, timeout=None):
        self.commands.append(command)
        path = f"{self.root}/bin:{os.environ['PATH']}"
        ran = await asyncio.create_subprocess_exec(
            "sh", "-c", self.here(command), stdout=subprocess.PIPE, env={**os.environ, "PATH": path}
        )
        out = (await ran.communicate())[0].decode()
        return SimpleNamespace(result=out, exit_code=ran.returncode)

    async def upload_file(self, data, path):
        with open(self.here(path), "wb") as file:
            file.write(data)

    async def create_signed_preview_url(self, port, expires_in_seconds):
        return SimpleNamespace(
            url=f"http://127.0.0.1:{self.port + port - handoff.PORT}", token=f"t{len(self.commands)}"
        )

    async def expire_signed_preview_url(self, port, token):
        self.expired.append(token)

    async def update_network_settings(self, **settings):
        self.network.append(settings)


class LocalDaytona:
    """Daytona's client, for holders that are folders on this machine."""

    def __init__(self, root):
        self.root, self.made, self.asked_for, self.failures = root, {}, [], []

    async def create(self, params, timeout):
        self.asked_for.append(params)
        name = f"holder-{len(self.asked_for) - 1}"
        sandbox = LocalSandbox(self.root / name, name)
        sandbox.labels = params.labels
        (sandbox.root / "data").mkdir()
        self.made[sandbox.id] = sandbox

        async def delete():
            del self.made[sandbox.id]

        sandbox.delete = delete
        if self.failures:
            raise self.failures.pop(0)  # the sandbox is there all the same
        return sandbox

    async def list(self, query):
        for sandbox in [one for one in self.made.values() if query.labels.items() <= one.labels.items()]:
            yield sandbox

    async def get(self, name):
        if name not in self.made:
            raise DaytonaNotFoundError("sandbox not found")
        return self.made[name]

    async def delete(self, sandbox):
        await sandbox.delete()

    async def close(self):
        pass

    async def __aenter__(self):
        return self

    async def __aexit__(self, *error):
        pass


@pytest.fixture
def daytona(tmp_path, monkeypatch):
    client = LocalDaytona(tmp_path / "daytona")
    monkeypatch.setattr(handoff, "AsyncDaytona", lambda config=None: client)
    pause = asyncio.sleep
    # Waits are cut short. The one for a file server that does not answer yet keeps a second: on a busy machine, such
    # as GitHub's, two servers that start together can take longer than the short waits allow.
    short = {handoff.SERVER_WAIT_SEC: 1.0}
    monkeypatch.setattr(handoff.asyncio, "sleep", lambda seconds: pause(short.get(seconds, min(seconds, 0.2))))
    monkeypatch.setattr(handoff, "SHORT_CALL_TRIES", 3)
    yield client
    subprocess.run(["pkill", "-f", str(tmp_path)], capture_output=True)  # the file servers of this test's sandboxes


def stage_environment(folder, network="public", healthcheck=None, **options):
    """Our environment as Harbor makes it, with a sandbox that runs on this machine."""
    (folder / "environment").mkdir(parents=True)
    (folder / "environment" / "Dockerfile").write_text("FROM scratch\n")
    paths = TrialPaths(folder / "trial")
    paths.mkdir()
    environment = handoff.DaytonaHandoff(
        environment_dir=folder / "environment",
        environment_name=folder.name,
        session_id=folder.name,
        trial_paths=paths,
        task_env_config=EnvironmentConfig(healthcheck=healthcheck),
        network_policy=NetworkPolicy(network_mode=network),
        **options,
    )
    environment._sandbox = LocalSandbox(folder / "sandbox", folder.name)
    return environment


def leave_handoff(folder):
    """A hand-off as a stage leaves it: weights, a program, a link to a folder, and an empty folder."""
    (folder / "checkpoint" / "step-2").mkdir(parents=True)
    (folder / "checkpoint" / "step-2" / "model.bin").write_bytes(os.urandom(300000))
    os.link(folder / "checkpoint" / "step-2" / "model.bin", folder / "checkpoint" / "same.bin")
    (folder / "run.sh").write_text("#!/bin/sh\n")
    (folder / "run.sh").chmod(0o755)
    (folder / "extra").mkdir()
    os.symlink("checkpoint/step-2", folder / "latest")


def check_handoff(left, got):
    names = lambda root: sorted(str(path.relative_to(root)) for path in root.rglob("*"))  # noqa: E731
    assert names(got) == names(left)
    for name in ("checkpoint/step-2/model.bin", "checkpoint/same.bin"):
        assert (got / name).read_bytes() == (left / name).read_bytes()
    assert os.readlink(got / "latest") == "checkpoint/step-2" and (got / "latest" / "model.bin").is_file()
    assert os.access(got / "run.sh", os.X_OK) and not os.access(got / "checkpoint" / "same.bin", os.X_OK)


def to_holder(tmp_path, **options):
    """Run the end of a stage: its hand-off goes to a holder. The folder it left, and its marker on the launcher."""
    out = tmp_path / "app" / "loop" / "out"
    leave_handoff(out)
    environment = stage_environment(
        tmp_path / "stage", direct_handoff=True, direct_min_mb=0, handoff_out=str(out), keep_holder=True, **options
    )
    asyncio.run(environment.download_dir(str(out), tmp_path / "collected"))
    return out, tmp_path / "collected" / handoff.MARKER


def test_the_input_is_there_when_the_set_up_check_runs(tmp_path, daytona, monkeypatch):
    out, marker_path = to_holder(tmp_path)
    into, checks = tmp_path / "in", []

    async def check(self, healthcheck=None):
        checks.append((self.task_env_config.healthcheck.command, (into / "run.sh").is_file()))

    monkeypatch.setattr(handoff.DaytonaEnvironment, "run_healthcheck", check)
    options = {"handoff_marker": str(marker_path), "handoff_into": str(into)}
    stage = stage_environment(tmp_path / "next", healthcheck=HealthcheckConfig(command="stage_setup.sh"), **options)
    asyncio.run(stage.run_healthcheck())
    assert checks == [("stage_setup.sh", True)]


def test_a_grader_gets_the_delivery_and_its_holder_goes_once_that_is_graded(tmp_path, daytona, caplog):
    out, marker_path = to_holder(tmp_path)
    left = tmp_path / "left"
    shutil.copytree(out, left, symlinks=True)
    for number, (keep, graded) in enumerate([(True, True), (False, False), (False, True)]):  # a chain, broken, usual
        shutil.rmtree(out)
        grader = stage_environment(tmp_path / f"grader-{number}", "no-network", handoff_out=str(out), keep_holder=keep)
        asyncio.run(grader.upload_dir(marker_path.parent, str(out)))
        check_handoff(left, out)
        assert not os.access(out / "checkpoint" / "same.bin", os.W_OK) or os.getuid() == 0
        assert [one["network_block_all"] for one in grader._sandbox.network] == [False, True]
        subprocess.run(["chmod", "-R", "u+w", str(out)], check=True)
        asyncio.run(grader.stop(delete=False))
        assert list(daytona.made) == ["holder-0"]  # a sandbox that is kept keeps its holder
        grader._holder_client, grader._sandbox = daytona, None
        if graded:
            grader.trial_paths.reward_text_path.write_text("0")
        caplog.clear()
        asyncio.run(grader.stop(delete=True))
        assert list(daytona.made) == (["holder-0"] if keep or not graded else [])
        assert (f"mfl regrade {grader.trial_paths.trial_dir}" in caplog.text) == (not graded)


def test_a_small_or_empty_hand_off_goes_harbors_way_and_no_agent_writes_a_marker(tmp_path, daytona, monkeypatch):
    out = tmp_path / "out"
    leave_handoff(out)
    (out / handoff.MARKER).write_text(json.dumps({"mfl_direct_handoff": 1, "holder": "another sandbox"}))

    async def harbors_way(self, source, target):
        shutil.copytree(source, target, symlinks=True, dirs_exist_ok=True)

    monkeypatch.setattr(handoff.DaytonaEnvironment, "download_dir", harbors_way)
    small = stage_environment(tmp_path / "small", direct_handoff=True, handoff_out=str(out))  # under 500 MB
    asyncio.run(small.download_dir(str(out), tmp_path / "collected"))
    assert not (tmp_path / "collected" / handoff.MARKER).exists()
    (out / handoff.MARKER).unlink()
    check_handoff(out, tmp_path / "collected")
    (tmp_path / "nothing" / "checkpoint").mkdir(parents=True)
    empty = stage_environment(
        tmp_path / "empty", direct_handoff=True, direct_min_mb=0, handoff_out=str(tmp_path / "nothing")
    )
    asyncio.run(empty.download_dir(str(tmp_path / "nothing"), tmp_path / "collected-nothing"))
    assert daytona.made == {} and [p.name for p in (tmp_path / "collected-nothing").iterdir()] == ["checkpoint"]
