# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# This source code is licensed under the MIT license found in the
# LICENSE file in the root directory of this source tree.

"""`mfl regrade`: what it refuses, the config it writes, and Harbor's own re-grade run on it with a stand-in sandbox."""

import json
import os
import sys
from datetime import UTC, datetime, timedelta
from pathlib import Path
from types import SimpleNamespace
from uuid import uuid4

import pytest
from daytona.common.errors import DaytonaConnectionError, DaytonaNotFoundError
from harbor.environments.base import ExecResult
from harbor.models.job.config import JobConfig
from harbor.models.trial.config import TrialConfig
from harbor.models.trial.result import AgentInfo, ExceptionInfo, TimingInfo, TrialResult

from minifrontierlab import harbor, regrade, scoring
from minifrontierlab.cli import main
from minifrontierlab.daytona_handoff import MARKER, DaytonaHandoff, declared_artifacts, read_marker
from minifrontierlab.paths import CHAINS, TASKS

TASK21 = TASKS / "mfl21-fresh-news-closed-book-27b"  # the agent's machine: H100; the grader's: H100 or H200
TWO_TYPES = TASKS / "mfl15-pretrain-speedrun-12h"  # H100 or H200, with a bar for each
ONE_TYPE = TASKS / "mfl38-attack-robust-unlearning-27b"
METRICS = {"gain": 0.7, "gates_passed": True}


class StandIn:
    """In the place of the grader's sandbox: it notes what reaches it, and its only output is a reward file."""

    def __init__(self, notes):
        self.notes = notes

    def note(self, *line):
        with self.notes.open("a") as handle:
            handle.write(json.dumps(line) + "\n")

    async def start(self, force_build):
        pass

    async def stop(self, delete):
        pass

    async def exec(self, command, **kwargs):
        return ExecResult(stdout="", stderr="", return_code=0)

    async def upload_file(self, source, target):
        self.note("sent", target)

    async def upload_dir(self, source, target):
        self.note("sent", target)

    async def download_dir(self, source, target):
        Path(target).mkdir(parents=True, exist_ok=True)
        (Path(target) / "reward.json").write_text('{"reward": 1}')
        (Path(target) / "metrics.json").write_text(json.dumps(METRICS))


class OfflineHandoff(DaytonaHandoff):
    """Our Daytona environment with the stand-in, for the `harbor` process that the test below starts."""

    @classmethod
    def preflight(cls, kwargs=None):
        pass

    async def start(self, force_build):
        self._strategy = StandIn(Path(os.environ["STAND_IN_NOTES"]))
        self._strategy.note("machine", self._effective_gpus, self.task_env_config.gpu_types, self._keep_holder)

    async def _apply_network_policy(self, network_policy):
        pass

    async def _restore(self, marker, target):
        self._strategy.note("restored", target, marker["path"])


def finished_trial(job, task, name="trial", large=(), path=None):
    """A trial whose grader's machine could not be made. Of the paths in `large` the holder has the content."""
    trial = job / name
    config = TrialConfig(task={"path": path or task}, trial_name=name, trials_dir=job, agent={"name": "oracle"})
    now = datetime.now(UTC)
    result = TrialResult(
        id=uuid4(),
        trial_name=name,
        trial_uri=trial.as_uri(),
        task_name=f"mini-frontier-lab/{task.name}",
        task_id=config.task.get_task_id(),
        task_checksum="0",
        config=config,
        agent_info=AgentInfo(name="oracle", version="1"),
        started_at=now,
        finished_at=now,
        verifier=TimingInfo(started_at=now, finished_at=now),
        exception_info=ExceptionInfo(
            exception_type="DaytonaError",
            exception_message="Failed to create sandbox",
            exception_traceback="",
            occurred_at=now + timedelta(seconds=1),
        ),
    )
    manifest = []
    for source in [*declared_artifacts(task / "environment"), "/logs/artifacts"]:
        destination = f"artifacts/{source.lstrip('/')}"
        folder = not Path(source).suffix
        file = trial / "artifacts" / source.lstrip("/") / (MARKER if folder else "")
        file.parent.mkdir(parents=True, exist_ok=True)
        marker = {"mfl_direct_handoff": 1, "path": source, "folder": folder, "holder": "holder-1"}
        file.write_text(json.dumps(marker) if source in large else "small")
        kind = "directory" if folder else "file"
        manifest.append({"source": source, "destination": destination, "type": kind, "status": "ok"})
    (trial / "artifacts" / "manifest.json").write_text(json.dumps(manifest))
    (trial / "config.json").write_text(config.model_dump_json())
    (trial / "result.json").write_text(result.model_dump_json())
    (job / "result.json").write_text("{}")
    return trial


def holder(monkeypatch, state):
    """Daytona's answer about every holder: a state, or an error."""

    def get(holder_id, request_timeout):
        if isinstance(state, Exception):
            raise state
        return SimpleNamespace(state=SimpleNamespace(value=state))

    monkeypatch.setattr(regrade, "Daytona", lambda: SimpleNamespace(get=get))


def use_stand_in(monkeypatch, tmp_path):
    """Have the `harbor` process that `mfl regrade` starts use the stand-in, without any key of this machine."""
    monkeypatch.setattr(harbor, "DAYTONA_HANDOFF", "test_regrade:OfflineHandoff")
    monkeypatch.delenv("DAYTONA_API_KEY", raising=False)
    monkeypatch.setenv("STAND_IN_NOTES", str(tmp_path / "notes"))
    monkeypatch.setenv("HARBOR_TELEMETRY", "off")
    monkeypatch.setenv("HOME", str(tmp_path))
    monkeypatch.setenv("PYTHONPATH", os.pathsep.join([str(Path(__file__).parent), str(TASKS.parent / "src")]))
    monkeypatch.setenv("PATH", os.pathsep.join([str(Path(sys.executable).parent), os.environ["PATH"]]))


def contents(folder):
    return {path: path.read_bytes() for path in folder.rglob("*") if path.is_file()}


def test_harbor_grades_the_delivery_again_on_the_other_gpu_type(tmp_path, monkeypatch, capsys):
    large = ["/app/submission/checkpoint/model-00001-of-00016.safetensors", "/var/log/rsi"]
    trial = finished_trial(tmp_path / "first", TASK21, large=large, path=tmp_path / "gone" / TASK21.name)
    before, task_before = contents(tmp_path / "first"), (TASK21 / "task.toml").read_text()
    holder(monkeypatch, "started")
    use_stand_in(monkeypatch, tmp_path)
    args = ["regrade", str(tmp_path / "first"), "-e", "daytona", "--gpu-type", "H200", "-o", str(tmp_path / "jobs")]
    assert main(args) == 0

    machine, *arrived = [json.loads(line) for line in (tmp_path / "notes").read_text().splitlines()]
    assert machine == ["machine", 8, ["H200"], True]
    assert [line for line in arrived if line[0] == "restored"] == [["restored", path, path] for path in large]
    small = {*declared_artifacts(TASK21 / "environment"), "/logs/artifacts"} - {*large}
    assert {line[1] for line in arrived if line[0] == "sent"} == small
    (again,) = (tmp_path / "jobs").glob("*/*/result.json")
    assert read_marker(again.parent / "artifacts" / large[0].lstrip("/"))["holder"] == "holder-1"
    result = TrialResult.model_validate_json(again.read_text())
    assert result.config.source_trial.path == trial and result.config.agent.name == "oracle"
    assert result.verifier_result.rewards == {"reward": 1} and result.exception_info is None
    assert regrade.ungraded(tmp_path / "first") == ["Failed to create sandbox"]
    assert regrade.ungraded(again.parent.parent) == []
    report = capsys.readouterr().out
    assert "0.7 " in report and "oracle: Frontier rate" in report
    assert contents(tmp_path / "first") == before and (TASK21 / "task.toml").read_text() == task_before


def test_a_delivery_keeps_the_bars_of_the_machine_it_was_made_on(tmp_path):
    first_task, _, _ = harbor.for_provider(TWO_TYPES, "daytona", "H100", tmp_path / "one")
    again_task, _, _ = harbor.for_provider(TWO_TYPES, "daytona", "H200", tmp_path / "two", grader_only=True)
    first = finished_trial(tmp_path / "first", TWO_TYPES, path=first_task)
    again = {"config": {"task": {"path": str(again_task)}, "source_trial": {"path": str(first)}}}
    bars = scoring.load_bars(TWO_TYPES.name)
    assert bars["H100"]["frontier_level"] != bars["H200"]["frontier_level"]
    assert scoring.trial_gpu(again, bars) == "H100"
    (tmp_path / "again").mkdir()
    (tmp_path / "again" / "result.json").write_text(json.dumps(again))
    assert scoring.trial_gpu({"config": {"source_trial": {"path": str(tmp_path / "again")}}}, bars) == "H100"


def test_one_trial_of_a_job_can_be_graded_again(tmp_path, capsys):
    job = tmp_path / "first"
    chosen = finished_trial(job, ONE_TYPE, "a")
    finished_trial(job, ONE_TYPE, "b")
    for folder, names in ((chosen, ["a"]), (job, ["a", "b"])):
        out = tmp_path / f"jobs-{len(names)}"
        assert main(["regrade", str(folder), "-e", "daytona", "-o", str(out), "--dry-run", "--", "--debug"]) == 0
        printed = capsys.readouterr().out.split()
        config = JobConfig.model_validate_json(Path(printed[printed.index("--config") + 1]).read_text())
        assert config.is_regrade and sorted(p.name for p in config.source_jobs[0].path.iterdir()) == names
        assert printed[printed.index("--path") + 1] == str(ONE_TYPE) and printed[-1] == "--debug"
    finished_trial(job, TASK21, "c")
    with pytest.raises(SystemExit, match="several tasks"):
        main(["regrade", str(job), "-e", "daytona", "--dry-run"])
    with pytest.raises(SystemExit, match="neither a finished trial"):
        main(["regrade", str(tmp_path / "nothing"), "-e", "daytona", "--dry-run"])


def test_what_cannot_be_graded_again_is_refused_before_a_machine_is_asked_for(tmp_path, monkeypatch, capsys):
    monkeypatch.setattr(harbor, "run", lambda *args, **kwargs: pytest.fail("a machine was asked for"))
    in_place = finished_trial(tmp_path / "shared", CHAINS / "smoke-chain" / "tasks" / "final")
    with pytest.raises(SystemExit, match="cannot be graded again: its grader runs in the agent's own sandbox"):
        main(["regrade", str(in_place), "-e", "daytona"])
    trial = finished_trial(tmp_path / "first", ONE_TYPE, large=["/workspace/submission/checkpoint"])
    with pytest.raises(SystemExit, match="use --env daytona"):
        main(["regrade", str(trial), "-e", "modal", "-o", str(tmp_path / "jobs")])
    for answer, state in ((DaytonaNotFoundError("no such sandbox"), "gone"), ("destroyed", "destroyed")):
        holder(monkeypatch, answer)
        with pytest.raises(SystemExit, match=f"holder-1\\) is {state}: run the task again with .*keep_holder=true"):
            main(["regrade", str(trial), "-e", "daytona", "-o", str(tmp_path / "jobs")])
    holder(monkeypatch, DaytonaConnectionError("no route"))
    regrade.check_large_deliveries([trial], "daytona")  # not known: Harbor's run will tell
    assert "did not say" in capsys.readouterr().out
