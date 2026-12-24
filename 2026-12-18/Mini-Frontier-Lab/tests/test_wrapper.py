# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# This source code is licensed under the MIT license found in the
# LICENSE file in the root directory of this source tree.

"""The wrapper: the harbor command, the copy for a provider, a chain stage's folder, and the scores."""

import json
import os
import tarfile
import time
from pathlib import Path

import pytest

from minifrontierlab import chain, daytona_handoff, harbor, scoring
from minifrontierlab.catalog import find_task
from minifrontierlab.cli import main
from minifrontierlab.paths import CHAINS, TASKS

TASK4 = TASKS / "mfl04-exact-rl-step-speedrun-9b"


def test_find_task_by_number_name_and_path():
    assert find_task("4") == find_task("#4") == find_task(TASK4.name) == find_task(str(TASK4)) == TASK4
    with pytest.raises(SystemExit):
        find_task("no-such-task")


def test_modal_gets_one_pinned_gpu_type_and_at_most_64_cpus(tmp_path):
    before = (TASK4 / "task.toml").read_text()
    folder, gpu, notes = harbor.for_provider(TASK4, "modal", "H100", tmp_path)
    text = (folder / "task.toml").read_text()
    assert folder != TASK4 and gpu == "H100" and len(notes) == 2
    assert 'gpu_types = ["H100!"]' in text and '"H200"' not in text.split("[environment]")[1]
    assert "cpus = 64" in text and "cpus = 128" not in text
    assert (TASK4 / "task.toml").read_text() == before
    assert not (folder / "solution_frontier").exists() and (folder / "solution").is_dir()


def test_a_task_with_two_gpu_types_needs_a_choice(tmp_path):
    with pytest.raises(SystemExit, match="--gpu-type"):
        harbor.for_provider(TASK4, "daytona", None, tmp_path)
    with pytest.raises(SystemExit, match="no bars"):
        harbor.for_provider(TASKS / "mfl30-math-midtrain-9p7b", "daytona", "H200", tmp_path)


def test_another_solution_folder_runs_in_a_copy(tmp_path):
    task = TASKS / "mfl42-near-lossless-serving-763b"
    folder, _, notes = harbor.for_provider(task, "daytona", "H100", tmp_path, "solution_frontier")
    assert folder != task and notes[-1] == "the oracle agent runs solution_frontier/ in place of solution/"
    names = lambda root: sorted(str(p.relative_to(root)) for p in root.rglob("*"))  # noqa: E731
    assert names(folder / "solution") == names(task / "solution_frontier") != names(task / "solution")
    assert (folder / "solution" / "solve.sh").read_bytes() == (task / "solution_frontier" / "solve.sh").read_bytes()
    assert not (folder / "solution_frontier").exists() and (folder / "tests" / "test.sh").is_file()
    assert (task / "solution" / "submission").is_dir()  # the task folder itself is untouched
    with pytest.raises(SystemExit, match="solution_v9/solve.sh"):
        harbor.for_provider(task, "daytona", "H100", tmp_path, "solution_v9")


def test_run_prints_the_harbor_command(capsys, tmp_path):
    assert (
        main(["run", "smoke-hello", "-e", "daytona", "-a", "oracle", "-o", str(tmp_path), "--dry-run", "--", "--debug"])
        == 0
    )
    printed = capsys.readouterr().out
    assert printed.startswith("harbor run --path ")
    assert f"--env {harbor.DAYTONA_HANDOFF} --agent oracle" in printed and "--ek direct_handoff=true" in printed
    assert printed.strip().endswith("--debug")
    main(["run", "smoke-hello", "-e", "modal", "-a", "oracle", "-o", str(tmp_path), "--dry-run"])
    assert "--env modal --agent oracle" in capsys.readouterr().out


def test_a_chain_stage_gets_the_previous_handoff_as_one_archive(tmp_path):
    handoff = tmp_path / "handoff"
    (handoff / "checkpoint").mkdir(parents=True)
    (handoff / "checkpoint" / "value.txt").write_text("1\n")
    os.symlink("checkpoint", handoff / "latest")
    chain_dir, config = chain.load("smoke-chain")
    assert chain_dir == CHAINS / "smoke-chain" and len(config["stage"]) == 2
    source = chain.task_folder(chain_dir, config["stage"][0]["task"])
    dest = chain.prepare(source, tmp_path / "stage" / source.name, handoff)
    assert "tar -xf /tmp/handoff.tar -C /app/loop/in" in (dest / "environment" / "Dockerfile").read_text()
    with tarfile.open(dest / "environment" / "handoff.tar") as archive:
        members = {m.name: m for m in archive.getmembers()}
    assert members["./checkpoint/value.txt"].isfile() and members["./latest"].issym()
    assert {m.uname for m in members.values()} == {"root"}
    assert "handoff.tar" not in (source / "environment" / "Dockerfile").read_text()


class FakeHarbor:
    """Stands in for `harbor run` and for Daytona: a stage leaves a small hand-off, or, in `large`, a marker."""

    def __init__(self, monkeypatch, large=()):
        self.large, self.commands, self.holders, self.deleted = set(large), {}, set(), []
        monkeypatch.setattr(harbor, "run", self.run)
        monkeypatch.setattr(daytona_handoff, "holder_gone", lambda marker: marker["holder"] not in self.holders)
        monkeypatch.setattr(daytona_handoff, "delete_holder", self.delete)

    def delete(self, marker):
        self.deleted.append(marker["holder"])
        self.holders.discard(marker["holder"])
        return True

    def run(self, cmd, variables=None):
        jobs = Path(cmd[cmd.index("--jobs-dir") + 1])
        name = jobs.parent.name
        self.commands[name] = cmd
        trial = jobs / "job" / "trial"
        out = dict(zip(cmd, cmd[1:], strict=False)).get("--artifact", "/app/loop/out")
        left = trial / f"artifacts{out}"
        left.mkdir(parents=True)
        (trial / "config.json").write_text("{}")
        result = {"agent_execution": {"started_at": "x"}, "verifier_result": {"rewards": {"reward": 1.0}}}
        entry = {"source": out, "destination": f"artifacts{out}", "status": "ok"}
        (trial / "artifacts" / "manifest.json").write_text(json.dumps([entry]))
        if name in self.large:
            marker = {"mfl_direct_handoff": 1, "holder": f"holder-of-{name}", "bytes": 94e9, "until": time.time() + 9e4}
            (left / daytona_handoff.MARKER).write_text(json.dumps(marker))
            self.holders.add(marker["holder"])
        else:
            (left / "value.txt").write_text("1")
        (trial / "result.json").write_text(json.dumps(result))
        return 0

    def options(self, name):
        cmd = self.commands[name]
        return dict(cmd[at + 1].split("=", 1) for at, word in enumerate(cmd) if word == "--ek")


def test_a_large_hand_off_stays_on_daytona_and_the_next_stage_gets_its_marker(tmp_path, monkeypatch, capsys):
    fake = FakeHarbor(monkeypatch, large={"first", "second"})
    run_dir = tmp_path / "run"
    assert main(["chain", "run", "smoke-chain", "-e", "daytona", "-a", "oracle", "--run-dir", str(run_dir)]) == 0
    stages = run_dir / "stages"
    first, second, final = (fake.options(name) for name in ("first", "second", "final"))
    for options in (first, second, final):
        assert options["direct_handoff"] == options["keep_holder"] == "true"
        assert options["handoff_out"] == "/app/loop/out" and options["holder_ttl_min"] == "4320"  # three days
    assert "handoff_marker" not in first and "handoff_into" not in first
    assert second["handoff_into"] == final["handoff_into"] == "/app/loop/in"
    marker = stages / "first" / "handoff" / daytona_handoff.MARKER
    assert second["handoff_marker"] == str(marker) and marker.is_file()
    assert "--disable-verification" in fake.commands["second"] and "--artifact" in fake.commands["second"]
    step = CHAINS / "smoke-chain" / "tasks" / "step" / "environment"
    for stage in ("first", "second"):  # the image is the task's own, from run to run
        built = stages / stage / "task" / "step" / "environment"
        assert [(path.name, path.read_bytes()) for path in built.iterdir()] == [
            (path.name, path.read_bytes()) for path in step.iterdir()
        ]
    assert fake.deleted == ["holder-of-first"]  # the last hand-off before [final], the trained model, stays
    last = [line for line in capsys.readouterr().out.splitlines() if "is in Daytona sandbox" in line]
    assert len(last) == 1 and last[0].startswith(
        "stage second: its hand-off (94.0 GB) is in Daytona sandbox holder-of-"
    )
    assert f"mfl chain fetch {run_dir} second" in last[0]


def test_a_chain_run_can_start_from_a_handoff_that_already_exists(tmp_path, capsys):
    real = tmp_path / "real" / "sft"
    (real / "checkpoint").mkdir(parents=True)
    (real / "checkpoint" / "config.json").write_text("{}")
    run_dir = tmp_path / "run"
    main(["chain", "seed", "full-loop", "--run-dir", str(run_dir), "--handoff", f"sft={real}"])
    state = json.loads((run_dir / "state.json").read_text())["stages"]
    assert state == {"sft": "done", "midtrain": "done", "pretrain": "done"}  # rl, pref and final are still to run
    assert (run_dir / "stages" / "sft" / "handoff" / "checkpoint" / "config.json").is_file()
    assert "stage sft: done" in capsys.readouterr().out
    with pytest.raises(SystemExit, match="not a stage"):
        chain.seed("full-loop", run_dir, {"final": real})
    with pytest.raises(SystemExit, match="not a folder"):
        chain.seed("full-loop", run_dir, {"rl": tmp_path / "missing"})


def test_a_chain_is_a_line_of_stages_and_only_the_final_task_is_graded():
    _, config = chain.load("smoke-chain")
    todo = chain.stages(config)
    assert [(s["name"], s["after"], s["grade"]) for s in todo] == [
        ("first", None, False),
        ("second", "first", False),
        ("final", "second", True),
    ]
    assert todo[2]["agent"] == "nop" and "agent" not in todo[0]
    _, config = chain.load("full-loop")
    assert [s["name"] for s in chain.stages(config)] == ["pretrain", "midtrain", "sft", "rl", "pref", "final"]
    assert chain.stages(config)[-1]["agent"] == "oracle"
    with pytest.raises(SystemExit, match="no key after"):
        chain.stages({"stage": [{"name": "a", "task": "t"}, {"name": "b", "task": "t", "after": "a"}]})
    with pytest.raises(SystemExit, match="two stages are named a"):
        chain.stages({"stage": [{"name": "a", "task": "t"}, {"name": "a", "task": "t"}]})


def test_a_chain_runs_each_stage_once_the_stage_before_it_is_done(tmp_path, monkeypatch):
    ran, failing = [], {"first"}

    def run_stage(stage, chain_dir, run_dir, needed, launch):
        ran.append((stage["name"], needed))
        if stage["name"] in failing:
            return "no hand-off", None
        return "done", ({"reward": 1.0} if stage["grade"] else None)

    monkeypatch.setattr(chain, "run_stage", run_stage)
    assert chain.run_chain("smoke-chain", tmp_path, "daytona", "oracle") == 1
    state = json.loads((tmp_path / "state.json").read_text())
    assert ran == [("first", True)] and state["stages"]["first"] == "no hand-off"
    assert all(state["stages"][name].startswith("not run") for name in ("second", "final"))

    ran.clear()
    failing.clear()
    assert chain.run_chain("smoke-chain", tmp_path, "daytona", "oracle") == 0
    state = json.loads((tmp_path / "state.json").read_text())
    assert ran == [("first", True), ("second", True), ("final", False)]
    assert set(state["stages"].values()) == {"done"} and set(state["rewards"]) == {"final"}
    assert "stage final: done, {'reward': 1.0}" in chain.status(tmp_path)

    ran.clear()
    assert chain.run_chain("smoke-chain", tmp_path, "daytona", "oracle") == 0 and ran == []


def test_frontier_score():
    assert scoring.frontier_score(30879, 30879, 563300) == 0.0
    assert scoring.frontier_score(600000, 30879, 563300) == 1.0
    assert scoring.frontier_score(297089.5, 30879, 563300) == pytest.approx(0.5)
    assert scoring.frontier_score(2.46, 2.60, 2.32) == pytest.approx(0.5)  # lower is better
    assert scoring.frontier_score(2.70, 2.60, 2.32) == 0.0


def write_trial(jobs, name, task, reward, score, gates_passed=True):
    trial = jobs / "job" / name
    (trial / "verifier").mkdir(parents=True)
    (jobs / "job" / "result.json").write_text("{}")
    (trial / "config.json").write_text("{}")
    rewards = None if reward is None else {"reward": reward, "score": score}
    (trial / "result.json").write_text(
        json.dumps(
            {
                "task_name": f"mini-frontier-lab/{task}",
                "verifier_result": {"rewards": rewards} if rewards else None,
                "config": {"task": {"path": str(TASKS / task)}, "agent": {"name": "claude-code", "model_name": "m"}},
            }
        )
    )
    (trial / "verifier" / "metrics.json").write_text(json.dumps({"score": score, "gates_passed": gates_passed}))


def test_the_rate_bar_is_the_level_minus_one_sd():
    assert scoring.rate_bar({"frontier_level": 0.7149, "sd": 0.011}, "higher") == 0.7039  # not 0.7039000000000001
    assert scoring.rate_bar({"frontier_level": 0.0547, "sd": 0.00017}, "higher") == 0.05453
    assert scoring.rate_bar({"frontier_level": 2.299, "sd": 0.0011}, "lower") == 2.3001  # plus, when lower is better
    assert scoring.rate_bar({"frontier_level": 78.0, "sd": 0.0}, "higher") == 78.0
    assert scoring.at_or_beyond(0.7039, 0.7039, "higher") and not scoring.at_or_beyond(2.31, 2.3001, "lower")


def test_score_reads_job_folders(tmp_path):
    task = "mfl30-math-midtrain-9p7b"  # one GPU type: start 0.0425, level 0.4528, SD 0.0037: the bar is 0.4491
    write_trial(tmp_path, "a", task, 1.0, 0.46)
    write_trial(tmp_path, "b", task, 0.0, 0.2458)
    write_trial(tmp_path, "c", task, 0.0, 0.46, gates_passed=False)
    write_trial(tmp_path, "d", task, None, None)
    write_trial(tmp_path, "e", task, 1.0, 0.33)  # graded when the grader's bar was lower (0.3258)
    write_trial(tmp_path, "f", task, 1.0, 0.4491)  # exactly at the bar
    write_trial(tmp_path, "g", task, 0.0, 0.46)  # beyond the bar, refused: a condition failed
    rows = {row["trial"]: row for row in scoring.read_jobs([tmp_path])}
    assert rows["a"]["reached"] and rows["a"]["frontier_score"] == 1.0 and rows["a"]["gpu"] == "H100"
    assert rows["a"]["rate_bar"] == 0.4491 and rows["a"]["level"] == 0.4528 and rows["a"]["sd"] == 0.0037
    assert not rows["b"]["reached"] and rows["b"]["frontier_score"] == pytest.approx(0.5, abs=1e-3)
    assert not rows["c"]["reached"] and rows["c"]["frontier_score"] == 0.0 and rows["d"]["reward"] is None
    assert not rows["e"]["reached"] and rows["f"]["reached"] and rows["f"]["frontier_score"] == 1.0
    assert not rows["g"]["reached"] and "a condition failed" in rows["g"]["note"]
    (line,) = scoring.summarize(list(rows.values()))
    assert line["frontier_rate"] == pytest.approx(2 / 6) and line["ungraded"] == 1
    report = scoring.report([tmp_path])
    assert "Frontier rate 33.3%" in report and "rate bar" in report and "0.4491" in report


def test_score_takes_the_number_the_bars_file_names(tmp_path):
    trial = tmp_path / "job" / "a"
    trial.mkdir(parents=True)
    (tmp_path / "job" / "result.json").write_text("{}")
    (trial / "config.json").write_text("{}")
    task = "mfl33-wins-that-survive-40x"  # its grader reports production_gain; start 1.0, bar 1.286
    result = {
        "task_name": f"mini-frontier-lab/{task}",
        "verifier_result": {"rewards": {"reward": 1, "production_gain": 1.58}},
        "config": {"task": {"path": str(tmp_path / "copy" / task)}, "agent": {"name": "oracle"}},
    }
    (trial / "result.json").write_text(json.dumps(result))
    (tmp_path / "copy" / task).mkdir(parents=True)
    (tmp_path / "copy" / task / "task.toml").write_text('[environment]\ngpu_types = ["H100"]\n')
    (row,) = scoring.read_jobs([tmp_path])
    assert row["score"] == 1.58 and row["frontier_score"] == 1.0 and row["gpu"] == "H100"
    result["verifier_result"]["rewards"] = {"reward": 0}  # graded, not admitted: no score
    (trial / "result.json").write_text(json.dumps(result))
    (row,) = scoring.read_jobs([tmp_path])
    assert row["score"] is None and row["frontier_score"] == 0.0
