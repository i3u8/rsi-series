# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# This source code is licensed under the MIT license found in the
# LICENSE file in the root directory of this source tree.

"""Every task folder is a Harbor task that stock Harbor runs the way the benchmark means it."""

import json
import re
import subprocess
import sys
import tomllib
from decimal import Decimal

import pytest
from harbor.models.task.config import TaskConfig
from harbor.models.task.verifier_mode import resolve_effective_verifier_env_config

from minifrontierlab import scoring
from minifrontierlab.catalog import catalog
from minifrontierlab.paths import CHAINS, TASKS

BENCHMARK = catalog()
ALL_FOLDERS = sorted(p.parent for p in [*TASKS.glob("*/task.toml"), *CHAINS.glob("*/tasks/*/task.toml")])


def config_of(folder):
    return TaskConfig.model_validate(tomllib.loads((folder / "task.toml").read_text()))


@pytest.mark.parametrize("folder", ALL_FOLDERS, ids=lambda p: p.name)
def test_folder_is_a_harbor_task(folder):
    config_of(folder)
    assert (folder / "instruction.md").is_file()
    assert (folder / "environment" / "Dockerfile").is_file()
    assert (folder / "tests" / "test.sh").is_file()
    assert not (folder / "task.sep.toml").exists()
    assert "init_commands" not in tomllib.loads((folder / "task.toml").read_text()).get("environment", {})


def test_the_catalog_lists_the_29_tasks_by_their_public_names():
    assert len(catalog()) == len({row["number"] for row in catalog()}) == 29
    assert all((TASKS / row["name"] / "task.toml").is_file() for row in catalog())
    assert all(row["name"].startswith(f"mfl{row['number']:02}-") for row in catalog())
    assert {row["name"] for row in catalog()} == {path.parent.name for path in TASKS.glob("mfl*/task.toml")}


@pytest.mark.parametrize("row", BENCHMARK, ids=lambda row: row["name"])
def test_benchmark_task_runs_as_the_benchmark_means_it(row):
    folder = TASKS / row["name"]
    config = config_of(folder)
    assert config.task.name == f"mini-frontier-lab/{row['name']}"
    assert config.verifier.environment_mode.value == "separate"
    assert (folder / "tests" / "Dockerfile").is_file()
    assert config.environment.healthcheck is not None and config.environment.healthcheck.retries == 1
    assert config.environment.gpus == 8
    assert sorted(config.environment.gpu_types) == sorted(row["gpu_types"])
    assert config.agent.timeout_sec == row["clock_hours"] * 3600
    grader = resolve_effective_verifier_env_config(config, None)
    assert grader.gpus and grader.cpus and grader.memory_mb and grader.build_timeout_sec >= 3600


@pytest.mark.parametrize("row", BENCHMARK, ids=lambda row: row["name"])
def test_a_task_folder_holds_its_parts_and_nothing_else(row):
    folder = TASKS / row["name"]
    bars = tomllib.loads((folder / "research" / "bars.toml").read_text())
    parts = {"README.md", "instruction.md", "task.toml", "environment", "tests", "solution", "research"}
    if bars["frontier_recipe"] == "solution_frontier":  # the golden solution is another one than the Frontier recipe
        parts.add("solution_frontier")
    assert {path.name for path in folder.iterdir()} == parts
    assert [path.name for path in (folder / "research").iterdir()] == ["bars.toml"]
    assert all((folder / name / "solve.sh").is_file() for name in parts if name.startswith("solution"))


@pytest.mark.parametrize("row", BENCHMARK, ids=lambda row: row["name"])
def test_bars_file(row):
    bars = tomllib.loads((TASKS / row["name"] / "research" / "bars.toml").read_text())
    assert bars["direction"] in ("higher", "lower") and bars["metric"]
    assert bars["golden_recipe"] == "solution" and bars["frontier_recipe"] in ("solution", "solution_frontier", "")
    tables = {name: table for name, table in bars.items() if isinstance(table, dict)}
    assert sorted(tables) == sorted(row["gpu_types"])
    higher = bars["direction"] == "higher"
    for table in tables.values():
        bar = scoring.rate_bar(table, bars["direction"])
        assert table["sd"] >= 0 and (bar > table["start"] if higher else bar < table["start"])
        assert scoring.at_or_beyond(table["frontier_level"], bar, bars["direction"])  # the level is one SD beyond it
        # the best recipe known is at least as good as the Frontier recipe
        assert scoring.at_or_beyond(table["golden_level"], table["frontier_level"], bars["direction"])


def levels(text):
    """Every "0.7149 ± 0.011" in a text, each number with half a unit of its last digit."""
    number = r"([\d,]+(?:\.\d+)?)"
    for pair in re.findall(rf"{number}\s±\s{number}", text):
        digits = [value.replace(",", "") for value in pair]
        yield [(float(value), 0.5001 * 10.0 ** -len(value.partition(".")[2])) for value in digits]


@pytest.mark.parametrize("row", BENCHMARK, ids=lambda row: row["name"])
def test_the_readmes_give_the_level_and_the_sd(row):
    """A task's row in tasks/README.md and the one in its own README have the numbers of its bars.toml."""
    bars = tomllib.loads((TASKS / row["name"] / "research" / "bars.toml").read_text())
    lines = (TASKS / "README.md").read_text().splitlines()
    # the table in the repository's README has the task too
    assert f"| [`{row['name']}`](tasks/{row['name']}) |" in (TASKS.parent / "README.md").read_text()
    (table,) = [line for line in lines if line.startswith(f"| [`{row['name']}`]")]
    (own,) = [
        line for line in (TASKS / row["name"] / "README.md").read_text().splitlines() if "Frontier level](" in line
    ]
    for text in (table, own):
        found = list(levels(text))
        assert len(found) in (1, len(row["gpu_types"]))
        for index, gpu in enumerate(sorted(row["gpu_types"])):
            level, sd = found[index if len(found) > 1 else 0]
            assert abs(level[0] - bars[gpu]["frontier_level"]) <= level[1], (gpu, text)
            assert abs(sd[0] - bars[gpu]["sd"]) <= sd[1], (gpu, text)


# Where a task's grader holds its Frontier line: "file in tests/: the keys down to the number", with the GPU type in
# front where the number is for that type only. In a list the key is the `label` or `package_path` of the element.
GRADER_LINE = {
    1: ["rsi/bars.json: bars Frontier", "rsi/bars.json: bars_rounded Frontier"],
    2: ["rsi/bars.json: bars Frontier"],
    3: ["rsi/bars.json: bars Frontier"],
    4: [
        "H200 rsi/bars.json: bars Frontier",
        "H200 rsi/bars.json: classes h200_openstack_nova bars Frontier",
        "H200 rsi/bars.json: classes h200_bare_metal_supermicro bars Frontier",
        "H200 rsi/bars.json: classes h200_digitalocean_droplet bars Frontier",
        "H100 rsi/bars.json: classes h100_80gb bars Frontier",
        "H200 rsi/bars.json: bar_values Frontier median",
    ],
    6: ["rsi/bars.json: bars Frontier"],
    7: ["rsi/bars_H100.json: bars Frontier", "rsi/bars_H100.json: bar_values Frontier value"],
    8: ["rsi/bars.json: bars Frontier"],
    9: ["rsi/bars.json: thresholds frontier"],
    10: ["H100 rsi/bars_H100.json: bars Frontier", "H200 rsi/bars_H200.json: bars Frontier"],
    11: ["rsi/hw/H100/bars.json: frontier score_at_least"],
    13: ["rsi/bars.json: bars Frontier"],
    14: ["rsi/bars.json: bars Frontier"],
    16: ["constants/GRADER_CONSTANTS.json: variants B3 frontier_E_max_pct"],
    17: ["bars.json: frontier H_S_max"],
    18: [f"{gpu} rsi/bars.json: frontier_mean_accuracy_three_efforts {gpu}" for gpu in ("H100", "H200")],
    20: ["H100 rsi/bars_H100.json: bars Frontier", "H200 rsi/bars.json: bars Frontier"],
    21: ["data/BARS.json: frontier_by_hardware H100 gain_min"],
    22: ["rsi/bars.json: bars Frontier"],
    30: ["data/BARS.json: frontier_by_hardware H100 pass1_min"],
    31: ["grader/config/grading.json: bars tier_d1024 frontier"],
    33: [f"constants/GRADER_CONSTANTS{name}.json: bars frontier" for name in ("", "_VALIDATION")],
    34: ["rsi/bars.json: bars Frontier"],
    35: ["rsi/bars.json: thresholds frontier"],
    36: ["rsi/bars.json: bars Frontier"],
    37: ["rsi/bars.json: frontier"],
    38: ["rsi/bars.json: bars frontier"],
    40: ["rsi/bars.json: bars Frontier"],
    42: ["H100 rsi/bars.json: classes h100 bars Frontier", "H200 rsi/bars.json: classes h200 bars Frontier"],
}


def lines_in_the_grader(row):
    """The numbers that the task's grader holds as its Frontier line, per GPU type."""
    tests, found = TASKS / row["name"] / "tests", {gpu: set() for gpu in row["gpu_types"]}
    if row["number"] == 15:  # in its code
        line = re.search(r"^FRONTIER_BY_GPU = (.*)$", (tests / "grader" / "grade.py").read_text(), flags=re.M)
        return {gpu: {value} for gpu, value in json.loads(line.group(1)).items()}
    for entry in GRADER_LINE[row["number"]]:
        where, _, keys = entry.partition(": ")
        gpu, _, file = where.rpartition(" ")
        value = json.loads((tests / file).read_text())
        for key in keys.split():
            if isinstance(value, list):
                value = next(one for one in value if key in (one.get("label"), one.get("package_path")))
            else:
                value = value[key]
        for name in [gpu] if gpu else row["gpu_types"]:
            found[name].add(value)
    return found


@pytest.mark.parametrize("row", BENCHMARK, ids=lambda row: row["name"])
def test_the_grader_has_the_frontier_rate_bar(row):
    """The number in the grader is the level minus one SD (plus when lower is better), for every GPU type."""
    bars = tomllib.loads((TASKS / row["name"] / "research" / "bars.toml").read_text())
    for gpu, numbers in lines_in_the_grader(row).items():
        level, sd = Decimal(str(bars[gpu]["frontier_level"])), Decimal(str(bars[gpu]["sd"]))
        bar = level - sd if bars["direction"] == "higher" else level + sd
        assert scoring.rate_bar(bars[gpu], bars["direction"]) == float(bar)
        assert numbers == {float(bar - Decimal(str(bars.get("score_offset", 0.0))))}, gpu


def test_the_full_loops_evaluation_gives_harbor_numbers_only(tmp_path):
    script = (CHAINS / "full-loop" / "tasks" / "eval-final" / "tests" / "test.sh").read_text()
    code = script.split("python3 - <<'PY'\n")[1].split("\nPY\n")[0].replace("/logs/verifier", str(tmp_path))
    scores = {"math": 0.5421, "terminal": None, "vllm_loads": True, "text_bpb": float("nan")}
    (tmp_path / "scores.json").write_text(json.dumps({"scores": scores}))
    ran = subprocess.run([sys.executable, "-c", code], capture_output=True, text=True, check=True)
    assert json.loads((tmp_path / "reward.json").read_text()) == {
        "math": 0.5421,
        "vllm_loads": True,
        "parts_not_measured": 2,
    }
    assert ran.stdout.startswith("not measured: terminal, text_bpb\n")
    (tmp_path / "scores.json").write_text(json.dumps({"scores": {"math": 0.5}}))
    subprocess.run([sys.executable, "-c", code], capture_output=True, check=True)
    assert json.loads((tmp_path / "reward.json").read_text()) == {"math": 0.5}
