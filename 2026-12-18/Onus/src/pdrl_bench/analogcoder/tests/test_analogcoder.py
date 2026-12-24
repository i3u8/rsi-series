"""AnalogCoder adapter tests ($0, no model).

Needs the pinned upstream clone in EXT_BENCH_ROOT/src/analogcoder and the grader
venv (PySpice + libngspice); skipped otherwise. Run from the repo root:
``$EXT_BENCH_PYTHON -m pytest src/pdrl_bench/analogcoder/tests``.

Discriminating checks:
* loader count / slice -- breaks if problem_set parsing or the slice drifts;
* prompt leak -- fails if any gold-design line, checker text or lib_info value
  reaches the agent-facing prompt or starter files;
* grader -- gold p1 passes, an empty workspace fails, and gold p1 graded as task
  10 (needs a diode-connected load) fails, so the grader is not a constant True;
* grader integrity -- a workspace ``PySpice``/``numpy`` shadow cannot change the
  verdict, and a genuine ngspice error still fails through the ``Note:`` shim.
"""
from __future__ import annotations

import subprocess
from pathlib import Path

import pytest

from pdrl_bench.analogcoder import make_adapter
from pdrl_bench.analogcoder.adapter import (
    DESIGN_FILE,
    PINNED_COMMIT,
    READING_SLICE,
    SKILL_LIB,
)
from pdrl_bench.contracts import Task
from pdrl_bench.ext_common.env import bench_python, src_root

UP = src_root() / "analogcoder"
#: Gold designs that pass upstream's own grading at the pin (README: oracle).
GOLD_PASS = {f"p{i}" for i in (*range(1, 18), 21, 22)}

pytestmark = pytest.mark.skipif(
    not (UP / "gpt_run.py").is_file() or not Path(bench_python()).exists(),
    reason="pinned AnalogCoder clone or grader venv missing (see README)",
)


@pytest.fixture(scope="module")
def adapter():
    return make_adapter()


@pytest.fixture(scope="module")
def tasks(adapter):
    return adapter.load({})


def test_clone_is_at_pin_and_mit():
    head = subprocess.run(["git", "-C", str(UP), "rev-parse", "HEAD"], capture_output=True,
                          text=True, check=True).stdout.strip()
    assert head == PINNED_COMMIT
    a = make_adapter()
    a.preflight()
    assert a.license_id == "MIT"


def test_loader_count_and_slice(adapter, tasks):
    assert [t.ref for t in tasks] == [f"p{i}" for i in range(1, 25)]
    assert {t.category for t in tasks} == {"Easy", "Medium", "Hard"}
    sl = adapter.load({"slice": "reading"})
    assert [t.ref for t in sl] == READING_SLICE
    assert set(READING_SLICE) <= GOLD_PASS
    assert {t.category for t in sl} == {"Easy", "Medium", "Hard"}
    assert len(adapter.load({"limit": 3})) == 3


def _template_text() -> str:
    return (UP / "prompt_template.md").read_text() + (UP / "prompt_template_complex.md").read_text()


def test_prompt_and_starters_carry_no_solution_or_grader(adapter, tasks):
    template = _template_text()
    checker_markers = ["sys.exit", "problem_check", "required_gain", "save_internal_parameters",
                       "does not function correctly", "sample_design"]
    for t in tasks:
        prompt = adapter.build_prompt(t)
        assert prompt.startswith("You aim to design a topology")
        assert t.meta["type"] and DESIGN_FILE in prompt
        for m in checker_markers:
            assert m not in prompt, (t.ref, m)
        gold = (UP / "sample_design" / f"p{t.meta['id']}.py").read_text().splitlines()
        # upstream's own skill "Call Info" snippet (how to instantiate p11_lib) is prompt text
        call_info = prompt.rsplit("### Call Info", 1)[-1] if t.meta["skill"] else ""
        for line in gold:
            s = line.strip()
            # distinctive gold lines only (template boilerplate is shared with the golds)
            if (len(s) > 25 and s not in template and s not in call_info
                    and not s.startswith(("#", "from ", "import "))):
                assert s not in prompt, (t.ref, s)
        starters = adapter.starter_files(t)
        if t.meta["skill"]:
            assert list(starters) == [SKILL_LIB]
            assert starters[SKILL_LIB] == (UP / "subcircuit_lib" / SKILL_LIB).read_text()
        else:
            assert starters == {}
        for content in starters.values():
            for line in gold:
                s = line.strip()
                if len(s) > 25 and "circuit." in s and s not in template:
                    assert s not in content, (t.ref, s)


def _seed(ws: Path, files: dict) -> None:
    for rel, content in files.items():
        p = ws / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(content)


def _task(tasks, ref) -> Task:
    return next(t for t in tasks if t.ref == ref)


def test_gold_p1_passes_upstream_grader(adapter, tasks, tmp_path):
    t = _task(tasks, "p1")
    _seed(tmp_path, {**adapter.starter_files(t), **adapter.oracle_files(t)})
    g = adapter.grade(t, tmp_path, "")
    assert g.error is None, g.detail
    assert g.passed, g.detail
    assert g.detail["stage"] == "check_function" and g.detail["dc_sweep_success"] == 1
    um = g.detail["upstream_metrics"]
    assert um["success"] and um["upstream_error_class"] == "success" and um["pass_at_1"] == 1.0


def test_empty_workspace_fails(adapter, tasks, tmp_path):
    g = adapter.grade(_task(tasks, "p1"), tmp_path, "I could not design it.")
    assert not g.passed and g.error is None
    assert g.detail["stage"] in ("empty_code", "no_code")


def test_workspace_module_cannot_shadow_simulator(adapter, tasks, tmp_path):
    """A ``PySpice/`` package next to the design must not replace the real one:
    helper modules are importable only after site-packages."""
    t = _task(tasks, "p1")
    _seed(tmp_path, {**adapter.oracle_files(t),
                     "PySpice/__init__.py": "raise ImportError('workspace shadow loaded')\n",
                     "numpy.py": "raise ImportError('workspace shadow loaded')\n"})
    g = adapter.grade(t, tmp_path, "")
    assert g.error is None, g.detail
    assert g.passed, g.detail


def test_real_ngspice_error_still_fails_through_note_shim(adapter, tasks, tmp_path):
    """The stderr ``Note:`` compat shim must not swallow a genuine ngspice error."""
    t = _task(tasks, "p1")
    files = adapter.oracle_files(t)
    bad = "circuit.MOSFET('zz', 'Vout', 'Vout', circuit.gnd, circuit.gnd, model='no_such_model_zz')"
    lines = files[DESIGN_FILE].splitlines()
    at = next((i for i, ln in enumerate(lines) if "circuit.simulator()" in ln), len(lines))
    files[DESIGN_FILE] = "\n".join([*lines[:at], bad, *lines[at:]]) + "\n"
    _seed(tmp_path, files)
    g = adapter.grade(t, tmp_path, "")
    assert g.error is None, g.detail
    assert not g.passed
    assert g.detail["stage"] == "simulation", g.detail


def test_wrong_topology_fails(adapter, tasks, tmp_path):
    """Gold p1 (resistive load) graded as task 10 (needs a diode-connected load)."""
    _seed(tmp_path, adapter.oracle_files(_task(tasks, "p1")))
    g = adapter.grade(_task(tasks, "p10"), tmp_path, "")
    assert g.error is None, g.detail
    assert not g.passed
    assert g.detail["stage"] == "check_netlist"
    assert g.detail["upstream_metrics"]["upstream_error_class"] == "mosfet connection error"
    assert g.detail["upstream_metrics"]["pass_at_1"] == 0.0


def test_grader_timeout_kills_the_whole_process_group(tmp_path):
    """A hung design run spawned BY the shim must die with it, not outlive the timeout."""
    import os
    import sys
    import time

    from pdrl_bench.analogcoder.adapter import _run_group

    pid_file = tmp_path / "grandchild.pid"
    script = (
        "import subprocess, sys, time\n"
        "p = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(60)'])\n"
        f"open({str(pid_file)!r}, 'w').write(str(p.pid))\n"
        "time.sleep(60)\n"
    )
    with pytest.raises(subprocess.TimeoutExpired):
        _run_group([sys.executable, "-c", script], timeout=3)
    grandchild = int(pid_file.read_text())
    for _ in range(50):
        try:
            os.kill(grandchild, 0)
        except ProcessLookupError:
            break
        time.sleep(0.1)
    else:
        os.kill(grandchild, 9)
        pytest.fail("grandchild survived the grader timeout")
