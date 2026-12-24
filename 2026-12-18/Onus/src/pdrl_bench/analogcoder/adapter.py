"""AnalogCoder (laiyao1/AnalogCoder, AAAI 2025) external-benchmark adapter.

24 analog design tasks (problem_set.tsv): the model writes PySpice code with
generic level-1 MOSFET models; upstream's own checkers grade it (op-point run,
DC sweep + best-Vin rewrite, MOSFET-region netlist check, functional check in
problem_check/<Type>.py). Agent under test: ACustom.

Content rules: the upstream clone lives in EXT_BENCH_ROOT/src/analogcoder; this
module only reads it at runtime. The agent sees ONLY the rendered upstream prompt
(+ a short harness note) and, for the complex op-amp-based tasks, upstream's own
skill-library module ``p11_lib.py`` -- never ``sample_design/`` (the gold
designs), ``problem_check/`` (the checkers) or ``lib_info.tsv``.

Grading runs ``upstream_grade.py`` under the grader venv (PySpice 1.5 +
libngspice 46); see that module for the exact upstream code path reused.
"""
from __future__ import annotations

import json
import os
import shutil
import signal
import subprocess
from pathlib import Path

from pdrl_bench.analogcoder.upstream_metrics import attempt_metrics
from pdrl_bench.contracts import Task
from pdrl_bench.ext_common.adapter import ExtBenchmarkAdapter, Grade, OracleUnavailable
from pdrl_bench.ext_common.env import bench_python, environ_snapshot, src_root

UPSTREAM_URL = "https://github.com/laiyao1/AnalogCoder"
PINNED_COMMIT = "591a865427bc1e271c8b1f3c88d8be13c350df4f"
DESIGN_FILE = "analogcoder_design.py"
GRADE_DIR = "_analogcoder_grade"
_SHIM = Path(__file__).with_name("upstream_grade.py")

#: Upstream-provided skill library seeded for the complex (op-amp based) tasks.
SKILL_LIB = "p11_lib.py"

#: The first-reading slice: 6 tasks across Easy/Medium/Hard, all gold-pass (README).
READING_SLICE = ["p1", "p5", "p9", "p12", "p15", "p21"]

#: The harness note's opening, per style. ``neutral`` is the default for every new run.
#: ``branded`` is the exact wording of the finished 2026-11-10 pre-registered AnalogCoder paper
#: run (``prereg/analogcoder_2026-11-10.md``), kept so that run stays reproducible; the loop
#: allows it only under a pinned pre-registration (``pdrl_loop.cli.harness_note_refusal``).
HARNESS_NOTE_HEADS = {
    "neutral": "Harness instructions (benchmark run; not part of the question above): ",
    "branded": "Harness instructions (AIDAChip external-benchmark run; not part of the question above): ",
}
DEFAULT_HARNESS_NOTE = "neutral"
_HARNESS_NOTE_BODY = (
    f"write your final, complete, runnable PySpice code to the file `{DESIGN_FILE}` in the "
    "project root -- that file is what gets graded (it is run with PySpice and ngspice and checked "
    "by the benchmark's own operating-point and functional checks). Also put the same code in one "
    "```python block in your final reply."
)


def harness_note_text(style: str = DEFAULT_HARNESS_NOTE) -> str:
    """The note appended to every prompt, in ``style`` (``neutral`` or ``branded``)."""
    if style not in HARNESS_NOTE_HEADS:
        raise ValueError(f"unknown harness note style {style!r}: use {sorted(HARNESS_NOTE_HEADS)}")
    return "\n\n---\n" + HARNESS_NOTE_HEADS[style] + _HARNESS_NOTE_BODY


#: The default (neutral) note.
HARNESS_NOTE = harness_note_text()
SKILL_NOTE = (
    f" The subcircuit library module `{SKILL_LIB}` referenced above is already in the project "
    "root; import it as shown and do not modify it."
)


def _run_group(cmd: list[str], timeout: float,
               env_extra: dict[str, str] | None = None) -> subprocess.CompletedProcess:
    """Run ``cmd`` in its own process group; on timeout kill the WHOLE group (the shim
    and every ``python`` design run it spawned), then re-raise ``TimeoutExpired``.
    ``env_extra``: added to the caller's env (None: the caller's env as is)."""
    env = {**environ_snapshot(), **env_extra} if env_extra else None
    proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                            start_new_session=True, env=env)
    try:
        out, err = proc.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        proc.communicate()
        raise
    return subprocess.CompletedProcess(cmd, proc.returncode, out, err)


class AnalogCoderAdapter(ExtBenchmarkAdapter):
    name = "analogcoder"
    agent_type = "ACustom"
    upstream_url = UPSTREAM_URL
    pinned_commit = PINNED_COMMIT
    #: One design + a few self-checks; the trivial smoke alone cost $0.37.
    est_task_usd = 3.0

    def __init__(self, skill: bool = True, grade_timeout_s: int = 900,
                 harness_note: str | None = None) -> None:
        self.harness_note_style = harness_note or DEFAULT_HARNESS_NOTE
        self.harness_note = harness_note_text(self.harness_note_style)  # validates the style
        #: AnalogCoder's own headline setting: complex tasks get the op-amp skill
        #: library (upstream ``--skill``; default subcircuits = [11]).
        self.skill = skill
        self.grade_timeout_s = grade_timeout_s
        self._rows: list[dict] | None = None

    # ---- upstream access -------------------------------------------------

    @property
    def upstream(self) -> Path:
        return src_root() / self.name

    def _shim(self, *args: str, timeout: int | None = None) -> dict | list:
        cmd = [str(bench_python()), str(_SHIM), *args]
        # grader_env: set by the loop when several workspaces grade at once (one OpenMP thread)
        res = _run_group(cmd, timeout or self.grade_timeout_s, getattr(self, "grader_env", None))
        lines = [ln for ln in res.stdout.strip().splitlines() if ln.strip()]
        if res.returncode != 0 or not lines:
            raise RuntimeError(f"analogcoder shim failed (rc={res.returncode}): {res.stderr[-1500:]}")
        return json.loads(lines[-1])

    def rows(self) -> list[dict]:
        if self._rows is None:
            args = ["prompts", "--upstream", str(self.upstream)]
            if not self.skill:
                args.append("--no-skill")
            self._rows = list(self._shim(*args, timeout=300))
        return self._rows

    # ---- adapter interface ----------------------------------------------

    def load(self, slice_spec: dict) -> list[Task]:
        spec = dict(slice_spec or {})
        if "skill" in spec and bool(spec["skill"]) != self.skill:
            self.skill = bool(spec["skill"])
            self._rows = None
        tasks = []
        for r in self.rows():
            prompt = r["prompt"] + self.harness_note + (SKILL_NOTE if r["skill"] else "")
            tasks.append(Task(
                ref=f"p{r['id']}", prompt=prompt, category=r["level"],
                meta={"id": r["id"], "type": r["type"], "level": r["level"], "complex": r["complex"],
                      "skill": r["skill"],
                      # VCO / PLL fall through upstream's simple path whose check_function is a
                      # no-op for those types: only the operating point is checked.
                      "weak_upstream_check": r["type"] in ("VCO", "PLL")},
            ))
        refs = spec.get("task_refs")
        if spec.get("slice") == "reading":  # --slice-json '{"slice": "reading"}'
            refs = READING_SLICE
        if refs:
            by_ref = {t.ref: t for t in tasks}
            unknown = [r for r in refs if r not in by_ref]
            if unknown:
                raise ValueError(f"unknown analogcoder task refs: {unknown}")
            tasks = [by_ref[r] for r in refs]
        if spec.get("levels"):
            tasks = [t for t in tasks if t.category in set(spec["levels"])]
        if spec.get("limit"):
            tasks = tasks[: int(spec["limit"])]
        return tasks

    def starter_files(self, task: Task) -> dict[str, bytes | str]:
        if task.meta.get("skill"):
            return {SKILL_LIB: (self.upstream / "subcircuit_lib" / SKILL_LIB).read_text()}
        return {}

    def _find_design(self, workspace: Path) -> Path | None:
        direct = workspace / DESIGN_FILE
        if direct.is_file():
            return direct
        hits = [p for p in workspace.rglob(DESIGN_FILE) if GRADE_DIR not in p.parts]
        return min(hits, key=lambda p: (len(p.parts), str(p))) if hits else None

    def grade(self, task: Task, workspace: Path, answer: str) -> Grade:
        workspace = Path(workspace)
        if bench_python() is None or not Path(bench_python()).exists():
            return Grade(passed=False, error=f"grader venv python missing: {bench_python()}")
        work = workspace / GRADE_DIR
        if work.exists():
            shutil.rmtree(work)
        work.mkdir(parents=True)
        design = self._find_design(workspace)
        args = ["grade", "--upstream", str(self.upstream), "--work", str(work),
                "--task-id", str(task.meta["id"])]
        if not task.meta.get("skill") and task.meta.get("complex"):
            args.append("--no-skill")
        if design is not None:
            args += ["--code", str(design), "--helper-dir", str(design.parent)]
        else:
            ans = work / "answer.md"
            ans.write_text(answer or "")
            args += ["--answer", str(ans)]
        try:
            res = self._shim(*args)
        except subprocess.TimeoutExpired:
            # a hanging design is a model failure, not infra
            return Grade(passed=False, score=0.0, error=None,
                         detail={"stage": "timeout", "upstream_metrics": self._metrics(task, False, "timeout", {})})
        except Exception as exc:  # noqa: BLE001
            return Grade(passed=False, error=f"grader: {type(exc).__name__}: {exc}")
        detail = {"stage": res.get("stage"), **(res.get("detail") or {}),
                  "design_file": str(design.relative_to(workspace)) if design else None,
                  "weak_upstream_check": task.meta.get("weak_upstream_check", False)}
        if res.get("stage") == "grader_error":
            return Grade(passed=False, detail=detail, error=res.get("error"))
        passed = bool(res.get("passed"))
        # Upstream-named metrics (README "Rubric"); the pass bit itself is upstream's.
        detail["upstream_metrics"] = self._metrics(task, passed, res.get("stage"), detail)
        return Grade(passed=passed, score=1.0 if passed else 0.0, detail=detail)

    @staticmethod
    def _metrics(task: Task, passed: bool, stage: str | None, detail: dict) -> dict:
        return attempt_metrics(passed=passed, stage=stage, detail=detail,
                               skill=bool(task.meta.get("skill")),
                               weak_upstream_check=bool(task.meta.get("weak_upstream_check")))

    def oracle_files(self, task: Task) -> dict[str, bytes | str]:
        sd = self.upstream / "sample_design"
        gold = sd / f"p{task.meta['id']}.py"
        if not gold.is_file():
            raise OracleUnavailable(f"no sample_design for {task.ref}")
        files: dict[str, bytes | str] = {DESIGN_FILE: gold.read_text()}
        # The gold designs import upstream's helper modules (identical op-amp lib,
        # PLL building blocks); oracle-only, never seeded for the agent.
        files["p_lib.py"] = (sd / "p_lib.py").read_text()
        for f in sorted((sd / "subcircuits").glob("*.py")):
            files[f"subcircuits/{f.name}"] = f.read_text()
        return files
