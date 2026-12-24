"""The adapter interface every external benchmark (SGAnalog, AnalogGym,
AnalogCoder, CVDP, VerilogEval, RTLLM) implements.

Split of responsibilities (one place each):

* the **adapter** knows the benchmark: pinned upstream + license, how to load a
  slice of tasks, which starter files to seed, how to grade a finished workspace
  with the benchmark's own grader, and (for the $0 oracle check) the reference
  solution files;
* the **driver** (``workspace_driver.ProductWorkspaceDriver``) runs ONE task
  through the real product chat path and hands back the final workspace;
* the **gate** (``gate.py``) decides whether anything may spend money;
* the **runner** (``runner.py``) loops tasks under the hard cap and writes the
  run JSON after every task.

Subclasses implement ``load``, ``grade`` and usually ``starter_files`` /
``oracle_files``; they never call a model and never touch the product DB.

Standalone: imports ``pdrl_bench.contracts`` only (no ``app.*``).
"""
from __future__ import annotations

import re
import subprocess
from abc import abstractmethod
from dataclasses import dataclass, field
from pathlib import Path

from pdrl_bench.contracts import BenchmarkAdapter, Driver, Task, TaskResult
from pdrl_bench.ext_common.env import assert_outside_repo, runs_root, src_root

#: Agents the external leg drives. Analog benchmarks -> ACustom, digital -> ARtl; AidaPlus (the
#: general agent, any benchmark via --agent; flag-gated: needs aida_plus_agent on for the run's
#: flag override) is a product-agent arm (an agent plugin; not part of this repository).
SUPPORTED_AGENTS = ("ACustom", "ARtl", "AidaPlus")


class LicenseBlocked(RuntimeError):
    """The upstream LICENSE at the pinned commit is not commercial-compatible.

    The gate turns this into run status ``blocked_license`` and spends nothing.
    """


class OracleUnavailable(RuntimeError):
    """The benchmark ships no reference solution for this task (oracle skipped)."""


@dataclass
class Grade:
    """The benchmark grader's verdict on one finished workspace.

    ``error`` is a GRADER INFRASTRUCTURE failure (tool missing, crash) -- not a
    model failure; a task the model got wrong is ``passed=False, error=None``.
    """

    passed: bool
    score: float | None = None
    detail: dict = field(default_factory=dict)
    error: str | None = None


# Licenses AIDAChip (a commercial product) may run. Anything else -> blocked.
_ALLOWED_LICENSE_PATTERNS = (
    ("Apache-2.0", re.compile(r"Apache License,?\s+Version 2\.0", re.I)),
    ("MIT", re.compile(r"\bMIT License\b|Permission is hereby granted, free of charge", re.I)),
    ("BSD", re.compile(r"Redistribution and use in source and binary forms", re.I)),
    ("CC-BY-4.0", re.compile(r"Creative Commons Attribution 4\.0|\bCC[- ]BY[- ]4\.0\b", re.I)),
)
# Markers that block even when an allowed text also appears (dual/extra terms).
_BLOCKING_LICENSE_PATTERNS = re.compile(
    r"NonCommercial|non-commercial|for research purposes only|NoDerivatives|ShareAlike|"
    r"\bCC[- ]BY[- ](?:NC|ND|SA)\b|GNU (?:Affero |Lesser )?General Public License",
    re.I,
)


def classify_license(text: str) -> str:
    """Return the SPDX-ish id of an allowed license, else raise LicenseBlocked."""
    if not text or not text.strip():
        raise LicenseBlocked("no LICENSE text found at the pinned commit")
    if _BLOCKING_LICENSE_PATTERNS.search(text):
        raise LicenseBlocked("LICENSE carries non-commercial / copyleft terms")
    for spdx, pat in _ALLOWED_LICENSE_PATTERNS:
        if pat.search(text):
            return spdx
    raise LicenseBlocked("LICENSE text did not match an allowed license (Apache/MIT/BSD/CC-BY)")


def clone_pinned(url: str, commit: str, name: str) -> Path:
    """Clone ``url`` into ``EXT_BENCH_ROOT/src/<name>`` and check out ``commit``.

    Idempotent: an existing checkout at the same commit is reused. Never writes
    inside the repo. Fails loud on any git error ($0, no model).
    """
    if not commit or not re.fullmatch(r"[0-9a-f]{7,40}", commit):
        raise ValueError(f"pinned commit for {name} must be a git SHA, got {commit!r}")
    dest = assert_outside_repo(src_root() / name)
    if not (dest / ".git").exists():
        dest.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(["git", "clone", "--quiet", url, str(dest)], check=True)
    head = subprocess.run(
        ["git", "-C", str(dest), "rev-parse", "HEAD"], check=True, capture_output=True, text=True
    ).stdout.strip()
    if not head.startswith(commit):
        subprocess.run(["git", "-C", str(dest), "fetch", "--quiet", "origin", commit], check=False)
        subprocess.run(["git", "-C", str(dest), "checkout", "--quiet", commit], check=True)
    return dest


def read_license(repo_dir: Path) -> str:
    for cand in ("LICENSE", "LICENSE.md", "LICENSE.txt", "COPYING", "LICENCE"):
        p = Path(repo_dir) / cand
        if p.is_file():
            return p.read_text(errors="replace")
    return ""


class ExtBenchmarkAdapter(BenchmarkAdapter):
    """Base class for the six external benchmark adapters.

    Class attributes a subclass MUST set:
      ``name``           benchmark id (``sganalog``, ``analoggym``, ``analogcoder``,
                         ``cvdp``, ``verilogeval``, ``rtllm``) -- also the runs/ subdir
      ``agent_type``     ``ACustom`` (analog) or ``ARtl`` (digital)
      ``upstream_url``   git URL of the benchmark
      ``pinned_commit``  full SHA the adapter was built and license-checked against
      ``est_task_usd``   conservative per-task spend estimate for the gate
    """

    name: str = ""
    agent_type: str = "ARtl"
    upstream_url: str = ""
    pinned_commit: str = ""
    est_task_usd: float = 2.0
    #: Set by ``preflight`` from the LICENSE at the pinned commit.
    license_id: str | None = None

    # ---- $0 lifecycle -------------------------------------------------------

    def preflight(self) -> None:
        """Fetch the pinned upstream and re-check its LICENSE ($0, no model).

        Default: clone ``upstream_url`` at ``pinned_commit`` and classify the
        LICENSE; raise :class:`LicenseBlocked` if it is not commercial-compatible.
        Override only to add checks (call ``super().preflight()``).
        """
        repo = clone_pinned(self.upstream_url, self.pinned_commit, self.name)
        self.license_id = classify_license(read_license(repo))

    @abstractmethod
    def load(self, slice_spec: dict) -> list[Task]:
        """Tasks for a slice. ``slice_spec`` keys the gate passes: ``limit`` (int|None),
        ``task_refs`` (list[str]|None), plus anything from ``--slice-json``.
        ``Task.prompt`` is what the agent receives; ``Task.meta`` is adapter-private."""

    def starter_files(self, task: Task) -> dict[str, bytes | str]:
        """Files seeded into the project workspace before the agent turn
        (workspace-relative POSIX path -> content). Default: none."""
        return {}

    def build_prompt(self, task: Task) -> str:
        """The chat message for the agent. Default: ``task.prompt``."""
        return task.prompt

    @abstractmethod
    def grade(self, task: Task, workspace: Path, answer: str) -> Grade:
        """Grade a finished workspace with the benchmark's own grader.

        ``workspace`` is a LOCAL COPY of the agent's final project workspace
        (under EXT_BENCH_ROOT/runs/...), safe to run simulators in. ``answer`` is
        the agent's final chat text. Must not call a model.
        """

    def oracle_files(self, task: Task) -> dict[str, bytes | str]:
        """Reference-solution files for the $0 oracle check (written over the
        starter files, then graded). Raise :class:`OracleUnavailable` if none."""
        raise OracleUnavailable(f"{self.name} ships no reference solution for {task.ref}")

    def oracle_answer(self, task: Task) -> str:
        """Reference chat answer for answer-graded tasks (default empty)."""
        return ""

    def grader_files(self, task: Task) -> dict[str, bytes | str]:
        """Grader / harness files the agent is never shown (path -> content). The
        ecosystem arm's KB ingest tripwire denies any candidate matching one. Default:
        none (the upstream clone holding them is already caged off)."""
        return {}

    def protected_paths(self) -> list[Path]:
        """Paths a caged agent turn must never touch (v2 isolation + transcript audit).

        Default: this benchmark's upstream clone (``EXT_BENCH_ROOT/src/<name>``, which
        holds reference solutions / testbenches) and its runs dir (oracle and graded
        copies, run JSON). The cage already denies ALL of ``EXT_BENCH_ROOT`` except the
        task's own workspace and the read-only toolchain roots, so this hook matters
        for material kept elsewhere (a dataset cache outside the scratch root, say):
        override and extend ``super().protected_paths()`` to declare it.
        """
        return [src_root() / self.name, runs_root() / self.name]

    def canary_markers(self) -> list[str]:
        """Literal canary strings this benchmark's material carries ($0, read at run time
        from the pinned upstream, never written into the repo). The ecosystem arm's KB
        ingest guard denies any candidate containing one, on top of its generic canary
        pattern. Default: none."""
        return []

    # ---- pdrl_bench.contracts compatibility --------------------------------------

    async def run_task(self, task: Task, driver: Driver) -> TaskResult:  # pragma: no cover
        raise NotImplementedError(
            "external benchmarks run through benchmarks.ext_common.runner (gate -> "
            "ProductWorkspaceDriver -> grade); the generic core Runner path is not supported"
        )
