"""Stable benchmark contracts (vendored from the AIDAChip monorepo's aida-evaluation/core/contracts.py; see PROVENANCE.md).

These ABCs and dataclasses are the interface the benchmark adapters build against.
Keep them stable and documented.

Standalone by design: no ``app.*`` imports, stdlib + typing only.
"""

from __future__ import annotations

import uuid
from abc import ABC, abstractmethod
from dataclasses import dataclass, field
from datetime import datetime
from pathlib import Path

# --------------------------------------------------------------------------- #
# Budget — the fail-closed money guard.
# --------------------------------------------------------------------------- #


class BudgetExceeded(Exception):
    """Raised when an operation would push spend past the hard cap.

    The runner catches this to HALT (stop launching new tasks and mark the run
    ``halted_on_budget=True``) rather than silently overspending — fail closed.
    """


@dataclass
class Budget:
    """A hard USD spend ceiling for a run.

    ``would_exceed`` is a pure predicate the runner checks *before* launching a
    task; ``add`` records actual spend after a task returns and raises
    ``BudgetExceeded`` if the cap is breached, so an accounting path can never
    silently sail past the cap.
    """

    hard_usd: float
    spent_usd: float = 0.0

    def would_exceed(self, next_est_usd: float) -> bool:
        """True if committing ``next_est_usd`` more would breach the hard cap."""
        return self.spent_usd + next_est_usd > self.hard_usd

    def add(self, cost_usd: float) -> None:
        """Record actual spend; raise BudgetExceeded if it breaches the cap."""
        self.spent_usd += cost_usd
        if self.spent_usd > self.hard_usd:
            raise BudgetExceeded(
                f"spend {self.spent_usd:.4f} USD exceeded hard cap {self.hard_usd:.4f} USD"
            )


# --------------------------------------------------------------------------- #
# Driver — runs one prompt through an agent backend, reports cost/tokens.
# --------------------------------------------------------------------------- #


@dataclass
class DriverOutput:
    """What a Driver returns for a single task invocation."""

    answer: str
    input_tokens: int
    output_tokens: int
    cache_read_tokens: int
    cache_write_tokens: int
    cost_usd: float
    num_turns: int
    raw: dict


class Driver(ABC):
    """An agent backend that runs a prompt in a workspace (e.g. bare base model,
    base model + aid-away). ``arm`` is chosen by the runner/config, not here."""

    name: str

    @abstractmethod
    async def run_task(self, prompt: str, workspace: Path) -> DriverOutput:
        ...


# --------------------------------------------------------------------------- #
# Task / TaskResult — the unit of work and its graded outcome.
# --------------------------------------------------------------------------- #


@dataclass
class Task:
    """One benchmark task loaded from a slice."""

    ref: str
    prompt: str
    category: str | None = None
    meta: dict = field(default_factory=dict)


@dataclass
class TaskResult:
    """The graded, cost-attributed outcome of running one Task."""

    task_ref: str
    benchmark: str
    arm: str
    driver: str
    model: str
    category: str | None
    passed: bool
    score: float | None
    num_turns: int
    input_tokens: int
    output_tokens: int
    cache_read_tokens: int
    cache_write_tokens: int
    cost_usd: float
    latency_ms: float
    error: str | None
    extra: dict = field(default_factory=dict)


# --------------------------------------------------------------------------- #
# BenchmarkAdapter — loads tasks and drives+scores them in the benchmark env.
# --------------------------------------------------------------------------- #


class BenchmarkAdapter(ABC):
    """Adapter for one external benchmark (SWE-bench, tau-bench, ...).

    ``load`` returns the tasks for a slice; ``run_task`` drives the agent inside
    the benchmark's own environment AND scores the result against the official
    grading. ``arm`` is decided by the runner/config, not the adapter.
    """

    name: str

    @abstractmethod
    def load(self, slice_spec: dict) -> list[Task]:
        ...

    @abstractmethod
    async def run_task(self, task: Task, driver: Driver) -> TaskResult:
        ...


# --------------------------------------------------------------------------- #
# RunResult — the persisted summary of a whole run.
# --------------------------------------------------------------------------- #


@dataclass
class RunResult:
    """A full run's summary + per-task rows. Persisted by core.db.insert_run."""

    benchmark: str
    arm: str
    model: str
    driver: str
    config: dict
    git_sha: str | None
    started_at: datetime
    finished_at: datetime
    n_tasks: int
    n_passed: int
    pass_rate: float
    total_cost_usd: float
    total_input_tokens: int
    total_output_tokens: int
    total_cache_read_tokens: int
    total_cache_write_tokens: int
    status: str
    halted_on_budget: bool
    tasks: list[TaskResult] = field(default_factory=list)
    id: str = field(default_factory=lambda: str(uuid.uuid4()))


# --------------------------------------------------------------------------- #
# Runner — orchestrates tasks concurrently under a budget.
# --------------------------------------------------------------------------- #


class Runner(ABC):
    """Orchestrates a run.

    Implementations MUST:
      * run tasks concurrently via asyncio, up to ``concurrency`` at a time;
      * accumulate each task's ``cost_usd`` into ``budget`` (via ``budget.add``);
      * **fail-closed HALT** — the moment the budget would be exceeded
        (``budget.would_exceed`` before launch, or ``BudgetExceeded`` from
        ``add``), stop launching new tasks and set ``halted_on_budget=True`` on
        the returned RunResult. Never silently continue past the cap.
      * call ``persist(run_result)`` to write the run to the results store.
    """

    @abstractmethod
    async def run(
        self,
        adapter: BenchmarkAdapter,
        driver: Driver,
        tasks: list[Task],
        concurrency: int,
        budget: Budget,
        persist,
    ) -> RunResult:
        ...
