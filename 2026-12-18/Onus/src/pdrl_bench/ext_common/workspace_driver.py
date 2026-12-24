"""Shared per-task driver primitives for the bare agent driver (``bare_driver.py``).

Vendored, slimmed from the AIDAChip monorepo's ``aida-evaluation/benchmarks/ext_common/
workspace_driver.py`` (see ``pdrl_bench/PROVENANCE.md``). The original module also drove a
task through the AIDAChip product chat path; that product driver (and every backend import)
is NOT part of this repository. What stays is what the bare driver uses: the in-flight turn
limits, the run record, the workspace seed / copy helpers and the in-flight watcher.

Standalone: stdlib only.
"""
from __future__ import annotations

import asyncio
import logging
import shutil
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any, Protocol

from pdrl_bench.ext_common.env import assert_outside_repo
from pdrl_bench.ext_common.isolation import IsolationSpec, TaskGuard
from pdrl_bench.ext_common.meter import TranscriptMeter

logger = logging.getLogger(__name__)

#: Default effort for the agent under test.
DEFAULT_EFFORT = "medium"
#: Per-task wall-clock limit (minutes).
DEFAULT_TIMEOUT_MIN = 45.0
#: Built-in web tools denied for every benchmark turn (contamination guard).
WEB_TOOLS = ("WebSearch", "WebFetch")
#: Turn backstop; the eval limit can only lower it.
DEFAULT_MAX_TURNS = 200
#: Seconds between in-flight meter reads / process observations.
DEFAULT_POLL_S = 5.0
EXECUTION_MODE_READ_ONLY = "read_only"
EXECUTION_MODE_EXECUTION = "execution"

@dataclass
class TurnLimits:
    """In-flight limits for ONE task (all optional; None = not applied)."""

    timeout_s: float | None = None
    max_turns: int | None = None
    spend_ceiling_usd: float | None = None
    poll_s: float = DEFAULT_POLL_S

def network_exposure(*, bash_denied: bool, isolation: dict | None) -> tuple[bool, dict]:
    """``(network_via_bash_possible, network_exposure)`` from what was APPLIED.

    No cage -> Bash reaches any host (True). Caged -> the profile's outbound rule
    applies; port 443 to an arbitrary host is the measured residual (the probe's
    ``https_any_host_reachable``; None = not measured, counted as possible)."""
    if bash_denied:
        return False, {"bash": "denied", "caged": bool(isolation)}
    if not isolation or not isolation.get("applied"):
        return True, {"bash": "allowed", "caged": False, "outbound": "unrestricted"}
    net = ((isolation.get("probe") or {}).get("network") or {})
    https_any = net.get("https_any_host_reachable")
    return (https_any is not False), {
        "bash": "allowed", "caged": True, "outbound": net.get("mode"), "relay": net.get("relay", False),
        "http80_reachable": net.get("http80_reachable"), "https_any_host_reachable": https_any,
    }
#: Tool/VCS/cache trees not copied to the grading dir.
_COPY_IGNORE = shutil.ignore_patterns(".git", ".claude", "__pycache__", "node_modules", ".venv")

class CostAccountingMissing(RuntimeError):
    """A turn finished but its cost could not be attributed (fail closed).

    ``run`` carries the partial :class:`WorkspaceRun` (with its in-flight meter
    reading) so the runner can charge ``max(estimate, in-flight metered spend)``."""

    def __init__(self, msg: str, run: WorkspaceRun | None = None) -> None:
        super().__init__(msg)
        self.run = run


@dataclass
class WorkspaceRun:
    """What one driven task returns to the runner."""

    task_ref: str
    agent_type: str
    model_requested: str
    effort_requested: str | None
    answer: str = ""
    workspace_copy: str | None = None
    changed_files: list[str] = field(default_factory=list)
    cost_usd: float | None = None
    input_tokens: int | None = None
    output_tokens: int | None = None
    num_turns: int | None = None
    wall_s: float = 0.0
    model_actual: str | None = None
    effort_applied: str | None = None
    tools_fired: list[str] = field(default_factory=list)
    web_tools_denied: list[str] = field(default_factory=list)
    web_tools_enabled: bool = True
    #: Computed from the applied options + measured cage (see :func:`network_exposure`).
    network_via_bash_possible: bool = True
    network_exposure: dict = field(default_factory=dict)
    #: True when the options the service BUILT lift the unattended read-only Bash guard
    #: (``not unattended or allow_execution``): simulators/interpreters may run.
    bash_execution_allowed: bool = False
    #: ``execution`` / ``read_only`` -- derived from the applied options, not the request.
    execution_mode: str = EXECUTION_MODE_READ_ONLY
    #: Real cache split from the tenant's usage_events rows; None = not persisted (never 0).
    cache_read_tokens: int | None = None
    cache_write_tokens: int | None = None
    usage_source: str | None = None
    usage_breakdown: dict = field(default_factory=dict)
    #: Cage record (profile hash, probe, scrubbed env names...); None = uncaged.
    isolation: dict | None = None
    mcp_servers: list[str] = field(default_factory=list)
    max_turns_applied: int | None = None
    spend_ceiling_usd: float | None = None
    ceiling_hit: bool = False
    #: Why the in-flight guard cancelled: ``spend`` (ceiling crossed) or ``unpriced``
    #: (the meter saw tokens it could not price: fail closed, the cap cannot be checked).
    ceiling_reason: str | None = None
    #: The transcript meter's last reading (estimate; the cost row stays the record).
    inflight: dict | None = None
    killed_pids: list[int] = field(default_factory=list)
    timed_out: bool = False
    error: str | None = None
    message_id: str | None = None
    #: Which driver / arm produced this run (product: aida-product-chat / aid-product).
    driver: str = "aida-product-chat"
    arm: str = "aid-product"
    #: The bare arm records its neutral system prompt verbatim; None = the product's own.
    system_prompt: str | None = None
    #: Driver-specific record (bare: argv, tools, flags, CLI init event, rc...).
    driver_config: dict = field(default_factory=dict)
    #: From the turn's terminal ``done`` event (as ``drivers/aid_away_driver`` reads it):
    #: recalled memory count and the KB citations handed to the agent. None = not observed.
    memory_recalled: int | None = None
    knowledge_used: list = field(default_factory=list)
    #: Ecosystem arm only: the task's position in the run's fixed order, the KB doc ids
    #: ingested for it, and the arm's per-task record (ingest manifest, engagement, jobs).
    task_index: int | None = None
    kb_docs_ingested: list = field(default_factory=list)
    ecosystem: dict | None = None
    #: Tenant teardown record (product arm: drain + bounded wipe retries). A wipe that
    #: could not finish sets ``cleanup_error``; the task's grade is kept either way.
    cleanup: dict | None = None
    cleanup_error: str | None = None
    #: False until the driver hands the prompt to the product (set just before the
    #: turn starts); None = the driver does not report it (see is_pre_model_failure).
    turn_launched: bool | None = None
    #: Seconds from the driver's start to the turn's launch (provision, seed, cage).
    setup_s: float | None = None
    #: The product's UserPromptSubmit hook blocked the prompt (see :func:`hook_blocked`).
    prompt_blocked_by_hook: bool = False
    #: Product arm (owned tenant): the agent row's cost, and the tenant's auxiliary
    #: usage_events (non agent_turn / subagent rows: memory capture, tagging...) read
    #: after the post-turn drain. ``cost_usd`` = turn + auxiliary when the row exists.
    turn_cost_usd: float | None = None
    aux_cost_usd: float | None = None
    aux_usage: dict | None = None

    @property
    def inflight_usd(self) -> float | None:
        return (self.inflight or {}).get("usd")

    @property
    def minutes(self) -> float:
        return round(self.wall_s / 60.0, 3)

    def to_dict(self) -> dict:
        d = asdict(self)
        d["minutes"] = self.minutes
        return d
class WorkspaceDriver(Protocol):
    """The seam the runner depends on (tests inject a fake)."""

    name: str
    agent_type: str
    model_id: str
    effort: str | None

    async def run(self, *, task_ref: str, prompt: str, starter_files: dict[str, bytes | str],
                  copy_to: Path, isolation: IsolationSpec | None = None,
                  limits: TurnLimits | None = None) -> WorkspaceRun: ...

def seed_files(workspace: Path, files: dict[str, bytes | str]) -> list[str]:
    """Write starter files into ``workspace``; refuse any path escaping it."""
    root = Path(workspace).resolve()
    written = []
    for rel, content in sorted(files.items()):
        dest = (root / rel).resolve()
        try:
            dest.relative_to(root)
        except ValueError as exc:
            raise ValueError(f"starter file {rel!r} escapes the workspace") from exc
        dest.parent.mkdir(parents=True, exist_ok=True)
        if isinstance(content, str):
            dest.write_text(content)
        else:
            dest.write_bytes(content)
        written.append(Path(rel).as_posix())
    return written

def copy_workspace(src: Path, dest: Path) -> Path:
    dest = assert_outside_repo(dest)
    if dest.exists():
        shutil.rmtree(dest)
    dest.parent.mkdir(parents=True, exist_ok=True)
    shutil.copytree(src, dest, ignore=_COPY_IGNORE, symlinks=True)
    return dest

async def watch_turn(turn: asyncio.Future, meter: TranscriptMeter | None, guard: TaskGuard | None,
                 limits: TurnLimits, state: dict[str, Any]) -> None:
    """While the turn runs: remember spawned processes; cancel at the spend ceiling."""
    ceiling = limits.spend_ceiling_usd
    while not turn.done():
        await asyncio.sleep(max(0.5, float(limits.poll_s)))
        if guard is not None:
            await asyncio.to_thread(guard.reaper.observe)
        if meter is not None and ceiling is not None:
            reading = await asyncio.to_thread(meter.reading)
            if turn.done():
                return
            unpriced = list(getattr(reading, "unpriced_models", None) or [])
            if unpriced:
                # Fail closed: tokens the meter cannot price (no backend pricer, or a
                # model missing from the catalog) mean the hard cap cannot be checked.
                logger.warning("in-flight meter cannot price %s; cancelling (fail closed)", unpriced)
                state.update(ceiling_hit=True, ceiling_reason="unpriced", unpriced_models=unpriced)
                turn.cancel()
                return
            if reading.usd is not None and reading.usd >= ceiling:
                logger.warning("in-flight spend $%.4f crossed the task ceiling $%.2f; cancelling",
                               reading.usd, ceiling)
                state.update(ceiling_hit=True, ceiling_reason="spend")
                turn.cancel()
                return

