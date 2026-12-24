"""BareWorkspaceDriver -- the BASELINE arm: plain Claude in a generic coding-agent loop.

What it is: the same agent CLI binary the product launches (the Claude Agent SDK's
bundled ``claude``, :func:`isolation.find_real_cli`), run ONCE per task in print mode
in the task's workspace, with NOTHING from the AIDA system: no agent package, no AIDA
system prompt or skills, no KB, no memory, no MCP servers, no product DB. The closest
shape to how public leaderboards run Claude Code on a benchmark.

The command (see :meth:`BareWorkspaceDriver.build_argv`)::

    <cage shim> -p --setting-sources= --output-format stream-json --verbose
        --model claude-opus-5-5 --effort medium
        --system-prompt <NEUTRAL_SYSTEM_PROMPT>
        --tools Bash,Read,Write,Edit,Glob,Grep --allowedTools <same>
        --disallowedTools WebSearch,WebFetch
        --permission-mode bypassPermissions --strict-mcp-config --max-turns <N>
    (task prompt on stdin, cwd = the task workspace)

``--setting-sources=`` (empty) loads no user / project / local settings (so no settings
hooks or permissions), the private ``CLAUDE_CONFIG_DIR`` holds no plugins, skills, memory
or user CLAUDE.md, :data:`BARE_ENV` turns off CLAUDE.md discovery, auto / org memory and
bundled skills, ``--tools`` exposes exactly the six generic tools (no Skill / Agent /
Task / web tool exists in the turn) and ``--strict-mcp-config`` with no ``--mcp-config``
means no MCP server at all. ``--bare`` is NOT used: on CLI 2.1.280 it narrows the tool
set to Bash/Edit/Read even when ``--tools`` names six (checked at $0, no auth).

Isolation is IDENTICAL to the product driver (v2 protocol): the runner's per-task
:class:`IsolationSpec` -> :func:`isolation.prepare` (Seatbelt profile, ``cli_shim.sh``,
private ``CLAUDE_CONFIG_DIR`` / ``TMPDIR``, secret scrub) -> $0 fail-closed
:func:`isolation.probe` BEFORE the model call -> :class:`isolation.TaskGuard` (manifest,
reaper, mode restore). The CLI is launched THROUGH the shim (argv[0]), so the kernel
cage wraps it and every child. The transcripts land in the private config dir, where
the runner's mandatory audit (``audit.py``) and the in-flight meter (``meter.py``) read
them, exactly as for the product.

Cost and tokens come from the CLI's own terminal ``result`` event (``total_cost_usd``,
``usage`` incl. ``cache_read_input_tokens`` / ``cache_creation_input_tokens``,
``modelUsage``). A process that finished (not timed out, not stopped at the ceiling)
without a ``result`` event carrying ``total_cost_usd`` raises
:class:`CostAccountingMissing` (fail closed, the runner charges
``max(estimate, in-flight meter)`` and stops the run).

Tools Python (fairness with the product arm, whose Python has numpy): the backend venv
is stripped from the bare env, so the bare agent instead gets a NEUTRAL scientific
Python first on ``PATH`` (``python`` / ``python3``): the dedicated tools venv
(:func:`env.tools_venv`, default ``$EXT_BENCH_ROOT/venv_tools``, override
``EXT_BENCH_TOOLS_VENV``) with numpy, scipy, matplotlib and pandas only: no AIDA
package, no repo path, no pip. :func:`describe_tools_python` checks it ($0, fail
closed: :class:`ToolsPythonError` before any model call) and every result records it
(``driver_config.tools_python``: venv, interpreter, version, package list). The cage
grants it read-only (``isolation.default_read_only``).

No DB, no ``app.*`` at import (the in-flight pricer imports the backend's catalog
lazily; without it every reading is ``unpriced`` and the turn is cancelled: fail closed).
The gate builds this driver ONLY in paid mode with ``--driver bare``.
"""
from __future__ import annotations

import asyncio
import dataclasses
import json
import logging
import os
import shutil
import signal
import subprocess
import time
import uuid
from collections.abc import Callable
from pathlib import Path
from typing import Any

from pdrl_bench.ext_common.env import (
    REPO_ROOT,
    assert_outside_repo,
    ext_bench_root,
    safe_name,
    tools_venv,
)
from pdrl_bench.ext_common.isolation import (
    SANDBOX_EXEC,
    AppliedIsolation,
    IsolationError,
    IsolationSpec,
    TaskGuard,
    prepare,
    probe,
)
from pdrl_bench.ext_common.meter import TranscriptMeter, product_pricer
from pdrl_bench.ext_common.workspace_driver import (
    DEFAULT_EFFORT,
    DEFAULT_MAX_TURNS,
    DEFAULT_TIMEOUT_MIN,
    EXECUTION_MODE_EXECUTION,
    WEB_TOOLS,
    CostAccountingMissing,
    TurnLimits,
    WorkspaceRun,
    copy_workspace,
    network_exposure,
    seed_files,
    watch_turn,
)

logger = logging.getLogger(__name__)

#: Arm / driver labels carried by every bare result.
BARE_ARM = "bare"
BARE_DRIVER_NAME = "bare-claude-cli"
#: The bare arm's model: pinned, not resolved from the product registry (no AIDA system).
BARE_MODEL = "claude-opus-5-5"
#: Generic coding-agent tool surface.
BARE_TOOLS = ("Bash", "Read", "Write", "Edit", "Glob", "Grep")
#: Neutral, minimal system prompt (recorded verbatim in every result).
NEUTRAL_SYSTEM_PROMPT = (
    "You are a hardware design engineer working in this directory. Tools: ngspice, iverilog, "
    "verilator, yosys and python are installed. Deliver the requested files in the workspace."
)
#: CLI knobs for a bare turn: no CLAUDE.md discovery, no auto / org memory, no bundled skills.
BARE_ENV = {
    "CLAUDE_CODE_DISABLE_CLAUDE_MDS": "1",
    "CLAUDE_CODE_DISABLE_AUTO_MEMORY": "1",
    "CLAUDE_CODE_DISABLE_ORG_MEMORY": "1",
    "CLAUDE_CODE_DISABLE_BUNDLED_SKILLS": "1",
}
#: Result subtypes that are a scored failure (like a timeout), not an infra error.
_SCORED_STOP_SUBTYPES = ("error_max_turns", "error_max_budget_usd")
#: Env names never passed to the bare CLI (AIDA product / eval-harness context). The
#: shim additionally scrubs non-model secrets.
_DROP_ENV = ("PYTHONPATH", "VIRTUAL_ENV", "FLAG_OVERRIDES_PATH", "DATABASE_URL", "EXT_BENCH_DB_NAME",
             "CLAUDECODE", "CLAUDE_CODE_ENTRYPOINT", "CLAUDE_CONFIG_DIR")
_DROP_ENV_PREFIXES = ("AIDA_", "CLAUDE_CODE_SSE", "CLAUDE_AGENT_SDK")

#: What the bare arm's tools venv must provide.
TOOLS_REQUIRED = ("numpy", "scipy", "matplotlib", "pandas")
#: Distribution-name prefixes that mean AIDA / harness / backend code is in the tools
#: venv (it must be NEUTRAL: the backend venv or an AIDA install is refused).
_TOOLS_FORBIDDEN_PREFIXES = ("aida", "claude-agent-sdk", "anthropic", "fastapi", "sqlalchemy", "alembic",
                             "temporalio", "litellm")
#: Extra env for a bare turn's Python tools (headless plotting).
TOOLS_ENV = {"MPLBACKEND": "Agg"}
_TOOLS_PROBE_CODE = (
    "import json, sys, importlib.metadata as m\n"
    "print(json.dumps({'executable': sys.executable, 'prefix': sys.prefix, 'version': sys.version.split()[0],"
    " 'path': sys.path, 'packages': sorted({(d.metadata['Name'] or '') + '==' + d.version"
    " for d in m.distributions()})}))\n"
)
#: Sentinel: resolve the tools venv from the environment (:func:`env.tools_venv`).
_DEFAULT: Any = object()


class ToolsPythonError(IsolationError):
    """The bare arm's neutral tools Python is missing or not neutral: refuse the paid turn
    ($0, before any model call; the runner charges nothing for an isolation refusal)."""


def _in_repo(path: str) -> bool:
    repo = os.path.realpath(REPO_ROOT)
    p = os.path.realpath(path)
    return p == repo or p.startswith(repo + os.sep)


def describe_tools_python(venv: str | os.PathLike, *, timeout_s: float = 60.0) -> dict[str, Any]:
    """$0 check + record of the bare arm's tools venv. Raises :class:`ToolsPythonError`
    unless ``<venv>/bin/python3`` runs, is a venv of its own (not the backend venv, not
    inside the repo), has every :data:`TOOLS_REQUIRED` package and no AIDA / backend
    package, and puts no repo path on ``sys.path``."""
    venv = Path(os.path.abspath(os.path.expanduser(str(venv))))
    bin_dir = venv / "bin"
    py = bin_dir / "python3"
    hint = (f"create it ($0): uv venv {venv} --python 3.12 && uv pip install --python {py} "
            + " ".join(TOOLS_REQUIRED) + " (see ENV.md)")
    if not os.access(py, os.X_OK) or not os.access(bin_dir / "python", os.X_OK):
        raise ToolsPythonError(f"bare tools venv {venv} has no executable bin/python3 and bin/python; {hint}")
    if _in_repo(str(venv)):
        raise ToolsPythonError(f"bare tools venv {venv} is inside the repo (the backend venv is never exposed)")
    try:
        cp = subprocess.run([str(py), "-c", _TOOLS_PROBE_CODE], capture_output=True, text=True,
                            timeout=timeout_s, stdin=subprocess.DEVNULL,
                            env={"PATH": f"{bin_dir}{os.pathsep}/usr/bin{os.pathsep}/bin",
                                 "HOME": os.path.expanduser("~")})
        info = json.loads(cp.stdout.strip().splitlines()[-1]) if cp.returncode == 0 and cp.stdout.strip() else None
    except (OSError, subprocess.TimeoutExpired, json.JSONDecodeError, IndexError) as exc:
        raise ToolsPythonError(f"bare tools python {py} did not run: {type(exc).__name__}: {exc}") from exc
    if not isinstance(info, dict):
        raise ToolsPythonError(f"bare tools python {py} failed (rc={cp.returncode}): {(cp.stderr or '')[-300:]}")
    if os.path.realpath(str(info.get("prefix") or "")) != os.path.realpath(venv):
        raise ToolsPythonError(f"bare tools python {py} is not a venv of its own (prefix {info.get('prefix')!r})")
    packages = [str(p) for p in info.get("packages") or []]
    names = {p.split("==", 1)[0].lower().replace("_", "-") for p in packages}
    missing = [r for r in TOOLS_REQUIRED if r not in names]
    if missing:
        raise ToolsPythonError(f"bare tools venv {venv} lacks {missing}; {hint}")
    pip_scripts = sorted(p.name for p in bin_dir.glob("pip*") if p.is_file())
    if "pip" in names or pip_scripts:
        raise ToolsPythonError(f"bare tools venv {venv} carries pip ({pip_scripts or 'pip dist'}); "
                               "the tools Python is pip-free so the agent cannot install")
    forbidden = sorted(n for n in names if n.startswith(_TOOLS_FORBIDDEN_PREFIXES))
    if forbidden:
        raise ToolsPythonError(f"bare tools venv {venv} carries AIDA/backend packages {forbidden} (must be neutral)")
    leaked = [p for p in info.get("path") or [] if p and _in_repo(str(p))]
    if leaked:
        raise ToolsPythonError(f"bare tools python puts repo paths on sys.path: {leaked}")
    return {"venv": str(venv), "bin": str(bin_dir), "python": str(py), "executable": info.get("executable"),
            "version": info.get("version"), "packages": packages, "required": list(TOOLS_REQUIRED),
            "pip_in_venv": False,
            "on_path": "first (python / python3 resolve here)"}


#: Per-line read limit for the CLI's stream-json stdout.
_STREAM_LIMIT = 64 * 1024 * 1024
#: process factory(argv, cwd, env) -> asyncio.subprocess.Process (tests inject a fake).
ProcFactory = Callable[[list[str], str, dict[str, str]], Any]


async def _default_proc_factory(argv: list[str], cwd: str, env: dict[str, str]) -> Any:
    return await asyncio.create_subprocess_exec(
        *argv, cwd=cwd, env=env, stdin=asyncio.subprocess.PIPE, stdout=asyncio.subprocess.PIPE,
        stderr=asyncio.subprocess.PIPE, start_new_session=True,
        # stream-json puts a whole tool result on one line; the 64 KiB default overflows.
        limit=_STREAM_LIMIT,
    )


def bare_env(base: dict[str, str] | None = None, *,
             tools_bin: str | None = None) -> tuple[dict[str, str], list[str]]:
    """The environment the bare CLI starts with: the caller's, minus AIDA / harness
    context (and the active virtualenv's bin on PATH), plus :data:`BARE_ENV`; with
    ``tools_bin`` (the neutral tools venv's ``bin``) FIRST on ``PATH`` plus
    :data:`TOOLS_ENV`. Returns ``(env, dropped_names)``."""
    env = dict(os.environ if base is None else base)
    dropped = sorted(k for k in env if k in _DROP_ENV or k.startswith(_DROP_ENV_PREFIXES))
    venv = env.get("VIRTUAL_ENV")
    for k in dropped:
        env.pop(k, None)
    if venv and env.get("PATH"):
        venv_bin = os.path.join(venv, "bin")
        env["PATH"] = os.pathsep.join(p for p in env["PATH"].split(os.pathsep) if p != venv_bin)
    if tools_bin:
        rest = [p for p in (env.get("PATH") or "/usr/bin:/bin").split(os.pathsep) if p and p != tools_bin]
        env["PATH"] = os.pathsep.join([tools_bin, *rest])
        env.update(TOOLS_ENV)
    env.update(BARE_ENV)
    return env, dropped


def product_tools_env(base: dict[str, str] | None, tools_bin: str) -> dict[str, str]:
    """The env OVERRIDES that give the product / ecosystem agent CLI the same tools Python
    as the bare arm: ``tools_bin`` first on ``PATH``; the active virtualenv's bin and any
    in-repo ``PATH`` entry (the backend ``.venv``) dropped; plus :data:`TOOLS_ENV`. The
    product's own env is otherwise untouched (no AIDA context is removed: that is the arm)."""
    env = dict(os.environ if base is None else base)
    drop = {os.path.join(env["VIRTUAL_ENV"], "bin")} if env.get("VIRTUAL_ENV") else set()
    repo = str(REPO_ROOT).rstrip("/") + "/"
    rest = [p for p in (env.get("PATH") or "/usr/bin:/bin").split(os.pathsep)
            if p and p != tools_bin and p not in drop and not (os.path.abspath(p) + "/").startswith(repo)]
    return {"PATH": os.pathsep.join([tools_bin, *rest]), **TOOLS_ENV}


def parse_stream(lines: list[str]) -> dict[str, Any]:
    """Fold the CLI's ``stream-json`` stdout into ``{init, result, tools_fired, n_events}``."""
    init: dict | None = None
    result: dict | None = None
    tools: list[str] = []
    n = 0
    for raw in lines:
        raw = raw.strip()
        if not raw:
            continue
        try:
            ev = json.loads(raw)
        except json.JSONDecodeError:
            continue
        if not isinstance(ev, dict):
            continue
        n += 1
        if ev.get("type") == "system" and ev.get("subtype") == "init" and init is None:
            init = ev
        elif ev.get("type") == "result":
            result = ev
        elif ev.get("type") == "assistant":
            for block in ((ev.get("message") or {}).get("content") or []):
                if isinstance(block, dict) and block.get("type") == "tool_use" and block.get("name"):
                    tools.append(str(block["name"]))
    return {"init": init, "result": result, "tools_fired": tools, "n_events": n}


def apply_result(out: WorkspaceRun, result: dict | None) -> None:
    """Cost / tokens / turns from the CLI ``result`` event (the number of record)."""
    if not result:
        return
    cost = result.get("total_cost_usd")
    out.cost_usd = float(cost) if isinstance(cost, (int, float)) and not isinstance(cost, bool) else None
    usage = result.get("usage") if isinstance(result.get("usage"), dict) else {}

    def _int(key: str) -> int | None:
        v = usage.get(key)
        return int(v) if isinstance(v, (int, float)) and not isinstance(v, bool) else None

    out.input_tokens = _int("input_tokens")
    out.output_tokens = _int("output_tokens")
    out.cache_read_tokens = _int("cache_read_input_tokens")
    out.cache_write_tokens = _int("cache_creation_input_tokens")
    out.num_turns = int(result["num_turns"]) if isinstance(result.get("num_turns"), int) else None
    model_usage = result.get("modelUsage") if isinstance(result.get("modelUsage"), dict) else {}
    out.usage_breakdown = {"usage": usage, "modelUsage": model_usage,
                           "duration_api_ms": result.get("duration_api_ms"),
                           "result_subtype": result.get("subtype"), "is_error": result.get("is_error")}
    out.usage_source = "cli result event (total_cost_usd, usage, modelUsage)"
    out.answer = str(result.get("result") or "")
    out.message_id = str(result.get("session_id") or "") or None


class BareWorkspaceDriver:
    """Baseline driver: one caged ``claude -p`` process per task, no AIDA system."""

    name = BARE_DRIVER_NAME
    arm = BARE_ARM

    def __init__(
        self,
        *,
        model_id: str = BARE_MODEL,
        effort: str | None = DEFAULT_EFFORT,
        timeout_s: float = DEFAULT_TIMEOUT_MIN * 60,
        max_turns: int = DEFAULT_MAX_TURNS,
        system_prompt: str = NEUTRAL_SYSTEM_PROMPT,
        tools: tuple[str, ...] = BARE_TOOLS,
        require_isolation: bool = True,
        workspace_root: Path | None = None,
        proc_factory: ProcFactory | None = None,
        prepare_fn: Callable[..., AppliedIsolation] = prepare,
        probe_fn: Callable[[AppliedIsolation], dict] = probe,
        guard_factory: Callable[[AppliedIsolation], Any] | None = None,
        pricer: Any = "product",
        tools_venv_path: Any = _DEFAULT,
        tools_probe: Callable[[Path], dict] = describe_tools_python,
        tools_cage_check: Callable[[AppliedIsolation, dict], Any] | None = None,
    ) -> None:
        self.agent_type = BARE_ARM
        self.model_id = model_id
        self.effort = effort
        self.timeout_s = float(timeout_s)
        self.max_turns = int(max_turns)
        self.system_prompt = system_prompt
        self.tools = tuple(tools)
        self.require_isolation = bool(require_isolation)
        self.workspace_root = Path(workspace_root) if workspace_root else Path(
            os.environ.get("WORKSPACE_BASE_PATH") or (ext_bench_root() / "workspaces"))
        self._proc_factory = proc_factory or _default_proc_factory
        self._prepare = prepare_fn
        self._probe = probe_fn
        self._guard_factory = guard_factory or (lambda a: TaskGuard(a.spec, pid_file=a.pid_file))
        self._pricer = product_pricer() if pricer == "product" else pricer
        #: The neutral tools venv (None: no tools Python, a labelled experiment only).
        self.tools_venv: Path | None = (tools_venv() if tools_venv_path is _DEFAULT
                                        else Path(os.path.abspath(os.path.expanduser(str(tools_venv_path))))
                                        if tools_venv_path else None)
        self._tools_cage_check = tools_cage_check or tools_python_through_cage
        self._tools_probe = tools_probe
        self._tools_info: dict | None = None

    def tools_python(self) -> dict | None:
        """The tools venv record (checked once, $0); raises :class:`ToolsPythonError`."""
        if self.tools_venv is None:
            return None
        if self._tools_info is None:
            self._tools_info = self._tools_probe(self.tools_venv)
        return self._tools_info

    # ------------------------------------------------------------------ #

    def build_argv(self, cli_path: str, *, max_turns: int) -> list[str]:
        """The exact CLI command (argv[0] is the cage shim on a paid turn)."""
        argv = [cli_path, "-p", "--setting-sources=", "--output-format", "stream-json", "--verbose",
                "--model", self.model_id]
        if self.effort:
            argv += ["--effort", self.effort]
        argv += [
            "--system-prompt", self.system_prompt,
            "--tools", ",".join(self.tools),
            "--allowedTools", ",".join(self.tools),
            "--disallowedTools", ",".join(WEB_TOOLS),
            "--permission-mode", "bypassPermissions",
            "--strict-mcp-config",
            "--max-turns", str(int(max_turns)),
        ]
        return argv

    def config(self, *, max_turns: int) -> dict[str, Any]:
        """What every bare result records about the driver (beyond the WorkspaceRun fields)."""
        return {"arm": BARE_ARM, "driver": BARE_DRIVER_NAME, "model": self.model_id, "effort": self.effort,
                "system_prompt": self.system_prompt, "tools": list(self.tools),
                "disallowed_tools": list(WEB_TOOLS), "permission_mode": "bypassPermissions",
                "flags": ["--setting-sources=", "--strict-mcp-config"], "env": dict(BARE_ENV),
                "max_turns": int(max_turns), "tools_python": self._tools_info,
                "aida_system": False, "mcp_servers": [], "kb": False, "memory": False, "product_db": False}

    async def preflight(self, spec: IsolationSpec) -> dict[str, Any]:
        """$0 isolation preflight for the bare path, no model call: a bare-shaped workspace,
        the same cage + fail-closed probe as a paid turn, then ``<shim> --version`` through
        the cage. Raises :class:`IsolationError` on any probe failure."""
        workspace = self._new_workspace("_isolation_preflight")
        try:
            tools = self.tools_python()
            applied = self._prepare(self._cage_spec(spec, workspace))
            self._probe(applied)
            launch = await cli_version_through_cage(applied, tools_bin=(tools or {}).get("bin"))
            if not launch.get("ok"):
                raise IsolationError(f"bare CLI did not start through the cage shim: {launch}")
            tools_check = await self._check_tools_in_cage(applied, tools)
            return {**applied.summary(), "cli_launch_through_cage": launch,
                    "tools_python": tools, "tools_python_through_cage": tools_check,
                    "argv_preview": self.build_argv(applied.shim_path, max_turns=self.max_turns)[1:],
                    "driver_config": self.config(max_turns=self.max_turns)}
        finally:
            shutil.rmtree(workspace, ignore_errors=True)

    async def _check_tools_in_cage(self, applied: AppliedIsolation, tools: dict | None) -> dict | None:
        """$0: inside THIS task's cage, ``python3`` is the tools venv and imports every
        required package; raises :class:`ToolsPythonError` (before any model call)."""
        if tools is None:
            return None
        check = await self._tools_cage_check(applied, tools)
        if not check.get("ok"):
            raise ToolsPythonError(f"bare tools python not usable inside the cage: {check}")
        return check

    def _cage_spec(self, spec: IsolationSpec, workspace: Path) -> IsolationSpec:
        """The task's spec with its workspace set and the tools venv read-only (already
        there via ``default_read_only``; a non-default venv path is added here)."""
        ro = list(spec.read_only)
        if self.tools_venv is not None and str(self.tools_venv) not in ro:
            ro.append(str(self.tools_venv))
        return dataclasses.replace(spec, workspace=str(workspace), read_only=ro)

    def _new_workspace(self, task_ref: str) -> Path:
        ws = assert_outside_repo(self.workspace_root / f"extbench-bare-{safe_name(task_ref)[:40]}-{uuid.uuid4().hex[:8]}")
        ws.mkdir(parents=True, exist_ok=False)
        return ws

    async def run(self, *, task_ref: str, prompt: str, starter_files: dict[str, bytes | str],
                  copy_to: Path, isolation: IsolationSpec | None = None,
                  limits: TurnLimits | None = None) -> WorkspaceRun:
        limits = limits or TurnLimits(timeout_s=self.timeout_s)
        timeout_s = float(limits.timeout_s or self.timeout_s)
        max_turns = min(self.max_turns, int(limits.max_turns)) if limits.max_turns else self.max_turns
        out = WorkspaceRun(task_ref=task_ref, agent_type=BARE_ARM, model_requested=self.model_id,
                           effort_requested=self.effort, spend_ceiling_usd=limits.spend_ceiling_usd,
                           max_turns_applied=max_turns, driver=BARE_DRIVER_NAME, arm=BARE_ARM,
                           system_prompt=self.system_prompt, driver_config=self.config(max_turns=max_turns))
        workspace: Path | None = None
        applied: AppliedIsolation | None = None
        guard: Any = None
        proc: Any = None
        t0 = time.monotonic()
        try:
            tools = self.tools_python()  # raises ToolsPythonError ($0, before any model call)
            out.driver_config = {**out.driver_config, "tools_python": tools}
            workspace = self._new_workspace(task_ref)
            seed_files(workspace, starter_files)
            before = {p.relative_to(workspace).as_posix(): p.stat().st_mtime_ns
                      for p in workspace.rglob("*") if p.is_file()}

            # ---- v2 cage: build + $0 fail-closed probe BEFORE any model call ----
            if isolation is not None:
                spec = self._cage_spec(isolation, workspace)
                applied = self._prepare(spec)          # raises IsolationError
                self._probe(applied)                   # raises IsolationError (nothing paid yet)
                tools_cage = await self._check_tools_in_cage(applied, tools)  # raises, $0
                out.isolation = applied.summary()
                out.driver_config = {**out.driver_config, "tools_python_through_cage": tools_cage}
                guard = self._guard_factory(applied)
                guard.__enter__()
            elif self.require_isolation:
                raise IsolationError("no isolation spec for a paid turn (v2 protocol requires the cage)")

            cli_path = applied.shim_path if applied is not None else _uncaged_cli()
            argv = self.build_argv(cli_path, max_turns=max_turns)
            env, dropped = bare_env(tools_bin=(tools or {}).get("bin"))
            if applied is not None:
                env.update(applied.env)
                if tools is not None:
                    env["MPLCONFIGDIR"] = os.path.join(applied.tmp_dir, "matplotlib")
            out.driver_config = {**out.driver_config, "argv": argv[1:], "cli_path": cli_path,
                                 "env_dropped": dropped,
                                 "path_head": env.get("PATH", "").split(os.pathsep)[0]}
            # Execution is the bare arm's only mode: Bash allowed, no read-only guard.
            out.bash_execution_allowed = True
            out.execution_mode = EXECUTION_MODE_EXECUTION
            out.web_tools_denied = list(WEB_TOOLS)
            out.web_tools_enabled = False
            out.mcp_servers = []
            out.effort_applied = self.effort  # passed as --effort (argv recorded above)

            meter = TranscriptMeter(applied.config_dir, self._pricer,
                                    baseline=applied.transcript_baseline) if applied is not None else None
            state: dict[str, Any] = {"ceiling_hit": False}
            stdout_lines: list[str] = []
            stderr_tail: list[str] = []
            proc = await self._proc_factory(argv, str(workspace), env)
            turn = asyncio.ensure_future(self._communicate(proc, prompt, stdout_lines, stderr_tail))
            watcher = asyncio.create_task(watch_turn(turn, meter, guard, limits, state))
            returncode: int | None = None
            try:
                returncode = await asyncio.wait_for(turn, timeout=timeout_s)
            except TimeoutError:
                out.timed_out = True
            except asyncio.CancelledError:
                task = asyncio.current_task()
                if not state["ceiling_hit"] or (task is not None and task.cancelling()):
                    _kill(proc)
                    raise
                out.ceiling_hit = True
                out.ceiling_reason = state.get("ceiling_reason")
            finally:
                watcher.cancel()
                if out.timed_out or out.ceiling_hit:
                    _kill(proc)
            out.wall_s = round(time.monotonic() - t0, 2)
            if meter is not None:
                out.inflight = meter.reading().to_dict()
            if guard is not None:
                guard.release()  # reap every process the turn left BEFORE copy/grade
                out.killed_pids = list(getattr(guard, "killed", []) or [])

            parsed = parse_stream(stdout_lines)
            init = parsed["init"] or {}
            out.tools_fired = parsed["tools_fired"]
            out.model_actual = init.get("model") or None
            out.driver_config["init"] = {k: init.get(k) for k in ("model", "tools", "mcp_servers",
                                                                 "permissionMode", "cwd", "claude_code_version")
                                         if k in init}
            out.driver_config["returncode"] = returncode
            if stderr_tail:
                out.driver_config["stderr_tail"] = "".join(stderr_tail)[-2000:]
            apply_result(out, parsed["result"])
            subtype = (parsed["result"] or {}).get("subtype")
            if parsed["result"] and parsed["result"].get("is_error") and subtype not in _SCORED_STOP_SUBTYPES:
                out.error = f"cli: {subtype}: {str(parsed['result'].get('result') or '')[:300]}"
            if (out.isolation is not None and init.get("cwd")
                    and os.path.realpath(init["cwd"]) != os.path.realpath(str(workspace))):
                out.isolation = {**out.isolation, "applied": False,
                                 "not_applied_reason": f"cli cwd observed {init.get('cwd')!r}"}
            out.network_via_bash_possible, out.network_exposure = network_exposure(
                bash_denied=False, isolation=out.isolation)

            after = {p.relative_to(workspace).as_posix(): p.stat().st_mtime_ns
                     for p in workspace.rglob("*") if p.is_file() and ".claude" not in p.parts}
            out.changed_files = sorted(p for p, m in after.items() if before.get(p) != m)
            out.workspace_copy = str(copy_workspace(workspace, Path(copy_to)))

            if not out.timed_out and not out.ceiling_hit and out.cost_usd is None:
                raise CostAccountingMissing(
                    f"bare turn for {task_ref} finished (rc={returncode}) but the CLI result event carries "
                    "no total_cost_usd (fail closed: spend cannot be attributed)", run=out)
            return out
        except (CostAccountingMissing, IsolationError):
            raise
        except Exception as exc:  # noqa: BLE001 - recorded on the result, never swallowed
            out.wall_s = round(time.monotonic() - t0, 2)
            out.error = f"{type(exc).__name__}: {exc}"
            _kill(proc)
            if guard is not None:
                try:
                    guard.release()
                    out.killed_pids = list(getattr(guard, "killed", []) or [])
                except Exception:  # noqa: BLE001
                    pass
            if workspace is not None and workspace.exists() and out.workspace_copy is None:
                try:
                    out.workspace_copy = str(copy_workspace(workspace, Path(copy_to)))
                except Exception:  # noqa: BLE001
                    pass
            return out
        finally:
            try:
                if guard is not None:
                    guard.__exit__(None, None, None)  # reap + mode restore + manifest clear
            finally:
                if workspace is not None and workspace.exists():
                    shutil.rmtree(workspace, ignore_errors=True)

    @staticmethod
    async def _communicate(proc: Any, prompt: str, stdout_lines: list[str], stderr_tail: list[str]) -> int:
        """Feed the prompt on stdin, collect stdout lines as they stream, wait for exit."""
        try:
            proc.stdin.write(prompt.encode())
            await proc.stdin.drain()
            proc.stdin.close()

            async def _drain_err() -> None:
                while True:
                    chunk = await proc.stderr.readline()
                    if not chunk:
                        return
                    stderr_tail.append(chunk.decode(errors="replace"))
                    del stderr_tail[:-50]

            err_task = asyncio.create_task(_drain_err())
            while True:
                line = await proc.stdout.readline()
                if not line:
                    break
                stdout_lines.append(line.decode(errors="replace"))
            await err_task
            return await proc.wait()
        except asyncio.CancelledError:
            _kill(proc)
            raise


def _kill(proc: Any) -> None:
    """Kill the CLI's process group (start_new_session) and the process itself."""
    if proc is None or getattr(proc, "returncode", None) is not None:
        return
    pid = getattr(proc, "pid", None)
    try:
        if pid:
            os.killpg(pid, signal.SIGKILL)
    except (ProcessLookupError, PermissionError, OSError):
        pass
    try:
        proc.kill()
    except (ProcessLookupError, OSError, AttributeError):
        pass


def _uncaged_cli() -> str:
    """Only reachable with ``require_isolation=False`` (tests / a labelled uncaged experiment)."""
    from pdrl_bench.ext_common.isolation import find_real_cli

    return find_real_cli()


async def tools_python_through_cage(applied: AppliedIsolation, tools: dict, *,
                                    timeout_s: float = 120.0, env: dict[str, str] | None = None) -> dict:
    """$0 preflight check: inside the task's Seatbelt profile with the agent's env (the bare
    env by default; the product arms pass theirs), ``python3`` resolves to the tools venv
    and imports every :data:`TOOLS_REQUIRED` package."""
    if env is None:
        env, _dropped = bare_env(tools_bin=tools.get("bin"))
        env.update(applied.env)
    code = "import sys, " + ", ".join(TOOLS_REQUIRED) + "; print(sys.prefix)"
    proc = await asyncio.create_subprocess_exec(
        SANDBOX_EXEC, "-f", applied.profile_path, "/bin/sh", "-c", f'command -v python3 && command -v python && python3 -c "{code}" && python -c "{code}"',
        cwd=applied.spec.workspace, env=env, stdin=asyncio.subprocess.DEVNULL,
        stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.PIPE)
    try:
        so, se = await asyncio.wait_for(proc.communicate(), timeout=timeout_s)
    except TimeoutError:
        _kill(proc)
        return {"ok": False, "error": "timeout"}
    return {**tools_cage_verdict(so.decode(errors="replace"), proc.returncode, tools),
            "stderr": se.decode(errors="replace").strip()[-400:]}


def tools_cage_verdict(stdout: str, returncode: int | None, tools: dict) -> dict:
    """Judge the in-cage check's output: ``python3`` / ``python`` resolve to the tools
    venv's bin AND each one's ``sys.prefix`` IS the tools venv (a wrapper script at that
    path launching another interpreter fails here)."""
    lines = stdout.strip().splitlines() + ["", "", "", ""]
    resolved, resolved_py, prefix3, prefix = lines[:4]
    venv = os.path.realpath(tools.get("venv") or os.path.dirname(tools["bin"]))
    same = lambda p: bool(p) and os.path.realpath(p) == venv  # noqa: E731
    return {"ok": (returncode == 0 and resolved == os.path.join(tools["bin"], "python3")
                   and resolved_py == os.path.join(tools["bin"], "python") and same(prefix3) and same(prefix)),
            "returncode": returncode, "python3_resolves_to": resolved, "python_resolves_to": resolved_py,
            "python3_prefix": prefix3, "python_prefix": prefix}


async def cli_version_through_cage(applied: AppliedIsolation, *, timeout_s: float = 60.0,
                                   tools_bin: str | None = None) -> dict:
    """$0 launch check for the isolation preflight: ``<shim> --version`` inside the cage
    (no prompt, no model call). Proves the bare CLI starts through the wrapper."""
    env, _dropped = bare_env(tools_bin=tools_bin)
    env.update(applied.env)
    proc = await asyncio.create_subprocess_exec(
        applied.shim_path, "--version", cwd=applied.spec.workspace, env=env,
        stdin=asyncio.subprocess.DEVNULL, stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.PIPE)
    try:
        so, se = await asyncio.wait_for(proc.communicate(), timeout=timeout_s)
    except TimeoutError:
        _kill(proc)
        return {"ok": False, "error": "timeout"}
    return {"ok": proc.returncode == 0, "returncode": proc.returncode,
            "stdout": so.decode(errors="replace").strip()[-200:],
            "stderr": se.decode(errors="replace").strip()[-400:]}


__all__ = [
    "BARE_ARM", "BARE_DRIVER_NAME", "BARE_ENV", "BARE_MODEL", "BARE_TOOLS", "TOOLS_REQUIRED",
    "BareWorkspaceDriver", "NEUTRAL_SYSTEM_PROMPT", "ToolsPythonError", "apply_result", "bare_env",
    "cli_version_through_cage", "describe_tools_python", "parse_stream", "product_tools_env",
    "tools_cage_verdict", "tools_python_through_cage",
]
