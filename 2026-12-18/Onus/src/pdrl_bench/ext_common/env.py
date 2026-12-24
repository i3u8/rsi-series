"""Paths and environment for the external-benchmark leg (scratch, never the repo).

Everything a benchmark run touches on disk -- cloned upstream repos, the sky130
PDK, the grader venv, per-task workspace copies and run JSON -- lives under
``EXT_BENCH_ROOT`` (outside the git checkout). The repo holds only adapter code,
pinned commit SHAs and aggregate results; :func:`assert_outside_repo` is the
guard every writer calls so benchmark content can never land in the tree.

Standalone: stdlib only, no ``app.*``.
"""
from __future__ import annotations

import os
import re
import threading
from pathlib import Path

#: Held by every in-process change of ``os.environ`` made while tries may overlap
#: (pdrl_loop.adapters.ext._SharedEnv) and by :func:`environ_snapshot`, so a copy of the env
#: taken on another thread never iterates a dict that is changing size.
ENV_LOCK = threading.RLock()


def environ_snapshot() -> dict[str, str]:
    """A consistent copy of ``os.environ`` (see ENV_LOCK)."""
    with ENV_LOCK:
        return dict(os.environ)


#: Default scratch root (upstream clones, PDK, grader venvs). Override with EXT_BENCH_ROOT.
DEFAULT_EXT_BENCH_ROOT = "~/pdrl-ext-bench"

#: Repo root (src/pdrl_bench/ext_common/env.py -> the checkout), used only to refuse writes
#: inside the checkout. Override with PDRL_REPO_ROOT (e.g. for a non-editable install).
REPO_ROOT = Path(
    os.environ.get("PDRL_REPO_ROOT") or Path(__file__).resolve().parents[3]
).expanduser().resolve()


def ext_bench_root() -> Path:
    return Path(os.environ.get("EXT_BENCH_ROOT", DEFAULT_EXT_BENCH_ROOT)).expanduser()


def runs_root() -> Path:
    return ext_bench_root() / "runs"


def src_root() -> Path:
    """Where adapters clone upstream benchmark repos at their pinned commit."""
    return ext_bench_root() / "src"


def pdk_root() -> Path:
    return Path(os.environ.get("PDK_ROOT", str(ext_bench_root() / "pdk"))).expanduser()


def sky130_spice_lib() -> Path:
    """The ngspice model library for sky130A (``.lib <this> tt``)."""
    return pdk_root() / "sky130A" / "libs.tech" / "ngspice" / "sky130.lib.spice"


def bench_python() -> Path:
    """Python of the grader venv (PySpice, cocotb, numpy...). Graders that need
    those packages run as a subprocess of this interpreter, so the backend's uv
    env (which runs the agent) never has to carry benchmark dependencies."""
    return Path(os.environ.get("EXT_BENCH_PYTHON", str(ext_bench_root() / "venv" / "bin" / "python")))


#: Env var naming the bare arm's neutral scientific Python venv (default
#: ``$EXT_BENCH_ROOT/venv_tools``).
TOOLS_VENV_ENV = "EXT_BENCH_TOOLS_VENV"


def tools_venv() -> Path:
    """The NEUTRAL scientific Python the bare arm's agent gets on PATH (numpy, scipy,
    matplotlib, pandas only; no AIDA package, not the backend venv, not the grader venv).
    Read-only inside the cage. Override with ``EXT_BENCH_TOOLS_VENV``. Always absolute:
    the bare CLI runs in a task workspace, where a relative ``PATH`` entry would point
    elsewhere."""
    raw = os.environ.get(TOOLS_VENV_ENV) or str(ext_bench_root() / "venv_tools")
    return Path(os.path.abspath(os.path.expanduser(raw)))


def assert_outside_repo(path: Path) -> Path:
    """Fail closed if ``path`` resolves inside the git checkout.

    Benchmark task text, netlists, solutions and testbenches must never enter the
    repo (canary / contamination rule); every on-disk writer in ext_common goes
    through this guard.
    """
    p = Path(path).expanduser().resolve()
    try:
        p.relative_to(REPO_ROOT)
    except ValueError:
        return p
    raise RuntimeError(
        f"refusing to write benchmark material inside the repo ({p} is under {REPO_ROOT}); "
        "use EXT_BENCH_ROOT (outside the checkout)"
    )


_SAFE = re.compile(r"[^A-Za-z0-9._-]+")


def safe_name(s: str) -> str:
    """A filesystem-safe slug for a task ref / run id."""
    out = _SAFE.sub("_", s).strip("._")
    return out[:120] or "x"

