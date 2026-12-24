"""Logging and tracking contract for every run (debugging and retrieval).

run_id  = <dataset>-<attempt>-<code hash>   (code hash: 7 hex of sha256 over the package)
run dir = <runs_root>/<run_id>/             (mirrored VM -> Mac after EVERY stage)

Files the Tracker owns in the run dir:
  manifest.json      identity + config: run_id, dataset, attempt, loop code hash, model ids, effort,
                     thinking mode, routes (per stage), harness name+hash, split ids + sha256,
                     VM name/zone/machine type, start/end UTC, final status (rewritten as it changes)
  events.jsonl       one line per stage start/end: status, error class + message + traceback path,
                     cost and tokens of the stage
  calls.jsonl        one line per model call: stage, kind, role, model, input / cache-read /
                     cache-write / output / thinking tokens, cost, latency, request id, is_total.
                     kind=agent_msg: one API message of an agent run; kind=agent_run: that run's
                     TOTAL (is_total=true when its messages are also logged, so it is not
                     counted twice); kind=llm: one judge / fixer call. A plain sum over the rows
                     with is_total=false is correct (sum_calls); is_total rows carry the
                     metered per-run cost.
  stage_markers.log  "PDRL_STAGE_DONE <stage> <status> <utc>" lines (the Mac follower syncs on each)
  errors/            full tracebacks (paths referenced from events.jsonl)
and appends one line per finished run to <runs_root>/index.jsonl (run_id, dataset, status, cost, path).
"""

from __future__ import annotations

import fcntl
import hashlib
import json
import os
import platform
import re
import shlex
import socket
import subprocess
import sys
import threading
import time
import traceback
from pathlib import Path

from pdrl_loop.util import append_jsonl, now, write_json

PKG_ROOT = Path(__file__).resolve().parent
TOKEN_KEYS = ("input", "cache_read", "cache_write", "output", "thinking")


def code_hash(root: Path = PKG_ROOT, n: int = 7) -> str:
    """Short git-like hash of the loop code (every .py/.json/.sh in the package)."""
    h = hashlib.sha256()
    for p in sorted(root.rglob("*")):
        if (
            p.is_file()
            and p.suffix in (".py", ".json", ".sh")
            and "__pycache__" not in p.parts
        ):
            h.update(
                p.relative_to(root).as_posix().encode() + b"\0" + p.read_bytes() + b"\0"
            )
    return h.hexdigest()[:n]


#: Grader files hashed into ``grader_hash`` (not the run id's loop code hash: the VM checks
#: that one against the shipped loop alone).
_GRADER_SUFFIXES = (".py", ".json", ".sh", ".sv", ".v", ".tsv", ".yaml", ".yml", ".txt")


def grader_hash(dirs: list[Path], n: int = 7) -> str | None:
    """Short hash of the benchmark adapter / grader code a run graded with (every grader
    source file under ``dirs``; tests and caches excluded). None when no dir exists."""
    h = hashlib.sha256()
    seen = False
    for d in sorted(Path(x) for x in dirs):
        if not d.is_dir():
            continue
        for p in sorted(d.rglob("*")):
            rel = p.relative_to(d)
            if (
                p.is_file()
                and p.suffix in _GRADER_SUFFIXES
                and "__pycache__" not in rel.parts
                and "tests" not in rel.parts
            ):
                seen = True
                h.update(
                    (d.name + "/" + rel.as_posix()).encode()
                    + b"\0"
                    + p.read_bytes()
                    + b"\0"
                )
    return h.hexdigest()[:n] if seen else None


def grader_record(ds, loop_hash: str | None = None) -> dict | None:
    """manifest ``grader``: the adapter / grader dirs the dataset grades with, their hash, and
    the loop + grader hash together (``code_hash_full``)."""
    f = getattr(ds, "grader_dirs", None)
    dirs = [Path(x) for x in (f() if callable(f) else [])]
    if not dirs:
        return None
    gh = grader_hash(dirs)
    full = (
        hashlib.sha256(f"{loop_hash}:{gh}".encode()).hexdigest()[:7]
        if loop_hash and gh
        else None
    )
    return {"dirs": [str(d) for d in dirs], "grader_hash": gh, "code_hash_full": full}


def dataset_slug(adapter: str) -> str:
    kind, _, name = adapter.partition(":")
    return re.sub(r"[^a-z0-9]+", "-", (name or kind).lower()).strip("-") or "dataset"


def next_attempt(runs_root: Path, slug: str) -> int:
    best = 0
    if Path(runs_root).is_dir():
        for p in Path(runs_root).iterdir():
            m = re.fullmatch(re.escape(slug) + r"-(\d+)-[0-9a-f]{7}", p.name)
            if m:
                best = max(best, int(m.group(1)))
    return best + 1


def make_run_id(slug: str, attempt: int, chash: str) -> str:
    return f"{slug}-{attempt}-{chash}"


def vm_info() -> dict:
    """VM identity from the env the fleet scripts write (box_env.sh); local otherwise."""
    name = os.environ.get("PDRL_VM_NAME")
    if name:
        return {
            "name": name,
            "zone": os.environ.get("PDRL_VM_ZONE"),
            "machine_type": os.environ.get("PDRL_VM_MACHINE_TYPE"),
            "project": os.environ.get("PDRL_VM_PROJECT"),
            "host": socket.gethostname(),
            "kind": "gce",
        }
    return {
        "name": socket.gethostname(),
        "zone": "local",
        "machine_type": platform.machine(),
        "project": None,
        "host": socket.gethostname(),
        "kind": "local",
    }


def _git(repo: Path, *args: str) -> subprocess.CompletedProcess | None:
    try:
        return subprocess.run(
            ["git", "-C", str(repo), *args],
            capture_output=True,
            text=True,
            timeout=10,
            stdin=subprocess.DEVNULL,
        )
    except (OSError, subprocess.SubprocessError):
        return None


def git_sha(repo: Path) -> str | None:
    p = _git(repo, "rev-parse", "HEAD")
    return (p.stdout.strip() or None) if p and p.returncode == 0 else None


#: The tree a run's code comes from (loop + benchmark adapters + configs): ``dirty`` is scoped
#: to it, so an untracked file elsewhere in the repo (a draft at the root) does not flag a run.
DIRTY_SCOPE = "src"


def _save_dirty_state(run_dir: Path | None, diff: str, status: str) -> dict:
    """Archive the uncommitted state into ``<run_dir>/repo_state/`` (diff + porcelain)."""
    if run_dir is None:
        return {}
    d = Path(run_dir) / "repo_state"
    d.mkdir(parents=True, exist_ok=True)
    (d / "diff.patch").write_text(diff)
    (d / "status.txt").write_text(status)
    return {
        "diff_path": str(d / "diff.patch"),
        "diff_sha256": hashlib.sha256(diff.encode()).hexdigest(),
        "status_path": str(d / "status.txt"),
        "status": status.splitlines()[:200],
    }


def repo_info(repo: Path, run_dir: Path | None = None) -> dict:
    """The repo the run used: HEAD sha + ``dirty`` (uncommitted or untracked changes under
    ``src/``, DIRTY_SCOPE) + ``dirty_repo`` (anywhere in the repo). When ``dirty``,
    ``git diff HEAD`` and ``git status --porcelain`` of the scope are saved in the run dir
    (``repo_state/``) and their paths recorded, so the exact code can be rebuilt.

    On a fleet VM the repo tree is shipped without .git, so the Mac launcher records the
    shipped checkout's sha/dirty in PDRL_REPO_SHA / PDRL_REPO_DIRTY / PDRL_REPO_DIRTY_REPO and
    ships the diff and status as PDRL_REPO_DIFF / PDRL_REPO_STATUS (fleet/common.sh
    ship_run_code); those win. Locally they come from ``git`` on ``repo``."""
    env_sha = os.environ.get("PDRL_REPO_SHA")
    if env_sha:
        d = os.environ.get("PDRL_REPO_DIRTY")
        dr = os.environ.get("PDRL_REPO_DIRTY_REPO")
        out = {
            "path": str(repo),
            "git_sha": env_sha,
            "dirty": None if d is None else d == "1",
            "dirty_scope": DIRTY_SCOPE,
            "dirty_repo": None if dr is None else dr == "1",
            "source": "env PDRL_REPO_SHA (fleet launch)",
            # the loop + adapters (src/) ship from the working tree, checked by the code
            # hash on the VM; their uncommitted diff is ``dirty`` (fleet/common.sh)
            "shipped_from": os.environ.get("PDRL_SHIPPED_FROM"),
            "shipped_tree_sha256": os.environ.get("PDRL_SHIPPED_TREE_SHA256"),
        }
        if out["dirty"]:
            texts = []
            for k in ("PDRL_REPO_DIFF", "PDRL_REPO_STATUS"):
                f = os.environ.get(k)
                texts.append(
                    Path(f).read_text(errors="replace")
                    if f and Path(f).is_file()
                    else ""
                )
            out.update(_save_dirty_state(run_dir, *texts))
        return out
    sha = git_sha(repo)
    dirty = dirty_repo = None
    extra: dict = {}
    if sha:
        p = _git(repo, "status", "--porcelain")
        if p and p.returncode == 0:
            dirty_repo = bool(p.stdout.strip())
        ps = _git(repo, "status", "--porcelain", "--", DIRTY_SCOPE)
        if ps and ps.returncode == 0:
            dirty = bool(ps.stdout.strip())
            if dirty:
                pd = _git(repo, "diff", "HEAD", "--", DIRTY_SCOPE)
                extra = _save_dirty_state(
                    run_dir, pd.stdout if pd and pd.returncode == 0 else "", ps.stdout
                )
    return {
        "path": str(repo),
        "git_sha": sha,
        "dirty": dirty,
        "dirty_scope": DIRTY_SCOPE,
        "dirty_repo": dirty_repo,
        "source": "git" if sha else "unavailable",
        **extra,
    }


def norm_tokens(t: dict | None) -> dict:
    t = t or {}
    return {
        "input": t.get("input"),
        "cache_read": t.get("cache_read"),
        "cache_write": t.get("cache_write"),
        "output": t.get("output"),
        "thinking": t.get("thinking", t.get("reasoning")),
    }


def add_tokens(acc: dict, t: dict) -> None:
    for k in TOKEN_KEYS:
        v = t.get(k)
        if isinstance(v, (int, float)):
            acc[k] = acc.get(k, 0) + v


class Tracker:
    def __init__(
        self,
        run_dir: Path,
        run_id: str,
        *,
        runs_root: Path | None = None,
        mirror_to: Path | None = None,
        stage_hook: str | None = None,
        index_path: Path | None = None,
        echo_markers: bool = True,
    ) -> None:
        self.dir = Path(run_dir)
        self.dir.mkdir(parents=True, exist_ok=True)
        self.run_id = run_id
        self.runs_root = runs_root
        self.mirror_to = Path(mirror_to) if mirror_to else None
        self.stage_hook = stage_hook
        self.index_path = index_path
        self.echo = echo_markers
        self.manifest_path = self.dir / "manifest.json"
        self.events_path = self.dir / "events.jsonl"
        self.calls_path = self.dir / "calls.jsonl"
        self.markers_path = self.dir / "stage_markers.log"
        self.stage = None
        self._stage_t0 = None
        self._stage_tokens: dict = {}
        self._stage_calls = 0
        self._stage_cost0 = 0.0
        self._lock = threading.Lock()
        self.manifest = (
            json.loads(self.manifest_path.read_text())
            if self.manifest_path.is_file()
            else {}
        )
        self.sync_log: list[dict] = []

    # ---- manifest ------------------------------------------------------------
    def update_manifest(self, **kw) -> None:
        with self._lock:
            self.manifest.update(kw)
            self.manifest["run_id"] = self.run_id
            self.manifest["updated_utc"] = now()
            write_json(self.manifest_path, self.manifest)

    # ---- events --------------------------------------------------------------
    def event(self, **ev) -> None:
        append_jsonl(self.events_path, {"t": now(), "run_id": self.run_id, **ev})

    def stage_start(self, stage: str, spent_usd: float) -> None:
        self.stage = stage
        self._stage_t0 = time.monotonic()
        self._stage_tokens = {}
        self._stage_calls = 0
        self._stage_cost0 = spent_usd
        self.event(
            stage=stage,
            phase="start",
            status="running",
            spent_usd_before=round(spent_usd, 6),
        )

    def write_traceback(self, stage: str, exc: BaseException) -> str:
        p = (
            self.dir
            / "errors"
            / f"{stage}-{time.strftime('%Y%m%dT%H%M%SZ', time.gmtime())}.txt"
        )
        p.parent.mkdir(parents=True, exist_ok=True)
        from pdrl_loop.util import mask_secrets

        with self._lock:  # parallel tries can fail in the same second: never overwrite one
            n = 1
            while p.exists():
                n += 1
                p = p.with_name(f"{p.stem.split('__')[0]}__{n}.txt")
            p.touch()
        p.write_text(
            mask_secrets(
                "".join(traceback.format_exception(type(exc), exc, exc.__traceback__))
            )
        )
        return str(p)

    def stage_end(
        self,
        stage: str,
        status: str,
        spent_usd: float,
        *,
        error: BaseException | None = None,
        traceback_path: str | None = None,
        note: str | None = None,
    ) -> None:
        from pdrl_loop.util import mask_secrets

        ev = {
            "stage": stage,
            "phase": "end",
            "status": status,
            "wall_s": round(time.monotonic() - (self._stage_t0 or time.monotonic()), 3),
            "cost_usd": round(spent_usd - self._stage_cost0, 6),
            "spent_usd_after": round(spent_usd, 6),
            "tokens": dict(self._stage_tokens),
            "n_calls": self._stage_calls,
            "error_class": None,
            "error_message": None,
            "traceback_path": traceback_path,
        }
        if error is not None:
            ev["error_class"] = (
                getattr(error, "error_class", None) or type(error).__name__
            )
            ev["error_message"] = mask_secrets(str(error))[:2000]
            ev["traceback_path"] = traceback_path or getattr(
                error, "traceback_path", None
            )
        if note:
            ev["note"] = note
        self.event(**ev)
        self.after_stage(stage, status)
        self.stage = None

    # ---- calls ---------------------------------------------------------------
    def call(
        self,
        *,
        kind: str,
        role: str,
        model: str | None,
        tokens: dict | None,
        cost_usd: float | None,
        latency_s: float | None,
        request_id: str | None,
        stage: str | None = None,
        is_total: bool = False,
        **extra,
    ) -> None:
        """``is_total``: this row totals other rows already in calls.jsonl (an agent_run whose
        agent_msg rows were logged); sums skip it so a plain sum is never double counted."""
        t = norm_tokens(tokens)
        rec = {
            "t": now(),
            "run_id": self.run_id,
            "stage": stage or self.stage,
            "kind": kind,
            "role": role,
            "model": model,
            "is_total": bool(is_total),
            "input_tokens": t["input"],
            "cache_read_tokens": t["cache_read"],
            "cache_write_tokens": t["cache_write"],
            "output_tokens": t["output"],
            "thinking_tokens": t["thinking"],
            "cost_usd": cost_usd,
            "latency_s": latency_s,
            "request_id": request_id,
            **extra,
        }
        append_jsonl(self.calls_path, rec)
        if not is_total:
            with self._lock:
                self._stage_calls += 1
                add_tokens(self._stage_tokens, t)

    # ---- sync ----------------------------------------------------------------
    def after_stage(self, stage: str, status: str) -> None:
        line = f"PDRL_STAGE_DONE {stage} {status} {now()}"
        with open(self.markers_path, "a") as f:
            f.write(line + "\n")
        # A sync problem (hook timeout, no rsync on the host, ...) is recorded in sync_log and
        # sync.jsonl, never raised: after_stage runs outside Loop.run's try, so an exception here
        # would skip the final results and leave the manifest "running".
        if self.mirror_to:
            try:
                self.mirror()
            except Exception as exc:  # noqa: BLE001
                self._sync_error("mirror", stage, exc)
        if self.stage_hook:
            try:
                self._run_stage_hook(stage, status)
            except Exception as exc:  # noqa: BLE001
                self._sync_error("stage_hook", stage, exc)
        if self.echo:
            print(line, flush=True)

    #: wall limit of the per-stage hook (seconds)
    HOOK_TIMEOUT_S = 600

    def _sync_error(self, what: str, stage: str, exc: BaseException) -> None:
        rec = {
            "t": now(),
            "stage": stage,
            what: "error",
            "error": f"{type(exc).__name__}: {exc}"[:300],
        }
        self.sync_log.append(rec)
        try:
            append_jsonl(self.dir / "sync.jsonl", rec)
        except OSError:
            pass

    def _run_stage_hook(self, stage: str, status: str) -> None:
        if self.stage_hook:
            env = {
                **os.environ,
                "PDRL_RUN_DIR": str(self.dir),
                "PDRL_RUN_ID": self.run_id,
                "PDRL_STAGE": stage,
                "PDRL_STAGE_STATUS": status,
            }
            cp = subprocess.run(
                self.stage_hook,
                shell=True,
                env=env,
                capture_output=True,
                text=True,
                timeout=self.HOOK_TIMEOUT_S,
                stdin=subprocess.DEVNULL,
            )
            self.sync_log.append({"stage": stage, "hook_rc": cp.returncode, "t": now()})

    def mirror(self) -> dict:
        self.mirror_to.mkdir(parents=True, exist_ok=True)
        cmd = ["rsync", "-a", f"{self.dir}/", f"{self.mirror_to}/"]
        t0 = time.monotonic()
        cp = subprocess.run(
            cmd, capture_output=True, text=True, timeout=1800, stdin=subprocess.DEVNULL
        )
        rec = {
            "t": now(),
            "cmd": " ".join(shlex.quote(c) for c in cmd),
            "rc": cp.returncode,
            "s": round(time.monotonic() - t0, 2),
            "stderr": cp.stderr[-300:],
        }
        self.sync_log.append(rec)
        append_jsonl(self.dir / "sync.jsonl", rec)
        if cp.returncode == 0:  # copy the sync line itself too
            subprocess.run(
                [
                    "rsync",
                    "-a",
                    f"{self.dir}/sync.jsonl",
                    f"{self.mirror_to}/sync.jsonl",
                ],
                capture_output=True,
                timeout=120,
                stdin=subprocess.DEVNULL,
            )
        return rec


CALL_TOKEN_FIELDS = {
    "input": "input_tokens",
    "cache_read": "cache_read_tokens",
    "cache_write": "cache_write_tokens",
    "output": "output_tokens",
    "thinking": "thinking_tokens",
}


def sum_calls(path: Path, *, stage: str | None = None) -> dict:
    """Sum calls.jsonl correctly: tokens and n over rows with is_total false (per-message
    rows + judge/fixer calls + agent runs without a message breakdown); ``cost_usd_metered``
    over the rows that carry the metered cost (agent_run rows, which are per-run totals, and
    llm rows). Rows written before is_total existed: agent_run is treated as a total when the
    same run_id_short has agent_msg rows."""
    from pdrl_loop.util import read_jsonl

    rows = [
        r for r in read_jsonl(Path(path)) if stage is None or r.get("stage") == stage
    ]
    msg_runs = {r.get("run_id_short") for r in rows if r.get("kind") == "agent_msg"}

    def total(r):
        if "is_total" in r:
            return bool(r["is_total"])
        return r.get("kind") == "agent_run" and r.get("run_id_short") in msg_runs

    tok, n, cost_rows, cost_metered = {}, 0, 0.0, 0.0
    for r in rows:
        if r.get("kind") in ("agent_run", "llm"):
            cost_metered += float(r.get("cost_usd") or 0)
        if total(r):
            continue
        n += 1
        cost_rows += float(r.get("cost_usd") or 0)
        for k, f in CALL_TOKEN_FIELDS.items():
            if isinstance(r.get(f), (int, float)):
                tok[k] = tok.get(k, 0) + r[f]
    return {
        "n_rows": len(rows),
        "n_counted": n,
        "tokens": tok,
        "cost_usd_metered": round(cost_metered, 6),
        "cost_usd_rows": round(cost_rows, 6),
    }


def index_append(index_path: Path, rec: dict) -> None:
    """Append one line per run (flock: several runs may finish at once)."""
    index_path = Path(index_path)
    index_path.parent.mkdir(parents=True, exist_ok=True)
    with open(index_path, "a") as f:
        fcntl.flock(f, fcntl.LOCK_EX)
        try:
            f.write(json.dumps(rec, default=str) + "\n")
        finally:
            fcntl.flock(f, fcntl.LOCK_UN)


def index_record(run_dir: Path, path_for_index: str | None = None) -> dict:
    run_dir = Path(run_dir)
    m = (
        json.loads((run_dir / "manifest.json").read_text())
        if (run_dir / "manifest.json").is_file()
        else {}
    )
    return {
        "t": now(),
        "run_id": m.get("run_id") or run_dir.name,
        "dataset": m.get("dataset"),
        "status": m.get("status"),
        "cost_usd": m.get("spent_usd"),
        "fake_model": m.get("fake_model"),
        "stages_done": m.get("stages_done"),
        "start_utc": m.get("start_utc"),
        "end_utc": m.get("end_utc"),
        "vm": (m.get("vm") or {}).get("name"),
        "path": path_for_index or str(run_dir),
    }


# ---- per-call parsing of agent transcripts (CLI stream-json or session JSONL) -------------
def _ts(s: str | None) -> float | None:
    if not s:
        return None
    try:
        from datetime import datetime

        return datetime.fromisoformat(s.replace("Z", "+00:00")).timestamp()
    except ValueError:
        return None


def agent_calls_from_lines(lines: list[str]) -> list[dict]:
    """One record per API message: id, request id, model, usage (incl. thinking), latency estimate
    (assistant timestamp minus the previous entry's, session JSONL only)."""
    out: dict[str, dict] = {}
    order: list[str] = []
    prev_ts = None
    for ln in lines:
        try:
            d = json.loads(ln)
        except ValueError:
            continue
        ts = _ts(d.get("timestamp"))
        if d.get("type") == "assistant":
            m = d.get("message") or {}
            mid = m.get("id") or d.get("uuid")
            u = m.get("usage") or {}
            if not mid:
                continue
            otd = u.get("output_tokens_details") or {}
            rec = {
                "message_id": mid,
                "request_id": d.get("requestId"),
                "model": m.get("model"),
                "tokens": {
                    "input": u.get("input_tokens"),
                    "cache_read": u.get("cache_read_input_tokens"),
                    "cache_write": u.get("cache_creation_input_tokens"),
                    "output": u.get("output_tokens"),
                    "thinking": otd.get("thinking_tokens"),
                },
                "latency_s": round(ts - prev_ts, 3)
                if (ts and prev_ts and mid not in out)
                else None,
                "sidechain": bool(d.get("isSidechain")),
            }
            if mid not in out:
                order.append(mid)
                out[mid] = rec
            else:
                old = out[mid]
                if (rec["tokens"]["output"] or 0) >= (old["tokens"]["output"] or 0):
                    rec["latency_s"] = old["latency_s"]
                    rec["request_id"] = rec["request_id"] or old["request_id"]
                    out[mid] = rec
        if ts and d.get("type") == "user":
            prev_ts = ts  # latency is measured from the last user / tool_result entry
    return [out[k] for k in order]


def price_call(model: str | None, t: dict, prices: dict) -> float | None:
    from pdrl_loop.cost import usd

    if not model:
        return None
    key = next((k for k in prices if model == k or model.startswith(k)), None)
    if key is None:
        return None
    return usd(
        key,
        uncached_in=t.get("input") or 0,
        cache_read=t.get("cache_read") or 0,
        cache_write=t.get("cache_write") or 0,
        out=t.get("output") or 0,
        prices=prices,
    )


def argv_for_manifest(argv: list[str]) -> list[str]:
    """The command line with any long free text shortened (no secrets are passed on argv)."""
    return [a if len(a) < 300 else a[:120] + f"...[{len(a)} chars]" for a in argv]


def python_info() -> dict:
    return {
        "python": platform.python_version(),
        "platform": sys.platform,
        "node": platform.node(),
    }
