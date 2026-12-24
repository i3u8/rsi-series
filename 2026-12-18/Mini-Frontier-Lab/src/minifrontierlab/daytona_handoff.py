# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# This source code is licensed under the MIT license found in the
# LICENSE file in the root directory of this source tree.

"""Harbor's Daytona environment, with seven things a long run of this benchmark needs and Harbor does not do.

    harbor run -e minifrontierlab.daytona_handoff:DaytonaHandoff --ek direct_handoff=true ...

**A launcher that waits out a network fault.** While a command runs in a sandbox, Harbor asks for its state every
second and gives the whole run up after three failed calls, a few seconds without the network, although the sandbox
works on. Here a lost connection is asked again for as long as Daytona keeps the sandbox without contact
(`auto_stop_interval_mins`). Each such call also has a two-minute limit: without one, a call that was in the air when
the network went waits for ever on its dead connection.

**Set-up variables.** `init_env` names launcher variables (a signed link to a task's hosted input, for example)
that only the task's set-up check gets. Their values go into a file in the sandbox that is removed once set-up ends: not
into a command line, a log, or the agent's commands.

**NCCL settings.** Every sandbox with GPUs gets NCCL_CUMEM_ENABLE=0 and NCCL_NVLS_ENABLE=0 in its environment, the
agent's and the grader's alike. The tasks leave these to the platform, and they were calibrated with them: without
them a multi-GPU job on a Daytona sandbox can run slowly or hang.

**A sandbox without a GPU, beside a pool of GPU machines.** A pool with GPU machines only never starts a sandbox
that asks for no GPU, a task's separate CPU grader for example. With `holder_target` set, such a sandbox is made in
that region; the sandboxes with GPUs stay in the launcher's (`DAYTONA_TARGET`).

**A sandbox that Daytona fails to make is asked for again.** When Daytona answers a creation with a server error, or
cancels an image build that none of its machines took, Harbor tries twice more within seconds and then gives the trial
up; for the grader's sandbox that loses the solution that has just run. Here such a creation is asked for again every
two minutes, for three hours from the first failure. A build that fails by itself is not tried again. The holder
sandbox, below, is asked for in the same way.

**Large deliveries, passed from machine to machine.**

Harbor passes what an agent delivers through the machine that launched the trial: it downloads every declared
artifact, and uploads it again once the separate grader's sandbox exists. For a model that is tens of gigabytes
twice through the launcher's network and disk, and a folder is first gzipped inside the sandbox under a fixed
10-minute limit, which a folder of more than about 18 GB does not meet.

With `direct_handoff` on, a declared artifact of `direct_min_mb` or more never reaches the launcher.
sandbox_tools/handoff.py does the work inside the sandboxes:

1. In the agent's sandbox the artifact is packed into a plain tar (handoff.py pack) and served over HTTP.
2. A small CPU sandbox, the holder, downloads the tar through a signed Daytona link, in parallel byte ranges, and
   checks its sha256. The agent's sandbox can then be deleted, as Harbor does before it asks for the grader's.
3. On the launcher only a marker is written where the artifact would have been.
4. When Harbor uploads that marker to the grader's sandbox, the sandbox downloads the tar from the holder instead,
   checks it, and unpacks it read-only at the artifact's own path.

The holder is deleted when the delivery is graded (with `keep_holder` it stays). When the trial stops before that, or
the grading breaks and leaves no reward, the holder stays until its own limit (`holder_ttl_min`, a day), and
`mfl regrade` can grade the delivery. When the direct way fails, Harbor's is taken and the holder is deleted. Everything
else (small artifacts, logs, a task graded in the agent's own sandbox, docker-compose tasks) goes Harbor's usual way.

**A chain stage's hand-off, the same way.** `mfl chain` (chain.py) names the stage's hand-off folder with
`handoff_out`. That folder, and no other artifact, then goes to a holder, also when the task does not list it or is
not graded, and the holder is kept. A stage after it is given the marker (`handoff_marker`) and its input folder
(`handoff_into`): once its sandbox runs, and before the task's set-up check and the agent's installation, the sandbox
downloads the archive from the holder and unpacks the hand-off into the input folder. The functions at the end of
this file are for the launcher: whether a holder is still there, deleting it, and downloading from it. When a large
hand-off is on the launcher itself, `mfl chain` runs `python -m minifrontierlab.daytona_handoff <folder> <into>` before
the stage: it fills a holder with the folder, and leaves the marker for the stage in the folder `into`.
"""

from __future__ import annotations

import argparse
import asyncio
import hashlib
import json
import math
import os
import secrets
import shlex
import subprocess
import sys
import tarfile
import tempfile
import time
import tomllib
from collections.abc import AsyncIterator, Awaitable, Callable, Mapping
from contextlib import asynccontextmanager
from functools import partial
from pathlib import Path
from typing import Any

from daytona import (
    AsyncDaytona,
    CreateSandboxFromImageParams,
    DaytonaConfig,
    ListSandboxesQuery,
    Resources,
    SandboxState,
)
from daytona.common.errors import DaytonaConnectionError, DaytonaNotFoundError, DaytonaTimeoutError
from harbor.environments.daytona import DaytonaEnvironment
from harbor.environments.daytona.environment import DaytonaOptions
from harbor.environments.daytona.utils import SANDBOX_RETRY, SANDBOX_WAIT
from pydantic import Field
from tenacity import retry

from minifrontierlab.harbor import daytona_labels

TOOL = Path(__file__).parent / "sandbox_tools" / "handoff.py"
MARKER = ".mfl-direct-handoff.json"  # in a folder artifact's place; a file artifact's marker has the file's own name
WORK = "/tmp/mfl_handoff"  # in every sandbox: the tool is WORK.py, an archive is in WORK/<n>/artifacts.tar
PORT = 18765  # of a sandbox's first archive; the second is served on the port after it
HOLDER_IMAGE = "python:3.12-slim@sha256:4840d514c583a4d3d8cad3940e68dee6f0f6f3635c12fcd0a3d74c21a5b93a54"
HOLDER_MAX_DISK_GIB = 500
GONE = (SandboxState.DESTROYED, SandboxState.DESTROYING, SandboxState.ERROR)
GPU_SANDBOX_ENV = {"NCCL_CUMEM_ENABLE": "0", "NCCL_NVLS_ENABLE": "0"}  # the tasks were calibrated with them
LOST_CONTACT = (DaytonaConnectionError, DaytonaTimeoutError, TimeoutError)  # the network, not the sandbox
ASK_AGAIN_SEC = 10
SERVER_WAIT_SEC = 5  # between two looks at a file server that was started and does not answer yet
CALL_TIMEOUT_SEC = 120  # one short call; the SDK has no limit of its own, so a dead connection would wait for ever
SHORT_CALL_TRIES = 12  # of a call of the hand-over, ASK_AGAIN_SEC apart
INIT_ENV_FILE = "/tmp/.mfl_init_env"  # in the sandbox, for the length of the set-up check
TRANSFER_TIMEOUT_SEC = 4 * 3600
LINK_SEC = 4 * 3600
PART_BYTES = 64 * 2**20  # of an archive that the launcher sends to a holder
PARTS_AT_ONCE = 8
PART_TIMEOUT_SEC = 1800
SENT_TTL_MIN = 24 * 60  # of that holder, if nothing deletes it: the stage gets its input when it starts
# What a sandbox reports about the declared artifacts: {path: bytes, or null if it is not there}. A link counts with the
# file it leads to, because the tool delivers a linked file from outside the artifact as a copy.
SIZES = """
import fnmatch, json, os, sys
def size(path, excludes):
    if not os.path.lexists(path):
        return None
    path = os.path.realpath(path)
    if not os.path.isdir(path):
        return os.path.getsize(path) if os.path.exists(path) else 0
    total = 0
    for folder, dirs, files in os.walk(path):
        dirs[:] = [d for d in dirs if not any(fnmatch.fnmatch(d, x) for x in excludes)]
        for name in files:
            if not any(fnmatch.fnmatch(name, x) for x in excludes):
                try:
                    total += os.path.getsize(os.path.join(folder, name))
                except OSError:
                    pass
    return total
print(json.dumps({p: size(p, x) for p, x in json.load(open(sys.argv[1])).items()}))
"""


class HandoffOptions(DaytonaOptions):
    direct_handoff: bool = Field(
        default=False, description="Pass large declared artifacts from sandbox to sandbox, not through the launcher."
    )
    direct_min_mb: int = Field(default=500, description="The size from which a declared artifact goes directly.")
    holder_target: str | None = Field(
        default=None,
        description="The Daytona region for the holder sandbox and for a sandbox that asks for no GPU; by default "
        "the client's own.",
    )
    init_env: str = Field(
        default="", description="Launcher variables for the set-up check only: their names, separated by commas."
    )
    keep_holder: bool = Field(
        default=False,
        description="Leave the holder when the delivery has been graded, so that it can be graded again; Daytona "
        "removes it at its own time limit.",
    )
    holder_ttl_min: int = Field(
        default=24 * 60, gt=0, description="Minutes after which Daytona removes a holder that nothing has deleted."
    )
    handoff_out: str | None = Field(
        default=None, description="A chain stage's hand-off folder: the one artifact that may go directly."
    )
    handoff_marker: str | None = Field(
        default=None, description="On the launcher, the marker of the hand-off that this chain stage starts from."
    )
    handoff_into: str | None = Field(
        default=None, description="In the sandbox, the folder that gets the hand-off of `handoff_marker`."
    )


def declared_artifacts(environment_dir: Path, handoff_out: str | None = None) -> dict[str, list[str]]:
    """The artifacts that may go directly: {path in the sandbox: its exclude patterns}.

    They are what a task declares for its separate grader; none for a task that is graded in the agent's own sandbox,
    where nothing is handed over. In a chain it is the stage's hand-off folder alone, declared or not."""
    try:
        config = tomllib.loads((environment_dir.parent / "task.toml").read_text())
    except (OSError, tomllib.TOMLDecodeError):
        config = {}
    declared: dict[str, list[str]] = {}
    for entry in config.get("artifacts") or []:
        if isinstance(entry, str):
            declared[entry] = []
        elif isinstance(entry, dict) and entry.get("source") and not entry.get("service"):
            declared[entry["source"]] = list(entry.get("exclude") or [])
    if handoff_out:
        return {handoff_out: declared.get(handoff_out, [])}
    return declared if (config.get("verifier") or {}).get("environment_mode") == "separate" else {}


def read_marker(path: Path) -> dict | None:
    """The marker at `path`, if that file is one."""
    try:
        if not path.is_file() or path.stat().st_size > 65536:
            return None
        marker = json.loads(path.read_text())
    except (OSError, ValueError):
        return None
    return marker if isinstance(marker, dict) and marker.get("mfl_direct_handoff") == 1 else None


def drop_marker(path: Path) -> None:
    """Remove a marker that came out of a sandbox. Markers are written here only: an agent's own could name any sandbox
    of the account, which would then be read, and deleted as a holder that has served."""
    if read_marker(path) is not None:
        path.unlink()


def holder_disk_gib(total_bytes: int) -> int:
    return min(HOLDER_MAX_DISK_GIB, math.ceil(total_bytes * 1.1 / 2**30) + 20)


async def ask_again(
    call: Callable[[], Awaitable[Any]], limit_sec: float | None = None, failed: Callable[[str], Any] | None = None
) -> Any:
    """Make a short call to Daytona, and make it again when it fails or does not answer: a whole hand-over must not be
    lost with one call. Only for calls that may be made twice. A sandbox that does not exist is not asked again.
    `failed` is told of each failure after which the call is made again."""
    for tries_left in reversed(range(SHORT_CALL_TRIES)):
        try:
            return await asyncio.wait_for(call(), timeout=limit_sec or CALL_TIMEOUT_SEC)
        except DaytonaNotFoundError:
            raise
        except Exception as e:  # noqa: BLE001
            if not tries_left:
                raise
            if failed:
                failed(f"{type(e).__name__}: {' '.join(str(e).split())[:200]}")
            await asyncio.sleep(ASK_AGAIN_SEC)


async def run_long(sandbox: Any, command: str, name: str, timeout_sec: int = TRANSFER_TIMEOUT_SEC) -> tuple[int, str]:
    """Run a shell command in a sandbox in the background and wait for it: its exit code and the end of its output.

    One call that stays open for the length of a 50 GB transfer can be cut on the way, so the command writes its output
    and its exit code to files in a new folder, WORK.<name>.<random>, and short calls ask for the exit code. The call
    that makes the folder starts the command: made again, because its answer was lost, it starts nothing."""
    folder = f"{WORK}.{name}.{secrets.token_hex(4)}"
    out, rc = f"{folder}/out", f"{folder}/rc"
    script = f"( {command} ) > {out} 2>&1; echo $? > {rc}"
    start = f"mkdir {folder} && {{ setsid nohup sh -c {shlex.quote(script)} > /dev/null 2>&1 < /dev/null & }}"
    await ask_again(lambda: sandbox.process.exec(start, timeout=60))
    deadline = time.monotonic() + timeout_sec
    while time.monotonic() < deadline:
        await asyncio.sleep(3)
        try:
            asked = sandbox.process.exec(f"cat {rc} 2>/dev/null || true", timeout=60)
            code = ((await asyncio.wait_for(asked, timeout=CALL_TIMEOUT_SEC)).result or "").strip()
            if code:
                asked = sandbox.process.exec(f"tail -c 4000 {out}", timeout=60)
                tail = (await asyncio.wait_for(asked, timeout=CALL_TIMEOUT_SEC)).result or ""
                return int(code), tail.strip()
        except Exception:  # noqa: BLE001  (a lost call: ask again)
            continue
    raise TimeoutError(f"`{command[:80]}` did not end within {timeout_sec} s")


async def serve(sandbox: Any, folder: str) -> int:
    """Serve the archive in a folder (.../1, .../2, ...) on a port of its own, and return the port.

    Several sandboxes may download from one holder at a time, each on behalf of another Harbor process, so a server that
    answers is left alone: to start it anew would cut off their downloads. When two calls start it at the same moment,
    one server gets the port and the other one ends, and both calls find the port answering."""
    port = PORT + int(folder.rsplit("/", 1)[1]) - 1
    probe = (
        f"import urllib.request as u; r = u.urlopen(u.Request('http://127.0.0.1:{port}/artifacts.tar', "
        f"method='HEAD'), timeout=20); print('serving', r.headers['Content-Length'])"
    )
    start = (
        f"setsid nohup python3 {WORK}.py serve --dir {folder} --port {port} > {WORK}.serve.log 2>&1 < /dev/null & "
        f"echo $! > {WORK}.pid; sleep 2"
    )
    answer = ""
    for attempt in range(6):
        asked = await ask_again(lambda: sandbox.process.exec(f"python3 -c {shlex.quote(probe)} 2>&1", timeout=60))
        answer = asked.result or ""
        if answer.startswith("serving "):  # a failed probe prints its own code, with that word in it
            return port
        if attempt == 0:
            await ask_again(lambda: sandbox.process.exec(start, timeout=60))
        else:
            await asyncio.sleep(SERVER_WAIT_SEC)
    said = await ask_again(lambda: sandbox.process.exec(f"tail -c 400 {WORK}.serve.log 2>&1", timeout=60))
    raise RuntimeError(
        f"hand-over: the file server did not start: {answer[-300:]}; the server's own log: {(said.result or '')[-400:]}"
    )


@asynccontextmanager
async def signed_link(sandbox: Any, port: int) -> AsyncIterator[str]:
    """A link to a port of a sandbox that works without a key, until the block ends."""
    signed = await ask_again(lambda: sandbox.create_signed_preview_url(port, expires_in_seconds=LINK_SEC))
    token = getattr(signed, "token", None)
    try:
        yield (getattr(signed, "url", None) or str(signed)).rstrip("/")
    finally:
        if token:
            try:
                await asyncio.wait_for(sandbox.expire_signed_preview_url(port, token), timeout=CALL_TIMEOUT_SEC)
            except Exception:  # noqa: BLE001  (it expires by itself after LINK_SEC)
                pass


async def fetch(source: Any, served: str, into: Any, folder: str, size: int, sha256: str, mode: str, name: str) -> dict:
    """Have the sandbox `into` download the archive in the folder `served` of the sandbox `source`, and check it.

    `mode` is handoff.py's: --no-unpack (keep the archive, in `folder`) or --read-only <paths> (unpack it)."""
    async with signed_link(source, await serve(source, served)) as url:
        await ask_again(lambda: into.fs.upload_file(TOOL.read_bytes(), f"{WORK}.py"))
        await ask_again(lambda: into.fs.upload_file(url.encode(), f"{WORK}.url"))
        code, out = await run_long(
            into,
            f"chmod 600 {WORK}.url; python3 {WORK}.py fetch --url-file {WORK}.url --size {size} --sha256 {sha256} "
            f"--work {folder} {mode}; rc=$?; rm -f {WORK}.url; exit $rc",
            name,
        )
    try:
        got = json.loads(out.splitlines()[-1])
    except (ValueError, IndexError):
        got = {}
    if code != 0 or not got.get("sha256_ok"):
        raise RuntimeError(f"hand-over: the download failed (exit {code}): {out[-800:]}")
    return got


def unpack_command(archive: str, root: str, into: str) -> str:
    """The shell command that unpacks what an archive holds of the folder `root` into the folder `into`.

    The archive has the files at their absolute paths, without the first slash. They get the user who runs the command
    as their owner, root in a sandbox, and symbolic links stay links."""
    parts = [part for part in root.split("/") if part]
    return (
        f"mkdir -p {shlex.quote(into)} && tar -xpf {shlex.quote(archive)} --no-same-owner "
        f"--strip-components={len(parts)} -C {shlex.quote(into)} {shlex.quote('/'.join(parts))}"
    )


def init_env_values(names: str, environ: Any = None) -> dict[str, str]:
    """The named launcher variables and their values; a name the launcher does not have is an error."""
    environ = os.environ if environ is None else environ
    wanted = [name.strip() for name in names.split(",") if name.strip()]
    missing = [name for name in wanted if not environ.get(name)]
    if missing:
        raise ValueError(f"init_env names {', '.join(missing)}, which the launcher's environment does not set")
    return {name: environ[name] for name in wanted}


# A sandbox's creation that fails on Daytona's side is asked for again this often, for this long.
CREATE_PAUSE_SEC = 120
CREATE_PATIENCE_SEC = 3 * 3600  # Harbor's limit for the task's image may end it sooner
DAYTONA_SIDE = (
    "an unexpected error occurred",  # Daytona's answer with HTTP 500
    "internal server error",
    "bad gateway",
    "service unavailable",
    "gateway timeout",
    "image processing cancelled",  # a build that no machine took; Daytona cancels it after about ten minutes
)


def daytona_side(error: BaseException) -> bool:
    """Whether a failed creation is Daytona's own failure (a server error, a build no machine took), not the task's."""
    text = str(error).lower()
    return any(mark in text for mark in DAYTONA_SIDE)


async def until_made(create: Callable[[], Awaitable[Any]], warn: Callable[[str], Any]) -> Any:
    """Make a sandbox with `create`, and ask again for as long as the failure is Daytona's own.

    The time for that counts from the first failure: before it, `create` may have uploaded an image's files for an
    hour."""
    first_failure = None
    while True:
        try:
            return await create()
        except Exception as error:
            first_failure = first_failure or time.monotonic()
            left = CREATE_PATIENCE_SEC - (time.monotonic() - first_failure)
            if not daytona_side(error) or left < CREATE_PAUSE_SEC:
                raise
            first_line = (str(error).strip().splitlines() or [type(error).__name__])[0][:200]
            warn(
                f"Daytona did not make the sandbox ({first_line}); asking again in {CREATE_PAUSE_SEC} s, "
                f"for up to {int(left) // 60} more min"
            )
            await asyncio.sleep(CREATE_PAUSE_SEC)


@retry(retry=SANDBOX_RETRY, wait=SANDBOX_WAIT, reraise=True)  # as Harbor makes its own sandboxes
async def make_holder(
    client: AsyncDaytona, labels: Mapping[str, str], disk_gib: int, ttl_min: int, warn: Callable[[str], Any]
) -> tuple[Any, int]:
    """A small sandbox that keeps deliveries, and the time at which Daytona removes it."""
    labels = {**labels, "mfl.role": "holder"}
    until = round(time.time() + ttl_min * 60)
    try:
        holder = await client.create(
            CreateSandboxFromImageParams(
                image=HOLDER_IMAGE,
                labels=labels,
                resources=Resources(cpu=4, memory=16, disk=disk_gib),
                auto_stop_interval=0,  # it waits, unused, while the grader's sandbox is made
                auto_delete_interval=0,
                ttl_minutes=ttl_min,
            ),
            timeout=900,
        )
    except Exception:
        await drop_holders(client, labels, warn)  # it may have been made all the same
        raise
    return holder, until


async def drop_holders(client: AsyncDaytona, labels: Mapping[str, str], warn: Callable[[str], Any]) -> None:
    """Delete the holders with these labels after a failure: no marker names them, so nothing else would delete them
    before their own limit."""

    async def drop() -> None:
        async for sandbox in client.list(ListSandboxesQuery(labels=dict(labels))):
            if labels.items() <= (sandbox.labels or {}).items():  # whatever the server made of the filter
                await sandbox.delete()

    try:
        await asyncio.wait_for(drop(), timeout=CALL_TIMEOUT_SEC)
    except Exception as e:  # noqa: BLE001  (they go at their own limit then)
        warn(f"hand-over: a holder was not deleted: {type(e).__name__}: {e}")


class DaytonaHandoff(DaytonaEnvironment):
    """Harbor's Daytona environment; see the module's description."""

    options_model = HandoffOptions

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        super().__init__(*args, **kwargs)
        if self._effective_gpus:
            for name, value in GPU_SANDBOX_ENV.items():
                self._persistent_env.setdefault(name, value)
        # Daytona keeps a sandbox this long without contact; with that limit off, a day.
        self._patience_sec = (self._auto_stop_interval if self._auto_stop_interval > 0 else 24 * 60) * 60
        options: HandoffOptions = self.options  # type: ignore[assignment]
        self._init_env = init_env_values(options.init_env)
        self._direct = bool(options.direct_handoff) and not self._compose_mode
        self._direct_min = options.direct_min_mb * 2**20
        self._holder_target = options.holder_target
        self._keep_holder = bool(options.keep_holder)
        self._holder_ttl_min = options.holder_ttl_min
        self._declared = declared_artifacts(self.environment_dir, options.handoff_out) if self._direct else {}
        self._sizes: dict[str, int | None] | None = None  # the declared artifacts' sizes in the agent's sandbox
        self._holder: Any = None  # the holder this (agent's) environment filled
        self._holder_until = 0  # when Daytona removes it
        self._holder_named = False  # whether a marker names it
        self._archives = 0
        self._fetched_from: set[str] = set()  # the holders this (grader's) environment downloaded from
        self._holder_client: AsyncDaytona | None = None
        self._input: dict | None = None  # the marker of the hand-off that this chain stage still has to get
        self._input_into = options.handoff_into
        if options.handoff_marker:
            self._input = read_marker(Path(options.handoff_marker))
            if self._input is None or not self._input_into:
                raise ValueError(f"handoff_marker needs a marker and handoff_into: {options.handoff_marker}")
            if self._compose_mode:
                raise ValueError("a docker-compose task cannot get a hand-off from a holder sandbox")

    # -- a sandbox without a GPU goes to the holder's region, when one is named; a creation that fails on Daytona's
    # side is asked for again ---------------------------------------------------------------------------------------

    async def _create_sandbox(self, params: Any, daytona: Any = None) -> None:
        if self._holder_target and not self._effective_gpus:
            params.target = self._holder_target  # for this sandbox only; the client's own region is unchanged
        create = super()._create_sandbox
        await until_made(lambda: create(params=params, daytona=daytona), self.logger.warning)

    # -- set-up: a chain stage's input first, then launcher variables for the task's set-up check only ---------------

    async def run_healthcheck(self, healthcheck: Any = None) -> None:
        """Harbor calls this for the agent's sandbox, also for a task without a check, right after the sandbox has
        started, outside the time limit for its image, and before anything else. It does not for a grader's sandbox,
        which has the same options and needs no input. What fails here ends the trial before the agent starts."""
        if self._input is not None:
            await self._bring_input(self._input)
            self._input = None
        check = healthcheck if healthcheck is not None else self.task_env_config.healthcheck
        if not self._init_env or check is None:
            return await super().run_healthcheck(healthcheck)
        with tempfile.TemporaryDirectory() as folder:
            local = Path(folder) / "init_env"
            local.touch(mode=0o600)
            local.write_text("".join(f"export {k}={shlex.quote(v)}\n" for k, v in sorted(self._init_env.items())))
            await super().upload_file(local, INIT_ENV_FILE)
        self.logger.info(f"set-up check with launcher variables: {', '.join(sorted(self._init_env))}")
        with_them = check.model_copy(
            update={"command": f"chmod 600 {INIT_ENV_FILE}; . {INIT_ENV_FILE}; {check.command}"}
        )
        try:
            await super().run_healthcheck(with_them)
        finally:
            await self.exec(f"rm -f {INIT_ENV_FILE}", timeout_sec=60)

    # -- waiting for a command: a lost connection is asked again ---------------------------------------------------

    async def _wait_out(self, call: Any, what: str) -> Any:
        lost_at = None
        while True:
            try:
                result = await asyncio.wait_for(call(), timeout=CALL_TIMEOUT_SEC)
            except LOST_CONTACT as e:
                now = time.monotonic()
                if lost_at is None:
                    lost_at = now
                    self.logger.warning(
                        f"no contact with Daytona ({what}: {e}); asking again for up to {self._patience_sec // 60} min"
                    )
                if now - lost_at >= self._patience_sec:
                    raise
                await asyncio.sleep(ASK_AGAIN_SEC)
                continue
            if lost_at is not None:
                self.logger.warning(f"contact with Daytona is back after {(time.monotonic() - lost_at) / 60:.1f} min")
            return result

    async def _get_session_command_with_retry(self, session_id: str, command_id: str) -> Any:
        ask = super()._get_session_command_with_retry
        return await self._wait_out(lambda: ask(session_id, command_id), "a command's state")

    async def _get_session_command_logs_with_retry(self, session_id: str, command_id: str) -> Any:
        ask = super()._get_session_command_logs_with_retry
        return await self._wait_out(lambda: ask(session_id, command_id), "a command's output")

    # -- the agent's side: Harbor "downloads" a declared artifact --------------------------------------------------

    async def download_file(self, source_path: str, target_path: Path | str) -> None:
        if not await self._hand_over(source_path, Path(target_path), folder=False):
            await super().download_file(source_path, target_path)
            drop_marker(Path(target_path))

    async def download_dir(self, source_dir: str, target_dir: Path | str) -> None:
        if not await self._hand_over(source_dir, Path(target_dir), folder=True):
            await super().download_dir(source_dir, target_dir)
            drop_marker(Path(target_dir) / MARKER)

    async def download_dir_with_exclusions(
        self, *, source_dir: str, target_dir: Path | str, exclude: list[str]
    ) -> None:
        if not await self._hand_over(source_dir, Path(target_dir), folder=True):
            await super().download_dir_with_exclusions(source_dir=source_dir, target_dir=target_dir, exclude=exclude)
            drop_marker(Path(target_dir) / MARKER)

    async def _hand_over(self, source: str, target: Path, folder: bool) -> bool:
        """Move a large declared artifact to the holder and leave a marker at `target`. False: not one of those, or
        the direct way failed, and Harbor's own way is taken."""
        if source not in self._declared or self._sandbox is None:
            return False
        try:
            return await self._to_holder(source, target, folder)
        except Exception as e:  # noqa: BLE001
            self.logger.warning(f"hand-over: {source} did not go directly ({type(e).__name__}: {e}); Harbor's way")
            if self._holder is not None and not self._holder_named:
                await self._drop_holders()
            return False

    async def _to_holder(self, source: str, target: Path, folder: bool) -> bool:
        files, run = self._sandbox.fs, self._sandbox.process.exec
        if self._sizes is None:
            await ask_again(lambda: files.upload_file(json.dumps(self._declared).encode(), f"{WORK}.declared.json"))
            count = f"python3 -c {shlex.quote(SIZES)} {WORK}.declared.json"
            listing = await ask_again(lambda: run(count, timeout=1800), limit_sec=1830)
            self._sizes = json.loads((listing.result or "").strip().splitlines()[-1])
        size = self._sizes.get(source)
        if not size or size < self._direct_min:
            return False
        self._archives += 1
        packed, kept = f"{WORK}/{self._archives}", f"/data/{self._archives}"
        spec = [{"path": source, "exclude": self._declared[source]}]
        await ask_again(lambda: files.upload_file(TOOL.read_bytes(), f"{WORK}.py"))
        await ask_again(lambda: files.upload_file(json.dumps(spec).encode(), f"{WORK}.spec.json"))
        code, out = await run_long(
            self._sandbox, f"rm -rf {packed}; python3 {WORK}.py pack --spec {WORK}.spec.json --out {packed}", "pack"
        )
        if code != 0:
            raise RuntimeError(f"hand-over: packing {source} failed (exit {code}): {out[-800:]}")
        # The tool prints its manifest too, but as one line, which can be longer than the end of the output that we get.
        manifest = json.loads((await ask_again(lambda: run(f"cat {packed}/manifest.json", timeout=60))).result)
        others = sum(n for path, n in self._sizes.items() if path != source and n and n >= self._direct_min)
        holder = await self._holder_for(manifest["tar_bytes"] + others)
        got = await fetch(
            self._sandbox, packed, holder, kept, manifest["tar_bytes"], manifest["tar_sha256"], "--no-unpack", "holder"
        )
        path = os.path.normpath(source)  # a path that is a link is packed with the folder it leads to
        marker = {
            "mfl_direct_handoff": 1,
            "note": "This artifact went from the agent's sandbox to a holder sandbox and never came to this machine.",
            "path": source,
            "folder": folder,
            "bytes": manifest["tar_bytes"],
            "sha256": manifest["tar_sha256"],
            "restored": manifest["restored"],
            "root": next((other for other in manifest["restored"] if other != path), path),
            "warnings": manifest.get("warnings") or [],
            "holder": holder.id,
            "holder_folder": kept,
            "until": self._holder_until,
        }
        if folder:
            target.mkdir(parents=True, exist_ok=True)
            (target / MARKER).write_text(json.dumps(marker, indent=1) + "\n")
        else:
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(json.dumps(marker, indent=1) + "\n")
        self._holder_named = True
        self.logger.info(
            f"hand-over: {source} ({manifest['tar_bytes'] / 1e9:.2f} GB) is in holder {holder.id} "
            f"(packed in {manifest['pack_sec']} s, moved at {got.get('MBps')} MB/s)"
        )
        try:
            await ask_again(
                lambda: run(f"kill $(cat {WORK}.pid) 2>/dev/null; rm -rf {packed}", timeout=600), limit_sec=630
            )
        except Exception as e:  # noqa: BLE001  (the delivery is safe, and this sandbox goes soon)
            self.logger.warning(f"hand-over: {packed} was not removed from the agent's sandbox: {e}")
        return True

    async def _client(self) -> AsyncDaytona:
        if self._holder_client is None:
            config = DaytonaConfig(target=self._holder_target) if self._holder_target else None
            self._holder_client = AsyncDaytona(config)
        return self._holder_client

    async def _holder_for(self, total_bytes: int) -> Any:
        """The holder of this trial, made at the first large artifact with room for all of them."""
        if self._holder is None:
            disk = holder_disk_gib(total_bytes)
            client, warn = await self._client(), self.logger.warning
            create = partial(make_holder, client, self._sandbox_labels(), disk, self._holder_ttl_min, warn)
            self._holder, self._holder_until = await until_made(create, warn)
            self.logger.info(f"hand-over: holder {self._holder.id} with a {disk} GiB disk")
        return self._holder

    async def _drop_holders(self) -> None:
        """Delete this trial's holder after a failure."""
        self._holder = None
        labels = {"harbor.instance_id": self._instance_id, "mfl.role": "holder"}
        await drop_holders(await self._client(), labels, self.logger.warning)

    # -- the grader's side: Harbor "uploads" what it collected ------------------------------------------------------

    async def upload_file(self, source_path: Path | str, target_path: str) -> None:
        marker = read_marker(Path(source_path))
        if marker is None or marker.get("folder"):
            return await super().upload_file(source_path, target_path)
        await self._restore(marker, target_path)

    async def upload_dir(self, source_dir: Path | str, target_dir: str) -> None:
        marker = read_marker(Path(source_dir) / MARKER)
        if marker is None or not marker.get("folder"):
            return await super().upload_dir(source_dir, target_dir)
        await self._restore(marker, target_dir)

    async def _restore(self, marker: dict, target: str) -> None:
        """Download a marker's archive from its holder into this sandbox and unpack it at the artifact's path."""
        if target.rstrip("/") != marker["path"].rstrip("/"):
            raise RuntimeError(f"hand-over: {marker['path']} can only be restored at its own path, not at {target}")
        self._archives += 1
        mode = "--read-only " + " ".join(shlex.quote(p) for p in marker["restored"])
        got = await self._from_holder(marker, f"{WORK}/{self._archives}", mode, "grader")
        self._fetched_from.add(marker["holder"])
        self.logger.info(
            f"hand-over: {marker['path']} ({marker['bytes'] / 1e9:.2f} GB) restored read-only from holder "
            f"{marker['holder']} at {got.get('MBps')} MB/s"
        )

    async def _from_holder(self, marker: dict, folder: str, mode: str, name: str) -> dict:
        """Download a marker's archive from its holder into this sandbox (see fetch)."""
        if self._sandbox is None:
            raise RuntimeError("Sandbox not found. Please start the environment first.")
        client = await self._client()
        holder = await ask_again(lambda: client.get(marker["holder"]))
        closed = self._network_kwargs() != {"network_block_all": False}
        if closed:  # a sandbox with no network: open for the download only, before anything of the task runs here
            opened = {"network_block_all": False, "domain_allow_list": "", "network_allow_list": ""}
            await ask_again(lambda: self._sandbox.update_network_settings(**opened))
        try:
            return await fetch(
                holder, marker["holder_folder"], self._sandbox, folder, marker["bytes"], marker["sha256"], mode, name
            )
        finally:
            if closed:
                await ask_again(lambda: self._apply_network_policy(self.network_policy))

    # -- a chain stage's side: the hand-off it starts from ----------------------------------------------------------

    async def _bring_input(self, marker: dict) -> None:
        """Put the hand-off of the stage before this one into the stage's input folder, as if the image held it."""
        into = str(self._input_into)
        try:
            got = await self._from_holder(marker, f"{WORK}/in", "--no-unpack", "input")
            code, out = await run_long(
                self._sandbox, unpack_command(f"{WORK}/in/artifacts.tar", marker["root"], into), "unpack"
            )
            if code != 0:
                raise RuntimeError(f"unpacking failed (exit {code}): {out[-800:]}")
            remove = f"rm -rf {WORK} {WORK}.*"
            await ask_again(lambda: self._sandbox.process.exec(remove, timeout=600), limit_sec=630)
        except Exception as e:
            raise RuntimeError(
                f"the hand-off of the stage before this one did not come from holder {marker['holder']} into {into}, "
                f"so the agent was not started: {type(e).__name__}: {e}"
            ) from e
        self.logger.info(
            f"hand-over: {marker['path']} ({marker['bytes'] / 1e9:.2f} GB) came from holder {marker['holder']} into "
            f"{into} at {got.get('MBps')} MB/s"
        )

    async def stop(self, delete: bool):
        try:
            return await super().stop(delete)
        finally:
            client = self._holder_client
            self._holder_client = None
            if client is not None:
                if delete and not self._keep_holder:
                    await self._drop_graded(client)
                await client.close()

    async def _drop_graded(self, client: AsyncDaytona) -> None:
        """Delete the holders that this grader's sandbox got its deliveries from. Harbor has read the reward by now:
        when there is none, the grading broke, and they stay, so that only the grading has to run again."""
        graded = self.trial_paths.reward_json_path.exists() or self.trial_paths.reward_text_path.exists()
        for holder_id in self._fetched_from:
            if not graded:
                self.logger.warning(
                    f"hand-over: the grading left no reward, so holder {holder_id} stays until its own time limit: "
                    f"`mfl regrade {self.trial_paths.trial_dir}` grades the delivery again"
                )
                continue
            try:
                holder = await asyncio.wait_for(client.get(holder_id), timeout=CALL_TIMEOUT_SEC)
                await client.delete(holder)
            except Exception as e:  # noqa: BLE001  (it goes at its own limit then)
                self.logger.warning(f"hand-over: holder {holder_id} was not deleted: {e}")


# -- on the launcher: a hand-off that waits in a holder ----------------------------------------------------------------


@asynccontextmanager
async def open_holder(marker: dict) -> AsyncIterator[Any]:
    async with AsyncDaytona() as client:
        yield await ask_again(lambda: client.get(marker["holder"]))


def holder_gone(marker: dict) -> bool:
    """Whether Daytona says that a marker's holder is no longer there. When Daytona does not answer it counts as
    there: the stage that needs it asks again, and fails with a message of its own."""

    async def ask() -> bool:
        async with open_holder(marker) as holder:
            return holder.state in GONE

    try:
        return asyncio.run(asyncio.wait_for(ask(), timeout=CALL_TIMEOUT_SEC))
    except DaytonaNotFoundError:
        return True
    except Exception:  # noqa: BLE001
        return False


def delete_holder(marker: dict) -> bool:
    """Delete a marker's holder, which costs money while it is there. Whether it is gone now."""

    async def delete() -> None:
        async with open_holder(marker) as holder:
            await holder.delete()

    try:
        asyncio.run(asyncio.wait_for(delete(), timeout=CALL_TIMEOUT_SEC))
    except DaytonaNotFoundError:
        pass  # its limit has passed
    except Exception as e:  # noqa: BLE001
        print(f"holder {marker['holder']} was not deleted ({type(e).__name__}: {e})", flush=True)
        return False
    return True


def download(marker: dict, into: Path) -> None:
    """Download a marker's archive from its holder to this machine, check it, and unpack the folder into `into`."""

    async def run(work: Path) -> None:
        async with open_holder(marker) as holder:
            async with signed_link(holder, await serve(holder, marker["holder_folder"])) as url:
                link = work / "url"
                link.touch(mode=0o600)
                link.write_text(url)
                options = ["--size", str(marker["bytes"]), "--sha256", marker["sha256"], "--work", str(work)]
                tool = [sys.executable, str(TOOL), "fetch", "--url-file", str(link), *options, "--no-unpack"]
                subprocess.run(tool, check=True)

    into.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=into.parent, prefix=".mfl-fetch-") as folder:
        asyncio.run(run(Path(folder)))
        command = unpack_command(str(Path(folder) / "artifacts.tar"), marker["root"], str(into))
        subprocess.run(["sh", "-c", command], check=True)


def send(folder: Path, into: Path, region: str | None = None) -> None:
    """Send a folder of this machine to a new holder, and leave its marker in the folder `into`.

    The archive goes up in parts, a few at a time, and a part that fails is sent again. As a file that an image is built
    with it would go up in one piece, under credentials that Daytona ends after an hour."""
    say = partial(print, flush=True)
    labels = {**daytona_labels(), "mfl.handoff": secrets.token_hex(8)}
    archive, marker = into / "artifacts.tar", into / MARKER

    async def fill(holder: Any, size: int, sha256: str) -> None:
        await ask_again(lambda: holder.process.exec("mkdir -p /data/1/parts", timeout=60))
        count, done, started = math.ceil(size / PART_BYTES), 0, time.monotonic()
        at_once = asyncio.Semaphore(PARTS_AT_ONCE)

        async def send_part(number: int) -> None:
            nonlocal done
            async with at_once:
                with archive.open("rb") as file:
                    file.seek(number * PART_BYTES)
                    part = file.read(PART_BYTES)
                name = f"/data/1/parts/{number:06d}"
                await ask_again(
                    lambda: holder.fs.upload_file(part, name),
                    limit_sec=PART_TIMEOUT_SEC,
                    failed=lambda why: say(f"hand-over: part {number + 1} of {count} is sent again ({why})"),
                )
            done += 1
            if done * 10 // count > (done - 1) * 10 // count:  # ten times on the way
                rate = done * PART_BYTES / 1e6 / (time.monotonic() - started)
                say(f"hand-over: {done} of {count} parts are in the holder, {rate:.1f} MB/s")

        await asyncio.gather(*map(send_part, range(count)))
        join = "for part in parts/*; do cat $part >> artifacts.tar && rm $part || exit 1; done && rmdir parts"
        digest = "import hashlib; print(hashlib.file_digest(open('artifacts.tar', 'rb'), 'sha256').hexdigest())"
        code, out = await run_long(holder, f"cd /data/1 && {join} && python3 -c {shlex.quote(digest)}", "join")
        if code != 0 or sha256 not in out:
            raise RuntimeError(f"hand-over: the archive did not arrive whole (exit {code}): {out[-300:]}")
        await ask_again(lambda: holder.fs.upload_file(TOOL.read_bytes(), f"{WORK}.py"))

    async def run(size: int, sha256: str) -> None:
        async with AsyncDaytona(DaytonaConfig(target=region) if region else None) as client:
            create = partial(make_holder, client, labels, holder_disk_gib(size), SENT_TTL_MIN, say)
            try:
                holder, until = await until_made(create, say)
                content = {
                    "mfl_direct_handoff": 1,
                    "note": "A holder sandbox has a copy of this folder for the stage that starts from it.",
                    "path": str(folder),
                    "bytes": size,
                    "sha256": sha256,
                    "root": "/handoff",
                    "holder": holder.id,
                    "holder_folder": "/data/1",
                    "until": until,
                }
                marker.write_text(json.dumps(content, indent=1) + "\n")  # now: who finds it can delete the holder
                await fill(holder, size, sha256)
            except BaseException:  # Ctrl-C too
                await drop_holders(client, {**labels, "mfl.role": "holder"}, say)
                marker.unlink(missing_ok=True)
                raise
        say(f"hand-over: {folder} ({size / 1e9:.2f} GB) is in holder {holder.id}")

    into.mkdir(parents=True, exist_ok=True)
    try:
        with tarfile.open(archive, "w") as tar:
            tar.add(folder, arcname="handoff")
        with archive.open("rb") as file:
            sha256 = hashlib.file_digest(file, "sha256").hexdigest()
        asyncio.run(run(archive.stat().st_size, sha256))
    finally:
        archive.unlink(missing_ok=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=send.__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("into", type=Path)
    parser.add_argument("--region", help="the Daytona region of the holder; by default the account's own")
    args = parser.parse_args()
    send(args.folder, args.into, args.region)
