"""ext-bench datasets (``pdrl_bench.<name>``; this repository ships AnalogCoder).

Uses the vendored benchmark adapters (``pdrl_bench``) by IMPORT: the
benchmark adapter loads tasks, seeds starter files, holds the reference solution for
the $0 oracle check, and grades a finished workspace with the benchmark's own grader.

Runners:
* ``FakeExtRunner``  ($0) deterministic agent stand-in. A "pass" draw seeds the
  reference solution, a "fail" draw seeds the starter files only; the REAL grader
  then grades the workspace. It emits a stream-json transcript that includes a test
  run and verdict lines, so the stripping path is exercised.
* ``BareExtRunner``  the ext-bench bare driver (one caged ``claude -p`` per run) with
  the harness's rendered text as its system prompt, ``--max-budget-usd`` as the CLI's
  own hard cap, the in-flight spend ceiling, and a CostGuard reservation per run.

On Linux the merged bubblewrap backend (``pdrl_loop.sandbox.linux_cage``) replaces the
macOS Seatbelt cage; the repo's fail-closed probe still runs unchanged through it.

Dataset hygiene: AnalogCoder grading is limited host-wide (``grade_slots`` lock files; 1 by
default, the serial behaviour of every recorded run; with more slots the grader subprocess runs
with one OpenMP / BLAS thread, ``GRADER_THREAD_ENV``).

Env the real ext path needs (as in the EDA preflight): EXT_BENCH_ROOT (outside any
orchestrator scratch dir, or the cage probe refuses), EXT_BENCH_PYTHON, PDK_ROOT.
"""

from __future__ import annotations

import asyncio
import contextlib
import fcntl
import importlib
import json
import os
import random
import shutil
import sys
import threading
import time
from pathlib import Path

from pdrl_loop.adapters import (
    empty_tokens,
    route_for,
    save_session_transcripts,
    save_transcripts,
)
from pdrl_loop.cost import CostGuard, call_bound_usd, load_prices, usd
from pdrl_loop.leak import LeakTerms, add_module, add_task_id, add_text
from pdrl_loop.util import hash01, safe

FAKE_PASS_MARKER = "re-read the specification"
#: Output-token cap per model call the CLI gets (CLAUDE_CODE_MAX_OUTPUT_TOKENS) when the config
#: sets none: it bounds the one call the CLI can make past --max-budget-usd (cost.call_bound_usd).
EXT_MAX_OUTPUT_TOKENS = 32000
#: Always excluded per benchmark, besides ``exclusions.json`` (none for the shipped adapter).
DEFAULT_EXCLUDE: dict[str, list[str]] = {}
#: Upstream-unscoreable tasks recorded with their root cause in adapters/exclusions.json
#: (AnalogCoder p23/p24: the gold design itself fails the upstream grader).
EXCLUSIONS_FILE = Path(__file__).with_name("exclusions.json")


def recorded_exclusions(benchmark: str) -> list[str]:
    """Task ids ``exclusions.json`` always excludes for this benchmark ([] when none)."""
    try:
        data = json.loads(EXCLUSIONS_FILE.read_text())
    except FileNotFoundError:
        return []
    return sorted((data.get(benchmark) or {}).get("exclude", {}))


#: Task slice per benchmark (none of the shipped adapters needs one).
DEFAULT_SLICE: dict[str, dict] = {}
#: Separator of a proxy-oracle ref ``<task>@proxy:<donor>`` (an adapter whose oracle grades a
#: same-family donor for a target without gold).
PROXY_SEP = "@proxy:"


def known_upstream_defects(benchmark: str) -> dict:
    """``KNOWN_UPSTREAM_DEFECTS`` of ``pdrl_bench.<benchmark>.metrics`` ({} when absent)."""
    try:
        mod = importlib.import_module(f"pdrl_bench.{benchmark}.metrics")
    except ImportError:
        return {}
    return dict(getattr(mod, "KNOWN_UPSTREAM_DEFECTS", {}) or {})


def target_of(ref: str) -> str:
    """The real task behind a proxy-oracle ref (one target can have several donors)."""
    return ref.split(PROXY_SEP, 1)[0]


#: Grade concurrency per benchmark (smoke report: AnalogCoder at concurrency 1; ngspice is
#: OpenMP, and parallel decks oversubscribe the CPU and hit the 300 s ngspice timeout).
GRADE_CONCURRENCY = {"analogcoder": 1}
#: Grader-subprocess env when such a benchmark grades more than one workspace at a time
#: (``grade_slots`` > 1): one OpenMP / BLAS thread per grader process, so N concurrent ngspice
#: decks use N cores instead of N x all cores (the oversubscription behind the 300 s ngspice
#: timeouts). AnalogCoder verdicts were identical with OMP_NUM_THREADS=1 (exclusions.json
#: _note); before a paid parallel run, the $0 oracle re-check on the VM (fleet/verify_eda.sh,
#: grade-parallel pass) must show identical verdicts for AnalogCoder.
GRADER_THREAD_ENV = {
    "OMP_NUM_THREADS": "1",
    "OMP_THREAD_LIMIT": "1",
    "OPENBLAS_NUM_THREADS": "1",
    "MKL_NUM_THREADS": "1",
    "NUMEXPR_NUM_THREADS": "1",
    "VECLIB_MAXIMUM_THREADS": "1",
}
#: Env override of the default grade slot count (oracle_all.py, a run without ``grade_slots``).
GRADE_SLOTS_ENV = "PDRL_GRADE_SLOTS"
#: How often a grade waiting for a free slot re-tries the slot lock files.
GRADE_SLOT_POLL_S = 0.2
OPENROUTER_MODEL = {
    "claude-opus-5-5": "anthropic/claude-opus-5.5",
    "claude-opus-4-8": "anthropic/claude-opus-4.8",
}
TEST_NAME_HINT = ("test", "tb", "grader", "harness", "verif", "check")


#: The vendored benchmark adapters (pdrl_bench/): ``<name>/`` and the shared ``ext_common/``.
BENCH_ROOT = Path(__file__).resolve().parents[2] / "pdrl_bench"


def _setup_paths(repo: Path) -> None:
    """No-op: ``pdrl_bench`` is a sibling package (kept for the call sites' shape)."""
    return None


class ExtDataset:
    kind = "ext"

    def __init__(self, benchmark: str, repo: Path, harness_note: str | None = None) -> None:
        from pdrl_loop.adapters import HARNESS_NOTE_BENCHMARKS

        _setup_paths(repo)
        self.benchmark = benchmark
        self.repo = Path(repo)
        mod = importlib.import_module(f"pdrl_bench.{benchmark}")
        kw = {}
        if harness_note is not None and benchmark in HARNESS_NOTE_BENCHMARKS:
            kw["harness_note"] = harness_note
        self.ad = mod.make_adapter(**kw)
        self.harness_note = getattr(self.ad, "harness_note_style", None)
        self.ad.preflight()  # $0: pinned clone (idempotent) + licence re-check
        self.slice_spec = dict(DEFAULT_SLICE.get(benchmark, {}))
        self._tasks = {t.ref: t for t in self.ad.load(dict(self.slice_spec))}
        self.name = f"ext:{benchmark}"
        self.default_exclude = list(
            DEFAULT_EXCLUDE.get(benchmark, [])
        ) + recorded_exclusions(benchmark)
        # Tasks the benchmark's own metrics module marks as known upstream defects (a task no
        # agent can pass makes the A/B 0-vs-0 by construction), so it never enters a split.
        # Matched on the target id.
        self.known_defects = known_upstream_defects(benchmark)
        self.default_exclude += sorted(
            r for r in self._tasks if target_of(r) in self.known_defects
        )
        self.grade_concurrency = GRADE_CONCURRENCY.get(benchmark)
        #: host-wide grade slots of a limited benchmark (``set_grade_slots``): 1 = the single
        #: lock of every recorded run; ``PDRL_GRADE_SLOTS`` sets another default
        self.grade_slots = 1
        env_slots = os.environ.get(GRADE_SLOTS_ENV)
        if env_slots:
            self.set_grade_slots(int(env_slots))

    # ---- task material ---------------------------------------------------
    def all_ids(self) -> list[str]:
        return list(self._tasks)

    def task(self, ref: str):
        return self._tasks[ref]

    def category(self, ref: str) -> str | None:
        """The benchmark's own task category (AnalogCoder: level), the split's stratum."""
        t = self._tasks.get(ref)
        return getattr(t, "category", None) if t is not None else None

    def base_system_prompt(self) -> tuple[str, dict]:
        from pdrl_bench.ext_common.bare_driver import NEUTRAL_SYSTEM_PROMPT

        return NEUTRAL_SYSTEM_PROMPT, {
            "source": "pdrl_bench.ext_common.bare_driver.NEUTRAL_SYSTEM_PROMPT"
        }

    def license(self) -> str | None:
        return self.ad.license_id

    def grader_dirs(self) -> list[Path]:
        """The benchmark adapter + grader code this dataset grades with (manifest
        ``grader.grader_hash``): ``pdrl_bench/<name>/`` and the shared ``ext_common/``."""
        return [BENCH_ROOT / self.benchmark, BENCH_ROOT / "ext_common"]

    def set_grade_slots(self, n: int) -> None:
        """Host-wide grade slots for a benchmark whose grading is limited (GRADE_CONCURRENCY):
        at most ``n`` workspaces graded at once on this host, across processes (one lock file
        per slot). 1 is the single lock every recorded run used, with the caller's env; above
        1 the grader subprocess gets GRADER_THREAD_ENV (one OpenMP / BLAS thread)."""
        n = int(n)
        if n < 1:
            raise ValueError(f"grade slots must be >= 1, got {n}")
        self.grade_slots = n
        if hasattr(self, "ad"):
            self.ad.grader_env = dict(GRADER_THREAD_ENV) if n > 1 else {}

    def _lock_dir(self) -> Path:
        d = Path(os.environ.get("PDRL_LOCK_DIR") or f"/tmp/pdrl-locks-{os.getuid()}")
        d.mkdir(parents=True, exist_ok=True)
        return d

    @contextlib.contextmanager
    def _grade_slot(self):
        """Limit grading host-wide when the benchmark needs it (GRADE_CONCURRENCY): one slot
        (``grade_slots`` 1) is the single blocking flock of every recorded run; N slots are N
        lock files (slot 0 is that same file), a grade takes the first free one and polls
        until one is free. Yields ``(slot, waited_s)``, None when unlimited. flock is per
        open file description, so threads of one process exclude each other too."""
        if self.grade_concurrency != 1:
            yield None
            return
        lock_dir = self._lock_dir()
        n = max(1, int(self.grade_slots))
        if n == 1:
            with open(lock_dir / f"grade-{self.benchmark}.lock", "a") as f:
                t0 = time.monotonic()
                fcntl.flock(f, fcntl.LOCK_EX)
                try:
                    yield 0, round(time.monotonic() - t0, 3)
                finally:
                    fcntl.flock(f, fcntl.LOCK_UN)
            return
        paths = [lock_dir / f"grade-{self.benchmark}.lock"] + [
            lock_dir / f"grade-{self.benchmark}.slot{i}.lock" for i in range(1, n)
        ]
        t0 = time.monotonic()
        start = random.randrange(n)  # spread first tries over the slots
        while True:
            for j in range(n):
                i = (start + j) % n
                f = open(paths[i], "a")
                try:
                    fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
                except OSError:
                    f.close()
                    continue
                try:
                    yield i, round(time.monotonic() - t0, 3)
                finally:
                    try:
                        fcntl.flock(f, fcntl.LOCK_UN)
                    finally:
                        f.close()
                return
            time.sleep(GRADE_SLOT_POLL_S)

    def grader_evidence(self, detail) -> str | None:
        """The jury's grader evidence for one grade detail (pdrl_loop.evidence): the adapter's
        own renderer when it has one, else the grader's failure output (evidence.generic)."""
        from pdrl_loop import evidence

        fn = getattr(self.ad, "grader_evidence", None)
        return fn(detail) if fn else evidence.generic(detail)

    def grade(self, ref: str, workspace: Path, answer: str):
        from pdrl_bench.ext_common.adapter import Grade

        with self._grade_slot() as slot:
            try:
                g = self.ad.grade(self._tasks[ref], Path(workspace), answer)
            except Exception as exc:  # noqa: BLE001 - grader infra error, recorded
                g = Grade(passed=False, error=f"grader: {type(exc).__name__}: {exc}")
        if slot is not None:
            i, waited = slot
            lock = (
                {"concurrency": 1, "waited_s": waited}
                if self.grade_slots <= 1  # the record every serial run wrote
                else {
                    "concurrency": int(self.grade_slots),
                    "slot": i,
                    "waited_s": waited,
                    "grader_one_thread": True,  # GRADER_THREAD_ENV
                }
            )
            g.detail = (
                {**(g.detail or {}), "_pdrl_grade_lock": lock}
                if isinstance(g.detail, dict) or g.detail is None
                else g.detail
            )
        return g

    def oracle_check(self, ref: str, root: Path) -> dict:
        from pdrl_bench.ext_common.workspace_driver import seed_files

        t = self._tasks[ref]
        try:
            files = {**self.ad.starter_files(t), **self.ad.oracle_files(t)}
        except Exception as exc:  # noqa: BLE001
            return {"task": ref, "passed": False, "error": f"oracle_unavailable: {exc}"}
        wd = Path(root) / safe(ref)
        if wd.exists():
            shutil.rmtree(wd)
        wd.mkdir(parents=True)
        seed_files(wd, files)
        g = self.grade(ref, wd, self.ad.oracle_answer(t))
        return {"task": ref, "passed": bool(g.passed and not g.error), "error": g.error}

    # ---- full method (loop.full_loop): controls + synthesized variants -----------------------
    def control_features(self, ref: str) -> dict:
        f = getattr(self.ad, "control_features", None)
        t = self._tasks.get(ref)
        if callable(f) and t is not None:
            return f(t)
        return {"category": self.category(ref), "family": None, "size": None}

    def variant_family(self, ref: str) -> dict | None:
        f = getattr(self.ad, "variant_family", None)
        return f(self._tasks[ref]) if callable(f) and ref in self._tasks else None

    def variant_spec_help(self, ref: str) -> str:
        return self.ad.variant_spec_help(self._tasks[ref])

    def materialize_variant(self, src_ref: str, spec: dict, root: Path, vid: str) -> dict:
        """A synthesizer's variant spec -> a registered task (the caller oracle-checks it)."""
        res = self.ad.materialize_variant(self._tasks[src_ref], spec, Path(root), vid)
        if not res.get("ok"):
            return {"ok": False, "why": res.get("why")}
        self._tasks[res["task"].ref] = res["task"]
        return {"ok": True, **res["record"]}

    def register_variant(self, rec: dict) -> None:
        """Resume: a validated variant recorded in the run state."""
        t = self.ad.variant_task(rec)
        self._tasks[t.ref] = t

    def unregister_variant(self, ref: str) -> None:
        self._tasks.pop(ref, None)

    def variant_distinct(self, src_ref: str, ref: str) -> dict:
        return self.ad.variant_distinct(self._tasks[src_ref], self._tasks[ref])

    def oracle_pool(
        self,
        *,
        seed: int,
        need: int,
        exclude: list[str],
        work: Path,
        oracle_run: Path | None = None,
        pool: list[str] | None = None,
        fake: bool = False,
    ) -> tuple[list[str], dict]:
        # The ext oracle is $0 and real in every mode (fake only replaces model calls).
        excl = set(exclude) | set(self.default_exclude)
        ids = [i for i in (pool or self.all_ids()) if i not in excl]
        if oracle_run:
            d = json.loads(Path(oracle_run).read_text())
            ok = {a["task_ref"] for a in d.get("attempts", []) if a.get("passed")}
            chosen, seen = [], set()
            for i in ids:
                if i in ok and target_of(i) not in seen:
                    chosen.append(i)
                    seen.add(target_of(i))
            return chosen, {
                "source": "oracle_run",
                "path": str(oracle_run),
                "n_oracle_pass": len(chosen),
                "slice_spec": self.slice_spec,
            }
        rng = random.Random(seed)
        order = ids[:]
        rng.shuffle(order)
        passed, checked = [], []
        for ref in order:
            if len(passed) >= need:
                break
            if target_of(ref) in {target_of(p) for p in passed}:
                continue  # one oracle-valid donor per target task: no target in two splits
            r = self.oracle_check(ref, Path(work) / "oracle")
            checked.append(r)
            if r["passed"]:
                passed.append(ref)
        return passed, {
            "source": "oracle_check_now",
            "checked": checked,
            "n_checked": len(checked),
            "slice_spec": self.slice_spec,
        }

    def _bench_leak_texts(self, t) -> list[tuple[str, bool]]:
        """Benchmark-specific grader / reference texts (text, is_test) beyond grader_files():
        the reference solution (every ext benchmark, via oracle_files) and, for AnalogCoder,
        the upstream checker ``problem_check/<Type>.py`` (spec values, printed verdicts)."""
        out: list[tuple[str, bool]] = []
        try:
            for path, content in self.ad.oracle_files(t).items():
                text = (
                    content
                    if isinstance(content, str)
                    else content.decode(errors="ignore")
                )
                out.append((text, any(h in path.lower() for h in TEST_NAME_HINT)))
        except Exception:  # noqa: BLE001 - no reference for this task
            pass
        up = getattr(self.ad, "upstream", None)
        typ = (t.meta or {}).get("type")
        if self.benchmark == "analogcoder" and up is not None and typ:
            chk = Path(up) / "problem_check" / f"{typ}.py"
            if chk.is_file():
                out.append((chk.read_text(errors="ignore"), True))
        return out

    def _bench_modules(self) -> list[str]:
        """The benchmark's own design names: AnalogCoder's ``Submodule Name`` column."""
        up = getattr(self.ad, "upstream", None)
        if self.benchmark != "analogcoder" or up is None:
            return []
        tsv = Path(up) / "problem_set.tsv"
        if not tsv.is_file():
            return []
        rows = [ln.split("\t") for ln in tsv.read_text(errors="ignore").splitlines()]
        if not rows or "Submodule Name" not in rows[0]:
            return []
        i = rows[0].index("Submodule Name")
        return [r[i] for r in rows[1:] if len(r) > i and r[i].strip()]

    def leak_terms(self) -> LeakTerms:
        if getattr(self, "_terms", None) is not None:
            return self._terms
        terms = LeakTerms()
        for name in self._bench_modules():
            add_module(terms, name)
        for ref, t in self._tasks.items():
            add_task_id(terms, ref)
            add_text(terms, t.prompt, is_test=False)
            for text, is_test in self._bench_leak_texts(t):
                add_text(terms, text, is_test=is_test)
            try:
                for path, content in self.ad.starter_files(t).items():
                    add_text(
                        terms,
                        content
                        if isinstance(content, str)
                        else content.decode(errors="ignore"),
                        is_test=any(h in path.lower() for h in TEST_NAME_HINT),
                    )
            except Exception:  # noqa: BLE001
                pass
            try:
                for path, content in self.ad.grader_files(t).items():
                    add_text(
                        terms,
                        content
                        if isinstance(content, str)
                        else content.decode(errors="ignore"),
                        is_test=True,
                    )
            except Exception:  # noqa: BLE001
                pass
            for v in (t.meta or {}).values():
                if (
                    isinstance(v, str)
                    and len(v) < 4096
                    and os.path.isfile(v)
                    and os.path.getsize(v) < 1_000_000
                ):
                    name = os.path.basename(v).lower()
                    try:
                        add_text(
                            terms,
                            Path(v).read_text(errors="ignore"),
                            is_test=any(h in name for h in TEST_NAME_HINT),
                        )
                    except OSError:
                        pass
        self._terms = terms
        return terms

    def grader_echo_strings(self) -> list[str]:
        """Grader / testbench output fragments redacted from the jury's tool-result lines."""
        return sorted(self.leak_terms().echo)

    # ---- runners ---------------------------------------------------------
    def runner(self, *, fake: bool, out: Path, guard: CostGuard, cfg: dict):
        if (cfg.get("agent") or "bare") != "bare":
            # any other agent comes from an agent plugin (plugins.py); none ships here
            from pdrl_loop.plugins import load

            return load(cfg.get("agent")).ExtRunner(
                self, out, guard, cfg, fake=fake
            )
        if fake:
            return FakeExtRunner(self, out, seed=cfg["seed"])
        return BareExtRunner(self, out, guard, cfg)


def proxy_metered_usd(log: Path, offset: int = 0) -> float | None:
    """USD the Linux cage's egress proxy metered (its ``usd`` per proxied model call) in the
    log past ``offset``; None when there is no proxy log (macOS cage, connect mode)."""
    try:
        with open(log, "rb") as f:
            f.seek(offset)
            data = f.read().decode("utf-8", "replace")
    except OSError:
        return None
    total, seen = 0.0, False
    for ln in data.splitlines():
        try:
            rec = json.loads(ln)
        except ValueError:
            continue
        if isinstance(rec, dict) and rec.get("usd") is not None:
            total += float(rec["usd"])
            seen = True
    return total if seen else None


def _record(stage, arm, harness, ref, rep, **kw) -> dict:
    r = {
        "stage": stage,
        "arm": arm,
        "harness": harness.name,
        "harness_sha": harness.sha,
        "task": ref,
        "rep": rep,
        "passed": False,
        "score": None,
        "grade_error": None,
        "cost_usd": 0.0,
        "cost_metered": True,
        "tokens": empty_tokens(),
        "wall_s": 0.0,
        "route": None,
        "model": None,
        "model_actual": None,
        "effort": None,
        "driver": None,
        "start_harness": harness.manifest.get("start_harness"),
        "workspace": None,
        "error": None,
    }
    r.update(kw)
    return r


class _SharedEnv:
    """Process-env overrides for runs that may overlap (Loop ``parallel``): the cage and the CLI
    read them from ``os.environ`` (linux_cage.prepare, bare_driver.bare_env). Runs whose
    overrides are EQUAL (every run of one stage: same route, budget, output cap and price)
    share one application; a run with different overrides waits until the others are done.
    The last run out restores the saved values, so no run ever sees another's values and no
    stale value outlives the runs."""

    def __init__(self) -> None:
        self._cv = threading.Condition()
        self._active: dict | None = None
        self._saved: dict = {}
        self._n = 0

    @contextlib.contextmanager
    def apply(self, over: dict):
        over = dict(over)
        with self._cv:
            while self._n and self._active != over:
                self._cv.wait()
            if self._n == 0:
                self._saved = {k: os.environ.get(k) for k in over}
                _set_env(over)
                self._active = over
            self._n += 1
        try:
            yield
        finally:
            with self._cv:
                self._n -= 1
                if self._n == 0:
                    _set_env(self._saved)
                    self._active, self._saved = None, {}
                    self._cv.notify_all()


def _set_env(values: dict) -> None:
    from pdrl_bench.ext_common.env import ENV_LOCK

    with ENV_LOCK:  # a grader on another thread may be copying os.environ right now
        for k, v in values.items():
            if v is None:
                os.environ.pop(k, None)
            else:
                os.environ[k] = v


#: one per process: os.environ is process-wide
SHARED_ENV = _SharedEnv()


class FakeExtRunner:
    driver = "fake"
    #: runs may overlap (Loop ``parallel``): no shared mutable state, per-slot workspaces
    parallel_safe = True

    def __init__(self, ds: ExtDataset, out: Path, *, seed: int) -> None:
        self.ds, self.out, self.seed = ds, Path(out), seed

    def run(self, ref: str, harness, *, stage: str, arm: str, rep: int) -> dict:
        from pdrl_bench.ext_common.workspace_driver import seed_files

        t0 = time.monotonic()
        t = self.ds.task(ref)
        p = 0.45 + (0.35 if FAKE_PASS_MARKER in harness.render() else 0.0)
        good = hash01(self.seed, stage, ref, rep, harness.sha) < p
        files = dict(self.ds.ad.starter_files(t))
        if good:
            files.update(self.ds.ad.oracle_files(t))
        ws = self.out / "workspaces" / safe(stage) / safe(arm) / safe(ref) / f"r{rep}"
        if ws.exists():
            shutil.rmtree(ws)
        ws.mkdir(parents=True)
        seed_files(ws, files)
        answer = (
            "Done: the requested files are in the workspace."
            if good
            else "I could not finish."
        )
        g = self.ds.grade(ref, ws, answer)
        lines = _fake_stream(sorted(files), answer)
        rec = _record(
            stage,
            arm,
            harness,
            ref,
            rep,
            passed=bool(g.passed and not g.error),
            score=g.score,
            grade_error=g.error,
            route="fake",
            model="fake-agent",
            model_actual="fake-agent",
            effort=None,
            driver="fake",
            workspace=str(ws),
            tokens={
                "input": 1000,
                "cache_read": 0,
                "cache_write": 0,
                "output": 200,
                "reasoning": 0,
                "thinking": 0,
            },
            wall_s=round(time.monotonic() - t0, 3),
            fake_draw={"p_pass": p, "drew_good": good},
        )
        rec["grade_detail"] = g.detail
        return save_transcripts(
            self.out, rec, lines, redact_strings=self.ds.grader_echo_strings()
        )


def _fake_stream(files: list[str], answer: str) -> list[str]:
    ev = []

    def a(content):
        n = sum(1 for e in ev if '"assistant"' in e) + 1
        ev.append(
            json.dumps(
                {
                    "type": "assistant",
                    "requestId": f"req_fake_{n:03d}",
                    "message": {
                        "id": f"msg_fake_{n:03d}",
                        "model": "fake-agent",
                        "content": content,
                        "usage": {
                            "input_tokens": 10,
                            "cache_read_input_tokens": 900,
                            "cache_creation_input_tokens": 90,
                            "output_tokens": 40,
                            "output_tokens_details": {"thinking_tokens": 12},
                        },
                    },
                }
            )
        )

    def u(tid, text):
        ev.append(
            json.dumps(
                {
                    "type": "user",
                    "message": {
                        "content": [
                            {"type": "tool_result", "tool_use_id": tid, "content": text}
                        ]
                    },
                }
            )
        )

    ev.append(json.dumps({"type": "system", "subtype": "init", "model": "fake-agent"}))
    a(
        [
            {
                "type": "text",
                "text": "I will read the task, write the design and check it.",
            },
            {
                "type": "tool_use",
                "id": "t1",
                "name": "Bash",
                "input": {"command": "ls -la"},
            },
        ]
    )
    u("t1", "\n".join(files) or "(empty)")
    for i, f in enumerate(files):
        a(
            [
                {
                    "type": "tool_use",
                    "id": f"w{i}",
                    "name": "Write",
                    "input": {"file_path": f, "content": "<elided>"},
                }
            ]
        )
        u(f"w{i}", f"File written: {f}")
    a(
        [
            {
                "type": "tool_use",
                "id": "t2",
                "name": "Bash",
                "input": {"command": "pytest tests/ -q"},
            }
        ]
    )
    u(
        "t2",
        "Mismatches: 3 in 20 samples\nHint: Output 'out' has 3 mismatches.\n1 failed, 2 passed",
    )
    a(
        [
            {
                "type": "tool_use",
                "id": "t3",
                "name": "Bash",
                "input": {"command": "iverilog -g2012 -o sim my_check.sv && vvp sim"},
            }
        ]
    )
    u("t3", "VCD info: compile ok\nMismatches: 0 in 20 samples\ncheck done")
    ev.append(
        json.dumps(
            {
                "type": "result",
                "subtype": "success",
                "result": answer,
                "total_cost_usd": 0.0,
            }
        )
    )
    return ev


class NoModelCall(RuntimeError):
    """Marker: the run stopped before the agent CLI made any model call."""


class BareExtRunner:
    """Real paid runs through the ext-bench bare ``claude -p`` driver (caged).

    macOS: the repo's Seatbelt cage. Linux: the merged bubblewrap backend
    (``pdrl_loop.sandbox.linux_cage``), passed to the driver as prepare/probe functions.
    An IsolationError (or any error before the CLI starts) is settled at $0 -- no model
    call was made -- and re-raised so the loop halts cleanly and still writes results.
    """

    driver = "ext-bench-bare-claude-p"

    #: runs may overlap (Loop ``parallel``): every reservation goes through the thread-safe
    #: CostGuard, the stage-0 probe runs once under a lock, the env overrides go through
    #: SHARED_ENV, and each run has its own task dir, workspace, cage and egress log
    parallel_safe = True

    def __init__(self, ds: ExtDataset, out: Path, guard: CostGuard, cfg: dict) -> None:
        from pdrl_bench.ext_common.bare_driver import BareWorkspaceDriver

        self.ds, self.out, self.guard, self.cfg = ds, Path(out), guard, cfg
        self.prices = load_prices()
        prices = self.prices

        def pricer(model, uncached, cw, cr, out_t):
            key = next(
                (k for k in prices if model and (model == k or model.startswith(k))),
                None,
            )
            if key is None:
                return None
            return usd(
                key,
                uncached_in=uncached,
                cache_write=cw,
                cache_read=cr,
                out=out_t,
                prices=prices,
            )

        ceiling = float(cfg["run_ceiling_usd"])
        self.cage_kwargs: dict = {}
        self.cage_backend = "macos-seatbelt (repo isolation.py)"
        self.stage0: dict | None = (
            None  # analog cage tool probe, once, before the first paid run
        )
        if sys.platform.startswith("linux"):
            from pdrl_loop.sandbox import analog_tools, linux_cage

            tv = analog_tools.tools_venv_for(ds.benchmark)
            self.cage_kwargs = linux_cage.install(benchmark=ds.benchmark, tools_venv=tv)
            if (
                tv is not None
            ):  # AnalogCoder: the pip-free tools venv WITH PySpice is the agent's python
                self.cage_kwargs["tools_venv_path"] = tv
            self.cage_backend = linux_cage.MECHANISM
            if analog_tools.needs_for(ds.benchmark):
                self.stage0 = {
                    "pending": True,
                    "needs": list(analog_tools.needs_for(ds.benchmark)),
                }

        class _Capturing(BareWorkspaceDriver):
            last_stdout: list[str] = []

            run_budget_usd: float = ceiling  # set per run (final stage: may be lower)

            def build_argv(self, cli_path, *, max_turns):
                return [
                    *super().build_argv(cli_path, max_turns=max_turns),
                    "--max-budget-usd",
                    f"{self.run_budget_usd:.4f}",
                ]

            async def _communicate(self, proc, prompt, stdout_lines, stderr_tail):  # type: ignore[override]
                self.last_stdout = stdout_lines
                return await BareWorkspaceDriver._communicate(
                    proc, prompt, stdout_lines, stderr_tail
                )

        self._cls = _Capturing
        self._pricer = pricer
        self.ceiling = ceiling
        #: set by the loop before the final stage: the FIXED per-run ceiling of every final
        #: run, both arms (Loop._final_budget; cost.run_budget)
        self.final_run_budget_usd: float | None = None
        self._stage0_lock = threading.Lock()

    def _stage0_tools(self) -> None:
        """$0 stage-0 (analog benchmarks, Linux): the real bare-driver preflight through a
        throwaway cage, incl. ngspice on a sky130 netlist and a PySpice import + sim INSIDE
        the cage. Runs once, before the first cost reservation; a failure raises
        IsolationError marked no-model-call, so the loop halts cleanly at $0."""
        with self._stage0_lock:  # parallel tries: one probe; the others wait for its verdict
            self._stage0_tools_locked()

    def _stage0_tools_locked(self) -> None:
        if self.stage0 and self.stage0.get("ok") is False:
            # an earlier probe failed: every later run fails the same way, still $0
            from pdrl_bench.ext_common import isolation as iso

            err = iso.IsolationError(
                f"stage-0 analog cage tool probe failed: {self.stage0['error']}"
            )
            err.pdrl_no_model_call = True  # type: ignore[attr-defined]
            raise err
        if not self.stage0 or not self.stage0.get("pending"):
            return
        from pdrl_bench.ext_common import isolation as iso
        from pdrl_loop.sandbox import analog_tools
        from pdrl_loop.util import write_json

        d = Path(self.cfg["work_root"]) / "stage0_cage_tools"
        try:
            spec = iso.build_spec(
                task_dir=d / "task",
                protected=self._protected(),
            )
            drv = self._cls(
                model_id=self.cfg["model"],
                effort=self.cfg["effort"],
                system_prompt="",
                timeout_s=self.cfg["timeout_s"],
                max_turns=self.cfg["max_turns"],
                pricer=self._pricer,
                workspace_root=d / "ws",
                **self.cage_kwargs,
            )
            rec = asyncio.run(drv.preflight(spec))
            self.stage0 = {"ok": True, **analog_tools.summarize(rec)}
        except Exception as exc:  # noqa: BLE001
            self.stage0 = {
                "ok": False,
                "error": f"{type(exc).__name__}: {str(exc)[:2000]}",
            }
        write_json(self.out / "stage0_cage_tools.json", self.stage0)
        if not self.stage0["ok"]:
            err = iso.IsolationError(
                f"stage-0 analog cage tool probe failed: {self.stage0['error']}"
            )
            err.pdrl_no_model_call = True  # type: ignore[attr-defined]
            raise err

    def _protected(self) -> list[str]:
        """Paths every caged turn of this run is denied: the adapter's own, plus (macOS) the run
        dir and the work root. The Seatbelt cage allows by default and denies EXT_BENCH_ROOT,
        but a run dir normally lives outside that root, next to the agent's workspace
        (``<run>/work/workspaces/..``): without this the agent could read ``<run>/oracle/``
        (the reference solutions the $0 oracle check seeded) and the other tries' workspaces
        and graded copies (found on the first local ext:rtlv screen, 2026-11-17). The task's
        own workspace and CLI dir are re-allowed after the deny (``render_profile``). The
        Linux cage binds only what it allows, so it needs no such entry."""
        prot = [str(p) for p in self.ds.ad.protected_paths()]
        if not sys.platform.startswith("linux"):
            prot += [str(self.out), str(self.cfg["work_root"])]
        return prot

    def call_reserve_usd(self) -> float:
        """One call's worst case each run reserves on top of its ceiling (loop pre-check)."""
        max_out = int(self.cfg.get("max_output_tokens") or EXT_MAX_OUTPUT_TOKENS)
        return call_bound_usd(
            self._model_for(route_for(self.cfg, "dispose")), max_out, prices=self.prices
        )

    def _model_for(self, route: str) -> str:
        m = self.cfg["model"]
        return m if route == "direct" else OPENROUTER_MODEL.get(m, m)

    def _route_env(self, route: str) -> dict:
        """Process-env overrides for the CLI route (restored after the run)."""
        if route == "openrouter":
            key = os.environ.get("OPENROUTER_API_KEY")
            if not key:
                raise RuntimeError("OPENROUTER_API_KEY not loaded")
            return {
                "ANTHROPIC_BASE_URL": "https://openrouter.ai/api",
                "ANTHROPIC_AUTH_TOKEN": key,
                "ANTHROPIC_API_KEY": None,
            }
        return {}

    def run(self, ref: str, harness, *, stage: str, arm: str, rep: int) -> dict:
        from pdrl_bench.ext_common import isolation as iso
        from pdrl_bench.ext_common.workspace_driver import TurnLimits

        t = self.ds.task(ref)
        route = route_for(self.cfg, stage)
        if route == "openrouter" and sys.platform.startswith("linux"):
            raise iso.IsolationError(
                "openrouter route is not on the Linux cage allowlist (api.anthropic.com only)"
            )
        model = self._model_for(route)
        self._stage0_tools()  # raises before any reservation / model call
        max_out = int(self.cfg.get("max_output_tokens") or EXT_MAX_OUTPUT_TOKENS)
        overshoot = call_bound_usd(model, max_out, prices=self.prices)
        budget = self.guard.run_budget(
            self.ceiling,
            self.final_run_budget_usd if stage == "final" else None,
            overshoot,
        )
        route_env = self._route_env(
            route
        )  # raises (key not loaded) before any reservation
        res = self.guard.reserve(
            f"agent:{stage}:{arm}:{ref}:r{rep}", budget + overshoot
        )  # raises CapExceeded
        try:
            drv = self._cls(
                model_id=model,
                effort=self.cfg["effort"],
                system_prompt=harness.render(),
                timeout_s=self.cfg["timeout_s"],
                max_turns=self.cfg["max_turns"],
                pricer=self._pricer,
                workspace_root=Path(self.cfg["work_root"]) / "workspaces",
                **self.cage_kwargs,
            )
            drv.run_budget_usd = budget
            task_dir = (
                Path(self.cfg["work_root"])
                / "tasks"
                / safe(stage)
                / safe(arm)
                / safe(ref)
                / f"r{rep}"
            )
            task_dir.mkdir(parents=True, exist_ok=True)
            spec = iso.build_spec(
                task_dir=task_dir,
                protected=self._protected(),
            )
            egress_log = task_dir / "egress" / "egress.jsonl"
            egress_off = egress_log.stat().st_size if egress_log.is_file() else 0
        except Exception as exc:  # noqa: BLE001 - before the CLI exists: $0, no call made
            self.guard.settle(
                res,
                0.0,
                error=f"pre-launch {type(exc).__name__}: {str(exc)[:200]}",
                no_model_call=True,
            )
            exc.pdrl_no_model_call = True  # type: ignore[attr-defined]
            raise
        env_over = {
            **route_env,
            "CLAUDE_CODE_MAX_OUTPUT_TOKENS": str(max_out),
            # read by linux_cage.prepare: the egress proxy meters the cage's model calls and
            # refuses new ones past this budget (a caged process calling the proxy directly)
            "PDRL_CAGE_BUDGET_USD": f"{budget:.6f}",
            "PDRL_CAGE_PRICE": json.dumps(self.prices.get(model) or {}),
        }
        t0 = time.monotonic()
        try:
            with SHARED_ENV.apply(env_over):
                wr = asyncio.run(
                    drv.run(
                        task_ref=ref,
                        prompt=self.ds.ad.build_prompt(t),
                        starter_files=self.ds.ad.starter_files(t),
                        copy_to=task_dir / "final",
                        isolation=spec,
                        limits=TurnLimits(
                            timeout_s=self.cfg["timeout_s"],
                            max_turns=self.cfg["max_turns"],
                            spend_ceiling_usd=budget,
                        ),
                    )
                )
        except Exception as exc:  # noqa: BLE001
            started = _cli_started(list(drv.last_stdout))
            # IsolationError / ToolsPythonError are raised BEFORE the CLI starts: $0, no call made.
            self.guard.settle(
                res,
                None if started else 0.0,
                error=f"{type(exc).__name__}: {str(exc)[:200]}",
                no_model_call=not started,
            )
            exc.pdrl_no_model_call = not started  # type: ignore[attr-defined]
            raise
        lines = list(drv.last_stdout)
        started = _cli_started(lines)
        cost = wr.cost_usd
        # the cage proxy meters every model call made through it, the CLI's AND any other caged
        # process's: the ledger is charged the larger of the two
        proxy_usd = proxy_metered_usd(egress_log, egress_off)
        if proxy_usd is not None and proxy_usd > (cost or 0.0):
            cost, started = proxy_usd, True
        if cost is None and not started:
            charged = self.guard.settle(
                res,
                0.0,
                model=model,
                route=route,
                no_model_call=True,
                error=(wr.error or "")[:200],
            )
        else:
            charged = self.guard.settle(res, cost, model=model, route=route)
        g = (
            self.ds.grade(ref, Path(wr.workspace_copy), wr.answer)
            if wr.workspace_copy
            else None
        )
        tokens = {
            "input": wr.input_tokens or 0,
            "cache_read": wr.cache_read_tokens or 0,
            "cache_write": wr.cache_write_tokens or 0,
            "output": wr.output_tokens or 0,
            "reasoning": None,
            "thinking": None,
        }
        rec = _record(
            stage,
            arm,
            harness,
            ref,
            rep,
            passed=bool(g and g.passed and not g.error),
            score=g.score if g else None,
            grade_error=(g.error if g else "no workspace copy"),
            cost_usd=charged,
            cost_metered=cost is not None or not started,
            tokens=tokens,
            wall_s=round(time.monotonic() - t0, 2),
            route=route,
            model=model,
            model_actual=wr.model_actual,
            effort=wr.effort_applied or self.cfg["effort"],
            driver=self.driver,
            workspace=wr.workspace_copy,
            error=wr.error,
            ceiling_hit=wr.ceiling_hit,
            run_budget_usd=round(budget, 6),
            overshoot_reserved_usd=round(overshoot, 6),
            timed_out=wr.timed_out,
            num_turns=wr.num_turns,
            isolation=bool(wr.isolation),
            cage_backend=self.cage_backend,
            no_model_call=not started,
            cage_tools=self.stage0,
            task_dir=str(task_dir),
            egress_log=str(egress_log),
            proxy_metered_usd=proxy_usd,
        )
        rec["isolation_record"] = wr.isolation
        rec["driver_config"] = {
            k: v
            for k, v in (wr.__dict__.get("driver_config") or {}).items()
            if k not in ("system_prompt",)
        }
        rec["grade_detail"] = g.detail if g else None
        sessions = sorted(
            (task_dir / "agent_cli" / "config" / "projects").rglob("*.jsonl")
        )
        save_session_transcripts(self.out, rec, sessions)
        return save_transcripts(
            self.out, rec, lines, redact_strings=self.ds.grader_echo_strings()
        )


def _cli_started(lines: list[str]) -> bool:
    """The CLI emits its system/init event before the first model request."""
    for ln in lines:
        try:
            d = json.loads(ln)
        except ValueError:
            continue
        if d.get("type") == "system" and d.get("subtype") == "init":
            return True
        if d.get("type") in ("assistant", "result"):
            return True
    return False
