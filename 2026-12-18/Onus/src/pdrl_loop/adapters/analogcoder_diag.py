"""$0 diagnosis for AnalogCoder tasks that fail WITH THE REFERENCE SOLUTION on Linux.

Smoke v1 (GCP, ngspice-46 built from source, PySpice 1.5): p19, p23 and p24 fail the
oracle; p19/p23 also failed on AWS; p24 passed on the Mac (Homebrew ngspice-46). This
collects what the Fleet phase needs to root-cause them, without any model call and outside
any agent cage (it is grader-side, like the oracle):

* toolchain: ngspice version/build flags, every libngspice on disk and its linked libs
  (OpenMP), the grader venv's PySpice / numpy / scipy, CPU, OMP env, ``~/.spiceinit``;
* per task x variant (``default``; ``omp1`` = OMP_NUM_THREADS=1, a numeric-determinism
  check against the OpenMP build): the grade stage + full detail from the REAL grader on the
  gold design, then every script the grader generated re-run with the grader's python and
  compat path, capturing the FULL simulator stdout / stderr (the grade detail keeps only
  tails).

Output: ``<out>/analogcoder_diag.json`` and ``<out>/<task>/<variant>/`` (workspace, grade
work dir, ``*.stdout`` / ``*.stderr``). The gold design is the benchmark's public
``sample_design`` (oracle material): it stays in the run store, never in the repo or a cage.

    python -m pdrl_loop.adapters.analogcoder_diag --repo $PDRL_REPO --out DIR [p19 p23 p24 p6]
"""

from __future__ import annotations

import argparse
import glob
import json
import os
import platform
import shutil
import subprocess
import sys
import time
from pathlib import Path

DEFAULT_TASKS = ["p19", "p23", "p24", "p6"]  # p6 = a passing control
#: ``hashseed*``: upstream's netlist checks iterate sets/dicts of node names; a pass that
#: depends on PYTHONHASHSEED is a flaky task, not a toolchain difference.
VARIANTS = {
    "default": {},
    "omp1": {"OMP_NUM_THREADS": "1"},
    "hashseed0": {"PYTHONHASHSEED": "0"},
    "hashseed1": {"PYTHONHASHSEED": "1"},
}
TAIL = 20000


def _sh(cmd: str, timeout: int = 60) -> str:
    try:
        cp = subprocess.run(
            ["/bin/sh", "-c", cmd],
            capture_output=True,
            text=True,
            timeout=timeout,
            stdin=subprocess.DEVNULL,
        )
        return (cp.stdout + cp.stderr).strip()[-4000:]
    except Exception as exc:  # noqa: BLE001
        return f"ERR {type(exc).__name__}: {exc}"


def toolchain(bench_py: str) -> dict:
    libs = sorted(
        {
            p
            for pat in (
                "/usr/local/lib/libngspice*",
                "/usr/lib/x86_64-linux-gnu/libngspice*",
                "/usr/lib/libngspice*",
                "/opt/homebrew/lib/libngspice*",
            )
            for p in glob.glob(pat)
        }
    )
    ldd = "otool -L" if sys.platform == "darwin" else "ldd"
    py = (
        f"{bench_py} -I -c 'import importlib.metadata as m, sys; "
        'print(sys.version.split()[0], *[d+"=="+m.version(d) for d in ("PySpice","numpy","scipy","cffi")])\''
    )
    home = Path.home()
    return {
        "platform": platform.platform(),
        "machine": platform.machine(),
        "cpu": _sh(
            "lscpu 2>/dev/null | grep -E 'Model name|^CPU\\(s\\)|Flags' | cut -c1-200 || sysctl -n machdep.cpu.brand_string"
        ),
        "ngspice_v": _sh("ngspice -v 2>&1 | head -5"),
        "ngspice_path": shutil.which("ngspice"),
        "libngspice": libs,
        "libngspice_links": {
            p: _sh(f"{ldd} {p} 2>&1 | head -20") for p in libs if not os.path.islink(p)
        },
        "spinit": _sh(
            "ls -la /usr/local/share/ngspice/scripts/spinit /opt/homebrew/share/ngspice/scripts/spinit 2>&1"
        ),
        "home_spiceinit": (home / ".spiceinit").read_text()
        if (home / ".spiceinit").is_file()
        else None,
        "grader_python": bench_py,
        "grader_packages": _sh(py),
        "env": {
            k: os.environ.get(k)
            for k in (
                "OMP_NUM_THREADS",
                "NGSPICE_LIBRARY_PATH",
                "SPICE_LIB_DIR",
                "PDK_ROOT",
                "EXT_BENCH_ROOT",
                "EXT_BENCH_PYTHON",
            )
        },
    }


def rerun_scripts(
    work: Path, bench_py: str, env: dict, helper_dir: Path | None = None
) -> list[dict]:
    """Re-run every grader-generated script with the grader's python + compat path and keep
    the FULL stdout / stderr next to it."""
    out = []
    compat = work / "_compat"
    for script in sorted(work.glob("p*_0_0*.py")):
        e = {**os.environ, **env, "MPLBACKEND": "Agg"}
        if compat.is_dir():
            e["PYTHONPATH"] = str(compat)
        if (
            helper_dir is not None
        ):  # as the grader: the design's dir (gold helper modules) after site-packages
            e["ANALOGCODER_HELPER_DIR"] = str(helper_dir)
        t0 = time.monotonic()
        try:
            cp = subprocess.run(
                [bench_py, "-u", script.name],
                cwd=work,
                capture_output=True,
                text=True,
                timeout=600,
                env=e,
                stdin=subprocess.DEVNULL,
            )
            rc, so, se = cp.returncode, cp.stdout, cp.stderr
        except subprocess.TimeoutExpired as exc:
            rc, so, se = "timeout", str(exc.stdout or ""), str(exc.stderr or "")
        (work / f"{script.name}.stdout").write_text(so)
        (work / f"{script.name}.stderr").write_text(se)
        out.append(
            {
                "script": script.name,
                "rc": rc,
                "wall_s": round(time.monotonic() - t0, 2),
                "stderr_tail": se[-TAIL:],
                "stdout_tail": so[-4000:],
                "error_lines": [
                    ln
                    for ln in (so + "\n" + se).splitlines()
                    if any(
                        w in ln.lower()
                        for w in (
                            "error",
                            "fail",
                            "abort",
                            "singular",
                            "timestep too small",
                            "traceback",
                        )
                    )
                ][:60],
            }
        )
    return out


def diagnose(repo: Path, out: Path, tasks: list[str]) -> dict:
    from pdrl_bench.analogcoder import make_adapter
    from pdrl_bench.ext_common.env import bench_python
    from pdrl_bench.ext_common.workspace_driver import seed_files

    ad = make_adapter()
    by_ref = {t.ref: t for t in ad.load({})}
    bench_py = str(bench_python())
    rec = {
        "tasks": tasks,
        "variants": VARIANTS,
        "toolchain": toolchain(bench_py),
        "results": {},
    }
    for ref in tasks:
        t = by_ref.get(ref)
        if t is None:
            rec["results"][ref] = {"error": "unknown task"}
            continue
        rec["results"][ref] = {
            "meta": {
                k: t.meta.get(k) for k in ("id", "type", "level", "complex", "skill")
            }
        }
        for vname, venv_over in VARIANTS.items():
            ws = out / ref / vname / "ws"
            if ws.exists():
                shutil.rmtree(ws)
            ws.mkdir(parents=True)
            seed_files(ws, {**ad.starter_files(t), **ad.oracle_files(t)})
            saved = {k: os.environ.get(k) for k in venv_over}
            os.environ.update(venv_over)
            t0 = time.monotonic()
            try:
                g = ad.grade(t, ws, ad.oracle_answer(t))
            finally:
                for k, v in saved.items():
                    if v is None:
                        os.environ.pop(k, None)
                    else:
                        os.environ[k] = v
            work = ws / "_analogcoder_grade"
            rec["results"][ref][vname] = {
                "passed": bool(g.passed and not g.error),
                "error": g.error,
                "stage": (g.detail or {}).get("stage"),
                "detail": g.detail,
                "grade_wall_s": round(time.monotonic() - t0, 2),
                "reruns": rerun_scripts(work, bench_py, venv_over, helper_dir=ws)
                if work.is_dir()
                else [],
            }
        print(
            json.dumps(
                {
                    ref: {
                        v: (
                            rec["results"][ref][v]["passed"],
                            rec["results"][ref][v]["stage"],
                        )
                        for v in VARIANTS
                    }
                }
            ),
            flush=True,
        )
    return rec


def main(argv=None) -> int:
    p = argparse.ArgumentParser(prog="python -m pdrl_loop.adapters.analogcoder_diag")
    p.add_argument(
        "--repo",
        default=os.environ.get("PDRL_REPO"),
        required=not os.environ.get("PDRL_REPO"),
    )
    p.add_argument("--out", required=True)
    p.add_argument("tasks", nargs="*", default=DEFAULT_TASKS)
    a = p.parse_args(argv)
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    rec = diagnose(Path(a.repo), out, a.tasks or DEFAULT_TASKS)
    (out / "analogcoder_diag.json").write_text(json.dumps(rec, indent=1, default=str))
    print(
        json.dumps(
            {
                "record": str(out / "analogcoder_diag.json"),
                "summary": {
                    r: {v: d.get(v, {}).get("stage") for v in VARIANTS}
                    for r, d in rec["results"].items()
                },
            },
            indent=1,
        )
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
