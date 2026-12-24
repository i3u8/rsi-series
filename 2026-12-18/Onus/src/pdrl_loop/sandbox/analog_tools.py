"""Analog toolchain inside the Linux cage (AnalogCoder).

Smoke v1 gap: inside the cage the AnalogCoder agent's Python had no PySpice. The grader was
unaffected (it runs outside the cage), but the agent could not check its own work.

What this module adds to the cage, per benchmark (``NEEDS``; AnalogCoder needs ``ngspice`` and
``pyspice``):

* ``pdk``      -- for a benchmark whose task decks name the IIC-OSIC-TOOLS container PDK paths
  (none shipped in this repository; kept for external adapters): the sky130A PDK
  (``$PDK_ROOT``, already a read-only toolchain root) is ALSO bound read-only at those
  container paths (``/foss/pdks``, ``/home/ttuser/pdk``), ``PDK_ROOT`` / ``PDK`` are set, and
  the cage's private ``$HOME/.spiceinit`` carries the IIC-OSIC-TOOLS image's ngspice
  behaviour switches (``SPICEINIT_FALLBACK``).
* ``ngspice``  -- the host ngspice-46 (``/usr/local``, visible through the read-only ``/``).
* ``pyspice``  -- a pip-free tools venv with PySpice (``venv_tools_analog``: the grader
  venv's package pins) is the agent's Python, with the grader's ngspice-46 ``Note:``
  compat as its ``sitecustomize``.

Nothing here exposes reference solutions or tests: only the PDK (public toolchain), the
simulator and a package venv; ``isolation.check_read_only_roots`` still refuses any
read-only root that overlaps a protected path or EXT_BENCH_ROOT itself.

``probe_in_cage`` is the fail-closed tool probe (inside the task's cage, $0, before any
model call): ngspice simulates a one-transistor sky130 netlist through the container path,
and PySpice imports and solves a divider. ``python -m pdrl_loop.sandbox.analog_tools probe``
is the standalone stage-0 probe (``fleet/remote/cage_tools_probe.sh``).

Licences (``LICENSES``; none research-only): ngspice BSD-3-Clause (modified BSD), PySpice
GPL-3.0 (an eval tool on the VM only, never shipped in the product), volare Apache-2.0,
open_pdks + SkyWater sky130 PDK Apache-2.0.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shlex
import sys
from pathlib import Path

#: What each benchmark's agent needs inside the cage.
NEEDS: dict[str, tuple[str, ...]] = {
    "analogcoder": ("ngspice", "pyspice"),
}
#: Container-only PDK roots the task decks use -> bound read-only to $PDK_ROOT in the cage.
CONTAINER_PDK_ROOTS = ("/foss/pdks", "/home/ttuser/pdk")
PDK_VARIANT = "sky130A"
#: The ngspice behaviour switches of the IIC-OSIC-TOOLS image.
SPICEINIT_FALLBACK = "set ngbehavior=hsa\nset ng_nomodcheck\n"
#: Env var overriding the analog tools venv (default ``$EXT_BENCH_ROOT/venv_tools_analog``).
TOOLS_VENV_ENV = "PDRL_ANALOG_TOOLS_VENV"
LICENSES = {
    "ngspice": {"spdx": "BSD-3-Clause", "source": "ngspice-46 COPYING (modified BSD)"},
    "PySpice": {
        "spdx": "GPL-3.0-only",
        "source": "PyPI PySpice 1.5 metadata, License: GPLv3",
        "note": "eval-VM tool only (agent self-checks + grader), never shipped in the product",
    },
    "volare": {"spdx": "Apache-2.0", "source": "PyPI volare 0.20.6 metadata"},
    "open_pdks/sky130A": {
        "spdx": "Apache-2.0",
        "source": "google/skywater-pdk + RTimothyEdwards/open_pdks",
    },
}

#: ngspice-46 prints informational ``Note:`` lines on stderr that PySpice 1.5 treats as a
#: failed command. The grader installs this exact compat (``upstream_grade._SITECUSTOMIZE``,
#: PySpice part only) for its subprocesses; the agent's PySpice gets the same so its own
#: checks agree with the grade. No sys.path manipulation.
PYSPICE_COMPAT = """# pdrl: ngspice-46 "Note:" stderr compat for PySpice 1.5 (same as the AnalogCoder grader)
try:
    from PySpice.Spice.NgSpice import Shared as _sh
    _orig = _sh.NgSpiceShared._send_char

    def _send_char(message_c, ngspice_id, user_data):
        self = _sh.ffi.from_handle(user_data)
        before = self._error_in_stderr
        rc = _orig(message_c, ngspice_id, user_data)
        prefix, _, content = _sh.ffi_string_utf8(message_c).partition(" ")
        if prefix == "stderr" and content.strip().startswith("Note:"):
            self._error_in_stderr = before
        return rc

    _sh.NgSpiceShared._send_char = staticmethod(_send_char)
except Exception:  # PySpice absent / changed: leave it untouched
    pass
"""

#: One sky130 nfet at Vgs = Vds = 1.8 V through the CONTAINER path the decks use.
SKY130_NETLIST = """* pdrl cage tool probe: sky130 nfet operating point
.lib {lib} tt
XM1 d g 0 0 sky130_fd_pr__nfet_01v8 W=1 L=0.15
Vd d 0 1.8
Vg g 0 1.8
.control
op
print -i(Vd)
.endc
.end
"""
PYSPICE_SCRIPT = r"""
import json, sys
import PySpice
from PySpice.Spice.Netlist import Circuit
from PySpice.Unit import u_V, u_kOhm
c = Circuit('pdrl_probe_divider')
c.V('in', 'a', c.gnd, 1 @ u_V)
c.R(1, 'a', 'b', 1 @ u_kOhm)
c.R(2, 'b', c.gnd, 1 @ u_kOhm)
op = c.simulator().operating_point()
print('PYSPICE_PROBE ' + json.dumps({'python': sys.executable, 'pyspice': PySpice.__version__,
                                    'v_b': float(op['b'][0])}))
"""


def needs_for(benchmark: str | None) -> tuple[str, ...]:
    return NEEDS.get((benchmark or "").lower(), ())


def analog_tools_venv() -> Path:
    raw = os.environ.get(TOOLS_VENV_ENV)
    if raw:
        return Path(os.path.abspath(os.path.expanduser(raw)))
    root = os.environ.get("EXT_BENCH_ROOT") or str(Path.home() / "ext_bench_root")
    return Path(os.path.abspath(os.path.expanduser(root))) / "venv_tools_analog"


def tools_venv_for(benchmark: str | None) -> Path | None:
    """The agent's tools venv when the benchmark needs PySpice, else None (bare default)."""
    return analog_tools_venv() if "pyspice" in needs_for(benchmark) else None


def pdk_root() -> str:
    raw = os.environ.get("PDK_ROOT") or os.path.join(
        os.environ.get("EXT_BENCH_ROOT") or str(Path.home() / "ext_bench_root"), "pdk"
    )
    return os.path.realpath(os.path.expanduser(raw))


def spiceinit_text() -> str:
    """The IIC-OSIC-TOOLS ngspice behaviour switches written to the cage's ``.spiceinit``."""
    return SPICEINIT_FALLBACK


def config(
    benchmark: str | None, *, tools_venv: str | os.PathLike | None = None
) -> dict | None:
    """The cage's analog block for ``benchmark`` (None when it needs nothing)."""
    needs = needs_for(benchmark)
    if not needs:
        return None
    cfg: dict = {
        "benchmark": benchmark,
        "needs": list(needs),
        "licenses": LICENSES,
        "setenv": {},
    }
    if "pdk" in needs:
        cfg.update(
            pdk_root=pdk_root(),
            pdk=PDK_VARIANT,
            container_roots=list(CONTAINER_PDK_ROOTS),
            spiceinit=spiceinit_text(),
        )
        cfg["setenv"] = {"PDK_ROOT": CONTAINER_PDK_ROOTS[0], "PDK": PDK_VARIANT}
    if "pyspice" in needs:
        v = Path(tools_venv) if tools_venv else analog_tools_venv()
        cfg["tools_python"] = str(v / "bin" / "python3")
        cfg["setenv"] = {**cfg["setenv"], "MPLBACKEND": "Agg"}
    return cfg


def _under(p: str, root: str) -> bool:
    return p == root or p.startswith(root.rstrip("/") + "/")


def ro_bind_map(
    cfg: dict | None, hide: list[str], exists=os.path.exists
) -> list[list[str]]:
    """``[src, dst]`` read-only binds for the container PDK roots. Pure (given ``exists``).
    A destination outside every hidden (tmpfs) root must already exist on the host (the
    cage's ``/`` is read-only, so bwrap cannot create it): provision_ubuntu2404.sh makes
    ``/foss/pdks``. Raises ValueError when a bind cannot be made."""
    if not cfg or "pdk" not in cfg.get("needs", []):
        return []
    src = cfg["pdk_root"]
    if not exists(os.path.join(src, cfg.get("pdk", PDK_VARIANT))):
        raise ValueError(
            f"PDK_ROOT {src} has no {cfg.get('pdk', PDK_VARIANT)} (run provision_eda.sh)"
        )
    out = []
    for dst in cfg.get("container_roots", CONTAINER_PDK_ROOTS):
        if not any(_under(dst, h) for h in hide) and not exists(dst):
            raise ValueError(
                f"cage mountpoint {dst} missing on the host (sudo install -d -m 755 {dst}; "
                "provision_ubuntu2404.sh does this)"
            )
        out.append([src, dst])
    return out


# --------------------------------------------------------------------------- probe
def sky130_cmd(lib: str) -> str:
    """Shell for the sky130 probe. cwd = the cage's PRIVATE /tmp (a fresh tmpfs per
    cage_exec call): nothing lands in the agent's workspace."""
    return (
        "cd /tmp && cat > pdrl_probe.cir <<'PDRL_EOF'\n"
        + SKY130_NETLIST.format(lib=lib)
        + "PDRL_EOF\n"
        "ngspice -b pdrl_probe.cir 2>&1; echo PDRL_RC=$?"
    )


_ERR_RE = re.compile(
    r"^\s*(error\b|could not find|warning: can't find|.*\bnot found\b)", re.I
)


def parse_ngspice(out: str) -> dict:
    m = re.search(r"-?i\(vd\)\s*=\s*([-+0-9.eE]+)", out, re.I)
    cur = float(m.group(1)) if m else None
    errs = [ln.strip() for ln in out.splitlines() if _ERR_RE.match(ln)]
    rc = re.search(r"PDRL_RC=(\d+)", out)
    return {
        "id_a": cur,
        "errors": errs[:8],
        "rc": int(rc.group(1)) if rc else None,
        "ok": cur is not None
        and cur > 1e-6
        and not errs
        and rc is not None
        and rc.group(1) == "0",
    }


def probe_in_cage(run, cfg: dict) -> dict:
    """Fail-closed tool probe inside a cage. ``run(argv, timeout=...)`` executes ``argv``
    in the task's cage and returns a CompletedProcess. Returns ``{"ok", "checks", ...}``."""
    checks: dict = {}
    needs = cfg.get("needs", [])
    variant = cfg.get("pdk", PDK_VARIANT)
    if "ngspice" in needs:
        cp = run(
            [
                "/bin/sh",
                "-c",
                "command -v ngspice && ngspice -v 2>&1 | grep -o 'ngspice-[0-9.]*' | head -1",
            ],
            timeout=60,
        )
        words = (cp.stdout or "").split()
        checks["ngspice_on_path"] = {
            "ok": cp.returncode == 0 and any(w.startswith("ngspice-") for w in words),
            "detail": " ".join(words)[-200:],
        }
    if "pdk" in needs:
        cp = run(
            [
                "/bin/sh",
                "-c",
                'echo "PDK_ROOT=$PDK_ROOT PDK=$PDK"; cat "$HOME/.spiceinit"',
            ],
            timeout=30,
        )
        want_si = (cfg.get("spiceinit") or "").strip()
        checks["pdk_env_and_spiceinit"] = {
            "ok": cp.returncode == 0
            and f"PDK_ROOT={cfg['setenv']['PDK_ROOT']}" in cp.stdout
            and (not want_si or want_si in cp.stdout),
            "detail": (cp.stdout or "").strip()[-300:],
        }
        for root in cfg.get("container_roots", []):
            for rel in (
                "libs.tech/ngspice/sky130.lib.spice",
                "libs.tech/combined/sky130.lib.spice",
            ):
                host_has = os.path.isfile(os.path.join(cfg["pdk_root"], variant, rel))
                p = f"{root}/{variant}/{rel}"
                cp = run(["/usr/bin/test", "-r", p], timeout=30)
                # visible in the cage exactly when the host PDK has it
                checks[f"pdk_file:{p}"] = {
                    "ok": (cp.returncode == 0) == host_has,
                    "host_has": host_has,
                }
            cp = run(
                [
                    "/bin/sh",
                    "-c",
                    f"touch {shlex.quote(root)}/.pdrl_w 2>&1; echo rc=$?",
                ],
                timeout=30,
            )
            checks[f"pdk_read_only:{root}"] = {
                "ok": "rc=0" not in (cp.stdout or ""),
                "detail": (cp.stdout or "").strip()[-160:],
            }
        lib = f"{CONTAINER_PDK_ROOTS[0]}/{variant}/libs.tech/ngspice/sky130.lib.spice"
        cp = run(["/bin/sh", "-c", sky130_cmd(lib)], timeout=300)
        res = parse_ngspice(cp.stdout or "")
        checks["ngspice_sky130_sim"] = {
            "ok": res["ok"],
            "id_a": res["id_a"],
            "errors": res["errors"],
            "rc": res["rc"],
            "tail": None if res["ok"] else (cp.stdout or "")[-600:],
        }
    if "pyspice" in needs:
        cp = run([cfg["tools_python"], "-I", "-c", PYSPICE_SCRIPT], timeout=180)
        rec = None
        for ln in (cp.stdout or "").splitlines():
            if ln.startswith("PYSPICE_PROBE "):
                rec = json.loads(ln.split(" ", 1)[1])
        ok = bool(rec) and abs(float(rec.get("v_b", 0)) - 0.5) < 1e-6
        checks["pyspice_divider_sim"] = {
            "ok": ok,
            "detail": rec,
            "stderr_tail": None if ok else (cp.stderr or "")[-800:],
        }
    fails = sorted(k for k, v in checks.items() if not v.get("ok"))
    return {
        "ok": not fails,
        "benchmark": cfg.get("benchmark"),
        "needs": needs,
        "checks": checks,
        "failures": fails,
        "licenses": cfg.get("licenses"),
    }


# --------------------------------------------------------------------------- stage-0
def stage0(adapter: str, repo: Path, out: Path) -> dict:
    """$0 stage-0 check through the REAL bare driver preflight (prepare + repo probe + Linux
    extra probe incl. :func:`probe_in_cage` + CLI --version + tools python through the cage),
    in a throwaway task dir. Raises on any failure (IsolationError / ToolsPythonError)."""
    import asyncio

    from pdrl_bench.ext_common import bare_driver as bd
    from pdrl_bench.ext_common import isolation as iso
    from pdrl_loop.adapters import make_dataset
    from pdrl_loop.sandbox import linux_cage

    ds = make_dataset(adapter, Path(repo))
    bench = getattr(ds, "benchmark", None)
    kw = linux_cage.install(benchmark=bench)
    tv = tools_venv_for(bench)
    if tv is not None:
        kw["tools_venv_path"] = tv
    spec = iso.build_spec(
        task_dir=Path(out) / "task", protected=[str(p) for p in ds.ad.protected_paths()]
    )
    drv = bd.BareWorkspaceDriver(workspace_root=Path(out) / "ws", **kw)
    return asyncio.run(drv.preflight(spec))


def summarize(rec: dict) -> dict:
    probe = rec.get("probe") or {}
    extra = probe.get("linux_extra") or {}
    return {
        "analog_tools": (extra.get("analog_tools") or {}).get("detail"),
        "linux_extra_failed": [k for k, v in extra.items() if not v.get("ok")],
        "tools_python": (rec.get("tools_python") or {}).get("venv"),
        "tools_python_ok": (rec.get("tools_python_through_cage") or {}).get("ok"),
    }


def main(argv=None) -> int:
    p = argparse.ArgumentParser(prog="python -m pdrl_loop.sandbox.analog_tools")
    sub = p.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("probe", help="$0 stage-0 cage tool probe for one adapter")
    s.add_argument("--adapter", required=True)
    s.add_argument("--repo", default=os.environ.get("PDRL_REPO"))
    s.add_argument("--out", required=True)
    w = sub.add_parser(
        "write-compat", help="write the PySpice ngspice-46 compat sitecustomize"
    )
    w.add_argument("site_packages")
    sub.add_parser("licenses")
    a = p.parse_args(argv)
    if a.cmd == "write-compat":
        d = Path(a.site_packages)
        if not d.is_dir():
            print(f"not a dir: {d}", file=sys.stderr)
            return 2
        (d / "sitecustomize.py").write_text(PYSPICE_COMPAT)
        print(d / "sitecustomize.py")
        return 0
    if a.cmd == "licenses":
        print(json.dumps(LICENSES, indent=1))
        return 0
    if not a.repo:
        p.error("--repo (or PDRL_REPO) is required")
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    ok = False
    try:
        rec = stage0(a.adapter, Path(a.repo), out)
        ok = True
    except Exception as exc:  # noqa: BLE001 - recorded, non-zero exit
        rec = {"error": f"{type(exc).__name__}: {exc}"}
    summary = {
        "ok": ok,
        "adapter": a.adapter,
        "error": rec.get("error"),
        **summarize(rec),
        "record": str(out / "cage_tools_probe.json"),
    }
    (out / "cage_tools_probe.json").write_text(
        json.dumps({**rec, "summary": summary}, indent=1, default=str)
    )
    print(json.dumps(summary, indent=1, default=str))
    return 0 if ok else 5


if __name__ == "__main__":
    sys.exit(main())
