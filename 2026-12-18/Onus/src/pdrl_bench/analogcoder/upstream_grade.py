"""AnalogCoder grader shim -- runs UNDER THE GRADER VENV (``$EXT_BENCH_PYTHON``).

Nothing from the benchmark is copied into the repo. At runtime this script:

1. reads ``gpt_run.py`` from the pinned upstream clone and ``exec``s ONLY its
   grading helpers and templates (``extract_code``, ``run_code``,
   ``check_netlist``, ``check_function``, ``get_best_voltage``, ``get_vin_name``,
   ``replace_voltage``, ``connect_vinn_vinp``, the prompt-info helpers and the
   string templates), selected by name through ``ast`` -- so the pass criteria
   are upstream's own code, byte for byte;
2. re-drives ONE attempt of upstream ``work()`` (``code_id == 0``, gpt_run.py
   lines ~893-1100 at the pin): op-point run -> netlist dump -> DC sweep and
   best-Vin rewrite (Amplifier/Opamp) -> ``check_netlist`` -> ``check_function``
   for the simple types; checker appended + clean run for the complex types.
   Upstream's retry loop (3 attempts by default, capped at 2 under ``--skill``)
   only feeds error text back to its LLM; our agent gets no grader feedback,
   so we grade its final artifact once.

Two sub-commands (JSON on stdout, last line):

* ``prompts --upstream DIR`` -> the rendered upstream prompt per task.
* ``grade --upstream DIR --code FILE --work DIR --task-id N`` -> the verdict.

Standalone: stdlib + whatever upstream needs (numpy/pandas/PySpice in the venv).
"""
from __future__ import annotations

import argparse
import ast
import contextlib
import io
import json
import os
import shutil
import sys
from pathlib import Path
from types import SimpleNamespace

#: Bound on each design subprocess (netlist dump, DC sweep): a hung design is a failed
#: task, never an unbounded grader. The adapter also kills the whole process group.
STEP_TIMEOUT_S = 300

#: Helpers and templates taken verbatim from upstream gpt_run.py.
_FUNCS = (
    "extract_code", "run_code", "check_netlist", "check_function", "get_best_voltage",
    "get_vin_name", "replace_voltage", "connect_vinn_vinp",
    "get_subcircuits_info", "get_note_info", "get_call_info",
)
_ASSIGNS = (
    "complex_task_type", "bias_usage", "dc_sweep_template", "pyspice_template",
    "output_netlist_template", "import_template",
)
#: Upstream default: retrieval only runs for "gpt" models, otherwise subcircuits = [11].
DEFAULT_SUBCIRCUITS = [11]


def load_upstream(upstream: Path, skill: bool = True) -> dict:
    """Exec the named helpers from upstream gpt_run.py into a namespace."""
    src = (upstream / "gpt_run.py").read_text()
    tree = ast.parse(src)
    keep = []
    for node in tree.body:
        if isinstance(node, ast.FunctionDef) and node.name in _FUNCS:
            keep.append(node)
        elif isinstance(node, ast.Assign) and any(
            isinstance(t, ast.Name) and t.id in _ASSIGNS for t in node.targets
        ):
            keep.append(node)
    found = {n.name for n in keep if isinstance(n, ast.FunctionDef)} | {
        t.id for n in keep if isinstance(n, ast.Assign) for t in n.targets if isinstance(t, ast.Name)
    }
    missing = (set(_FUNCS) | set(_ASSIGNS)) - found
    if missing:
        raise RuntimeError(f"upstream gpt_run.py is missing {sorted(missing)} -- pin drifted?")
    import re
    import subprocess

    import numpy as np
    import pandas as pd

    ns: dict = {
        "os": os, "sys": sys, "re": re, "subprocess": subprocess, "np": np, "pd": pd,
        "shutil": shutil,
        # gpt_run's argparse defaults for the PySpice (non --ngspice) flow.
        "args": SimpleNamespace(ngspice=False, skill=skill, model="aida-agent"),
    }
    mod = ast.Module(body=keep, type_ignores=[])
    exec(compile(mod, str(upstream / "gpt_run.py"), "exec"), ns)  # noqa: S102 - pinned upstream helper code
    return ns


#: Toolchain-compat shim, installed as ``sitecustomize`` for every upstream
#: subprocess. PySpice 1.5 flags ANY ngspice stderr line not starting with
#: "Warning:" as a failed command; ngspice 46 (ours) prints informational
#: "Note: ..." lines on stderr that ngspice 36/38 (upstream's) did not, e.g.
#: "Note: vpulse: dc value used for op instead of transient time=0 value.", which
#: made every PULSE-driven transient "fail". We restore the error flag after a
#: stderr "Note:" line only; real ngspice errors still fail. Pass criteria unchanged.
_SITECUSTOMIZE = '''
import os as _os
import sys as _sys

# Helper modules next to the agent's design are importable, but only AFTER the
# stdlib and site-packages: a workspace ``PySpice/`` or ``numpy.py`` can never
# shadow the simulator stack the checks rely on. The script's own dir (the grade
# work dir, holding upstream's p11_lib) stays first, as sys.path[0].
_helper = _os.environ.get("ANALOGCODER_HELPER_DIR")
if _helper and _helper not in _sys.path:
    _sys.path.append(_helper)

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
'''


def _install_compat(work: Path) -> Path:
    d = work / "_compat"
    d.mkdir(parents=True, exist_ok=True)
    (d / "sitecustomize.py").write_text(_SITECUSTOMIZE)
    return d


def _quiet(fn, *a, **kw):
    """Upstream helpers print a lot; keep our stdout for the JSON verdict."""
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        out = fn(*a, **kw)
    return out, buf.getvalue()


def _tasks(upstream: Path) -> list[dict]:
    import pandas as pd

    df = pd.read_csv(upstream / "problem_set.tsv", delimiter="\t")
    return [
        {"id": int(r["Id"]), "level": str(r["Level"]), "circuit": str(r["Circuit"]),
         "input": str(r["Input"]).strip(), "output": str(r["Output"]).strip(),
         "type": str(r["Type"]), "submodule": str(r["Submodule Name"])}
        for _, r in df.iterrows()
    ]


def render_prompts(upstream: Path, skill: bool = True) -> list[dict]:
    """Upstream ``work()`` prompt construction (gpt_run.py ~737-781 at the pin)."""
    ns = load_upstream(upstream, skill=skill)
    out = []
    os.chdir(upstream)  # helpers open lib_info.tsv / problem_set.tsv relatively
    for t in _tasks(upstream):
        complex_ = t["type"] in ns["complex_task_type"]
        bias_voltage = None
        subcircuits = None
        if not complex_ or not skill:
            prompt = (upstream / "prompt_template.md").read_text()
            prompt = prompt.replace("[TASK]", t["circuit"]).replace("[INPUT]", t["input"]).replace(
                "[OUTPUT]", t["output"])
            if complex_:
                prompt = prompt.replace("6. Avoid using subcircuits.", "").replace("7.", "6.").replace("8.", "7.")
                bias_voltage = 2.5
        else:
            subcircuits = list(DEFAULT_SUBCIRCUITS)
            prompt = (upstream / "prompt_template_complex.md").read_text()
            prompt = prompt.replace("[TASK]", t["circuit"]).replace("[INPUT]", t["input"]).replace(
                "[OUTPUT]", t["output"])
            sub_info, _ = _quiet(ns["get_subcircuits_info"], subcircuits)
            (note_info, bias_voltage), _ = _quiet(ns["get_note_info"], subcircuits)
            if t["type"] == "Oscillator":
                note_info += ns["bias_usage"]
            call_info, _ = _quiet(ns["get_call_info"], subcircuits)
            prompt = prompt.replace("[SUBCIRCUITS_INFO]", sub_info).replace("[NOTE_INFO]", note_info).replace(
                "[CALL_INFO]", call_info)
        out.append({**t, "complex": complex_, "skill": bool(complex_ and skill), "prompt": prompt,
                    "bias_voltage": bias_voltage, "subcircuits": subcircuits})
    return out


def grade(upstream: Path, code_file: Path | None, answer_file: Path | None, work: Path,
          task_id: int, skill: bool = True, helper_dir: Path | None = None) -> dict:
    """One upstream ``work()`` attempt on the agent's final code."""
    ns = load_upstream(upstream, skill=skill)
    task = next(t for t in _tasks(upstream) if t["id"] == task_id)
    ttype, inp, outp = task["type"], task["input"], task["output"]
    complex_ = ttype in ns["complex_task_type"]
    work.mkdir(parents=True, exist_ok=True)
    detail: dict = {"task_type": ttype, "complex": complex_, "skill": bool(complex_ and skill)}

    # Environment for upstream's `subprocess.run(["python", ...])` calls.
    os.environ["PATH"] = str(Path(sys.executable).parent) + os.pathsep + os.environ.get("PATH", "")
    os.environ.setdefault("MPLBACKEND", "Agg")
    if "NGSPICE_LIBRARY_PATH" not in os.environ:
        for cand in ("/opt/homebrew/lib/libngspice.dylib", "/usr/local/lib/libngspice.dylib",
                     "/usr/lib/x86_64-linux-gnu/libngspice.so.0", "/usr/lib/libngspice.so"):
            if Path(cand).exists():
                os.environ["NGSPICE_LIBRARY_PATH"] = cand
                break
    # Local helper modules next to the agent's design file may be imported, but
    # the sitecustomize appends their dir AFTER site-packages (never on
    # PYTHONPATH, which would precede them); the work dir -- holding upstream's
    # own p11_lib -- always wins as the script dir.
    os.environ["PYTHONPATH"] = str(_install_compat(work))  # nothing from the caller's env
    if helper_dir is not None:
        os.environ["ANALOGCODER_HELPER_DIR"] = str(helper_dir)
    else:
        os.environ.pop("ANALOGCODER_HELPER_DIR", None)
    os.chdir(upstream)  # check_function opens problem_check/<Type>.py relatively

    # --- code extraction: upstream extract_code on a fenced block -------------
    if code_file is not None:
        generated = "```python\n" + code_file.read_text(errors="replace") + "\n```"
        detail["code_source"] = "file"
    elif answer_file is not None and answer_file.read_text(errors="replace").strip():
        generated = answer_file.read_text(errors="replace")
        detail["code_source"] = "answer"
    else:
        return {"passed": False, "stage": "no_code", "detail": detail}
    (empty_code_error, raw_code), _ = _quiet(ns["extract_code"], generated)
    if empty_code_error:
        return {"passed": False, "stage": "empty_code", "detail": detail}

    task_id_i = int(task_id)
    op_path = str(work / f"p{task_id_i}_0_0_op.txt")
    if "simulator = circuit.simulator()" not in raw_code:
        raw_code += "\nsimulator = circuit.simulator()\n"
    if not complex_:
        code = raw_code + ns["pyspice_template"].replace("[OP_PATH]", op_path)
    else:
        checker = (upstream / "problem_check" / f"{ttype}.py").read_text()
        figure_path = str(work / f"p{task_id_i}_0_0_figure")
        if ttype == "Oscillator":
            code = raw_code + checker.replace("[FIGURE_PATH]", figure_path)
        elif skill:
            (_, bias_voltage), _ = _quiet(ns["get_note_info"], DEFAULT_SUBCIRCUITS)
            detail["bias_voltage"] = bias_voltage
            code = raw_code + checker.replace("[FIGURE_PATH]", figure_path).replace(
                "[BIAS_VOLTAGE]", str(bias_voltage))
        else:
            code = raw_code + checker.replace("[FIGURE_PATH]", figure_path).replace(
                "[BIAS_VOLTAGE]", "float(circuit.element(vin_name).dc_value)")
        if "import math" not in code:
            code = "import math\n" + code
    code_path = str(work / f"p{task_id_i}_0_0.py")
    Path(code_path).write_text(code)
    if complex_ and skill:
        for sub in DEFAULT_SUBCIRCUITS:  # upstream copies the skill lib next to the code
            shutil.copy(upstream / "subcircuit_lib" / f"p{sub}_lib.py", work)

    (exe_err, sim_err, exe_info, floating), _ = _quiet(ns["run_code"], code_path)
    detail.update(execution_error=exe_err, simulation_error=sim_err,
                  execution_error_info=str(exe_info)[-1500:], floating_node=floating)
    if exe_err or sim_err:
        return {"passed": False, "stage": "simulation", "detail": detail}
    if complex_:
        return {"passed": True, "stage": "complex_checker", "detail": detail}

    answer_code = code
    import subprocess

    def _netlist(src: str) -> str:
        gen = work / f"p{task_id_i}_0_0_netlist_gen.py"
        gen.write_text(src + ns["output_netlist_template"])
        res = subprocess.run(["python", "-u", str(gen)], check=True, text=True,
                             capture_output=True, timeout=STEP_TIMEOUT_S)
        path = work / f"p{task_id_i}_0_0_netlist.sp"
        path.write_text("\n".join(res.stdout.split("\n")[1:]))
        return str(path)

    try:
        netlist_path = _netlist(answer_code)
    except (subprocess.CalledProcessError, subprocess.TimeoutExpired) as exc:  # a failed task
        err = exc.stderr or ""
        detail["netlist_error"] = (err.decode(errors="replace") if isinstance(err, bytes) else err)[-1500:]
        return {"passed": False, "stage": "netlist", "detail": detail}

    dc_sweep_error, dc_sweep_success = 0, 0
    if "Opamp" in ttype or "Amplifier" in ttype:
        netlist_content = Path(netlist_path).read_text()
        vinn_name, vinp_name = ns["get_vin_name"](netlist_content, ttype)
        dc_sweep_code_path = str(work / f"p{task_id_i}_0_0_dc_sweep.py")
        dc_file_path = str(work / f"p{task_id_i}_0_0_dc.txt")
        dc_sweep_code = answer_code
        if "simulator = circuit.simulator()" not in dc_sweep_code:
            dc_sweep_code += "\nsimulator = circuit.simulator()\n"
        if ttype == "Opamp":
            dc_sweep_code = ns["connect_vinn_vinp"](dc_sweep_code, vinn_name, vinp_name)
        dc_sweep_code += ns["dc_sweep_template"].replace("[IN_NAME]", vinn_name).replace("[DC_PATH]", dc_file_path)
        Path(dc_sweep_code_path).write_text(dc_sweep_code)
        try:
            subprocess.run(["python", "-u", dc_sweep_code_path], check=True, text=True,
                           capture_output=True, timeout=STEP_TIMEOUT_S)
            dc_sweep_error, best_voltage = ns["get_best_voltage"](dc_file_path)
            detail["best_voltage"] = float(best_voltage)
            assert dc_sweep_error == 0
            os.rename(code_path, code_path + ".bak")
            raw = answer_code
            if "simulator = circuit.simulator()" not in raw:
                raw += "\nsimulator = circuit.simulator()\n"
            new_code = ns["replace_voltage"](raw, best_voltage, vinn_name, vinp_name)
            Path(code_path).write_text(new_code)
            (e1, s1, _i1, _f1), _ = _quiet(ns["run_code"], code_path)
            assert e1 == 0
            assert s1 == 0
            netlist_path = _netlist(new_code)
            dc_sweep_success = 1
        except Exception:  # noqa: BLE001 - upstream's bare except: restore and continue
            if os.path.exists(code_path + ".bak"):
                if os.path.exists(code_path):
                    os.remove(code_path)
                os.rename(code_path + ".bak", code_path)
    detail.update(dc_sweep_error=int(dc_sweep_error), dc_sweep_success=dc_sweep_success)

    try:
        (warning, warning_message), _ = _quiet(ns["check_netlist"], netlist_path, op_path, inp, outp,
                                                task_id_i, ttype)
    except Exception as exc:  # noqa: BLE001 - upstream crashes here => never a success
        # e.g. a MOSFET inside a .subckt: its internal nodes are absent from the op dump.
        detail["check_netlist_crash"] = f"{type(exc).__name__}: {exc}"
        return {"passed": False, "stage": "check_netlist_crash", "detail": detail}
    detail["netlist_warning"] = str(warning_message)[-2000:]
    if warning != 0:
        return {"passed": False, "stage": "check_netlist", "detail": detail}
    (func_error, func_msg), _ = _quiet(ns["check_function"], task_id_i, code_path, ttype)
    detail["function_message"] = str(func_msg).replace("Unsupported Ngspice version 38", "").replace(
        "Unsupported Ngspice version 36", "")[-2000:]
    if func_error != 0:
        return {"passed": False, "stage": "check_function", "detail": detail}
    return {"passed": True, "stage": "check_function", "detail": detail}


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser()
    sub = p.add_subparsers(dest="cmd", required=True)
    pp = sub.add_parser("prompts")
    pp.add_argument("--upstream", required=True)
    pp.add_argument("--no-skill", action="store_true")
    pg = sub.add_parser("grade")
    pg.add_argument("--upstream", required=True)
    pg.add_argument("--code", default=None)
    pg.add_argument("--answer", default=None)
    pg.add_argument("--work", required=True)
    pg.add_argument("--task-id", type=int, required=True)
    pg.add_argument("--no-skill", action="store_true")
    pg.add_argument("--helper-dir", default=None)
    a = p.parse_args(argv)
    up = Path(a.upstream).resolve()
    if a.cmd == "prompts":
        res = render_prompts(up, skill=not a.no_skill)
    else:
        try:
            res = grade(up, Path(a.code).resolve() if a.code else None,
                        Path(a.answer).resolve() if a.answer else None,
                        Path(a.work).resolve(), a.task_id, skill=not a.no_skill,
                        helper_dir=Path(a.helper_dir).resolve() if a.helper_dir else None)
        except Exception as exc:  # noqa: BLE001 - surfaced as a grader infra error
            res = {"passed": False, "stage": "grader_error", "error": f"{type(exc).__name__}: {exc}",
                   "detail": {}}
    sys.stdout.write("\n" + json.dumps(res) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
