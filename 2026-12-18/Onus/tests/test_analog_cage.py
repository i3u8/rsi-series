"""$0 tests for the analog cage toolchain (sky130A PDK at the container path, ngspice,
PySpice) and its fail-closed in-cage probe. Pure parts only: the real bwrap run happens on
the EDA VM (fleet/remote/cage_tools_probe.sh)."""

from __future__ import annotations

import subprocess
from pathlib import Path
from types import SimpleNamespace

import pytest

from pdrl_loop.sandbox import analog_tools as at


def _spec(tmp: Path):
    ws, cli = (
        tmp / "srv/runs/r1/work/workspaces/ws1",
        tmp / "srv/runs/r1/work/tasks/h0/H0/t/r0/agent_cli",
    )
    return SimpleNamespace(
        tag="xb-test",
        workspace=str(ws),
        cli_dir=str(cli),
        ext_root=str(tmp / "home/u/ext_bench_root"),
        read_only=[
            str(tmp / "home/u/ext_bench_root/pdk"),
            str(tmp / "home/u/ext_bench_root/venv_tools_analog"),
        ],
        must_read=[],
        protected=[str(tmp / "home/u/ext_bench_root/src/analogcoder")],
        must_deny=[],
        shared_tmp=[],
        deny_regexes=[],
    )


#: A stand-in benchmark that needs the container PDK (exercises the generic ``pdk`` path).
PDK_BENCH = "pdkbench"


@pytest.fixture()
def env(tmp_path, monkeypatch):
    pdk = tmp_path / "home/u/ext_bench_root/pdk"
    (pdk / "sky130A/libs.tech/ngspice").mkdir(parents=True)
    (pdk / "sky130A/libs.tech/ngspice/sky130.lib.spice").write_text("* lib\n")
    monkeypatch.setenv("PDK_ROOT", str(pdk))
    monkeypatch.setenv("EXT_BENCH_ROOT", str(tmp_path / "home/u/ext_bench_root"))
    monkeypatch.delenv(at.TOOLS_VENV_ENV, raising=False)
    # the generic container-PDK path (no shipped benchmark needs it; external adapters may)
    monkeypatch.setitem(at.NEEDS, PDK_BENCH, ("ngspice", "pdk"))
    return tmp_path


def test_needs_and_config(env):
    assert at.needs_for("sganalog") == ()  # not shipped in this repository
    assert at.needs_for("analogcoder") == ("ngspice", "pyspice")
    assert at.config("verilogeval") is None and at.tools_venv_for("rtllm") is None
    sg = at.config(PDK_BENCH)
    assert sg["setenv"]["PDK_ROOT"] == "/foss/pdks" and sg["setenv"]["PDK"] == "sky130A"
    assert "ngbehavior=hsa" in sg["spiceinit"]  # the IIC-OSIC-TOOLS switches
    ac = at.config("analogcoder")
    assert ac["tools_python"] == str(
        env / "home/u/ext_bench_root/venv_tools_analog/bin/python3"
    )
    assert (
        at.tools_venv_for("analogcoder")
        == env / "home/u/ext_bench_root/venv_tools_analog"
    )
    assert (
        at.LICENSES["PySpice"]["spdx"] == "GPL-3.0-only"
        and at.LICENSES["volare"]["spdx"] == "Apache-2.0"
    )


def test_ro_bind_map(env):
    cfg = at.config(PDK_BENCH)
    hide = [str(env / "home"), "/home", "/tmp"]
    # /foss/pdks outside every tmpfs root must exist on the host (read-only /)
    with pytest.raises(ValueError, match="/foss/pdks"):
        at.ro_bind_map(
            cfg, hide, exists=lambda p: p != "/foss/pdks" and Path(p).exists()
        )
    m = at.ro_bind_map(
        cfg, hide, exists=lambda p: p == "/foss/pdks" or Path(p).exists()
    )
    assert m == [[cfg["pdk_root"], "/foss/pdks"], [cfg["pdk_root"], "/home/ttuser/pdk"]]
    assert at.ro_bind_map(at.config("analogcoder"), hide) == []
    bad = {**cfg, "pdk_root": str(env / "nowhere")}
    with pytest.raises(ValueError, match="no sky130A"):
        at.ro_bind_map(
            bad, hide, exists=lambda p: p == "/foss/pdks" or Path(p).exists()
        )


def test_profile_and_bwrap_argv(env):
    from pdrl_loop.sandbox import linux_cage
    from pdrl_loop.sandbox.linux_cage import cage_exec_module

    s = _spec(env)
    hide = [str(env / "home"), str(env / "srv"), "/home", "/tmp"]
    cfg = at.config(PDK_BENCH)
    cfg["pdk_root"] = s.read_only[0]
    always = lambda p: True  # noqa: E731
    prof = linux_cage.build_profile(
        s,
        cli="/usr/lib/node_modules/claude/cli.js",
        cli_home=s.cli_dir + "/home",
        egress_dir=str(env / "eg"),
        sock_dir="/tmp/x",
        mode="inject",
        hide=hide,
        exists=always,
        analog=cfg,
    )
    assert prof["ro_bind_map"] == [
        [s.read_only[0], "/foss/pdks"],
        [s.read_only[0], "/home/ttuser/pdk"],
    ]
    assert (
        prof["setenv"]["PDK_ROOT"] == "/foss/pdks"
        and prof["setenv"]["HOME"] == s.cli_dir + "/home"
    )
    assert (
        prof["analog_tools"]["needs"] == ["ngspice", "pdk"]
        and "licenses" not in prof["analog_tools"]
    )
    assert prof["rw_binds"] == [s.workspace, s.cli_dir]  # nothing analog is writable
    cx = cage_exec_module()
    argv = cx.bwrap_argv(prof, "/tmp/x/a.sock", s.workspace, ["ngspice", "-b", "x.cir"])
    j = " ".join(argv)
    assert (
        f"--ro-bind {s.read_only[0]} /foss/pdks" in j
        and f"--ro-bind {s.read_only[0]} /home/ttuser/pdk" in j
    )
    # the container bind comes after the /home tmpfs (else it would be hidden) and before --chmod
    i_bind = argv.index("/foss/pdks")
    assert (
        argv.index("/home")
        < i_bind
        < min(i for i, x in enumerate(argv) if x == "--chmod")
    )
    env_in = cx.cage_env(
        prof,
        {
            "PATH": "/usr/bin",
            "PDK_ROOT": "/host/pdk",
            "ANTHROPIC_API_KEY": "sk-ant-x" * 3,
        },
    )
    assert env_in["PDK_ROOT"] == "/foss/pdks" and env_in["PDK"] == "sky130A"
    # a bind source that is not a read-only root, or a target over a protected path, is refused
    for bad in (
        {**cfg, "pdk_root": str(env / "home/u/ext_bench_root/src")},
        {**cfg, "container_roots": [s.protected[0]]},
        {**cfg, "container_roots": [s.workspace]},
    ):
        with pytest.raises(ValueError):
            linux_cage.build_profile(
                s,
                cli="/usr/lib/node_modules/claude/cli.js",
                cli_home=s.cli_dir + "/home",
                egress_dir=str(env / "eg"),
                sock_dir="/tmp/x",
                mode="inject",
                hide=hide,
                exists=always,
                analog=bad,
            )


def test_parse_ngspice():
    good = (
        "Note: Compatibility modes selected: hs a\n-i(vd) = 5.010462e-04\nPDRL_RC=0\n"
    )
    assert at.parse_ngspice(good)["ok"] and at.parse_ngspice(good)[
        "id_a"
    ] == pytest.approx(5.010462e-4)
    missing = (
        "Error: Could not find library file /foss/pdks/sky130A/libs.tech/ngspice/sky130.lib.spice\n"
        "PDRL_RC=1\n"
    )
    r = at.parse_ngspice(missing)
    assert not r["ok"] and r["errors"] and r["id_a"] is None
    assert not at.parse_ngspice("-i(vd) = 5e-04\nPDRL_RC=1\n")["ok"]


def _fake_run(outputs):
    def run(argv, timeout=60):
        key = " ".join(argv)
        for frag, (rc, out, err) in outputs.items():
            if frag in key:
                return subprocess.CompletedProcess(argv, rc, out, err)
        return subprocess.CompletedProcess(argv, 1, "", "unexpected")

    return run


def test_probe_in_cage_pass_and_fail(env):
    sg = at.config(PDK_BENCH)
    ok_out = {
        "command -v ngspice": (0, "/usr/local/bin/ngspice\nngspice-46\n", ""),
        "PDK_ROOT=$PDK_ROOT": (
            0,
            f"PDK_ROOT=/foss/pdks PDK=sky130A\n{sg['spiceinit']}",
            "",
        ),
        "libs.tech/ngspice/sky130.lib.spice": (0, "", ""),  # test -r on the ngspice lib
        "libs.tech/combined": (1, "", ""),  # host PDK has no combined lib here
        "touch": (0, "touch: Read-only file system\nrc=1\n", ""),
        "pdrl_probe.cir": (0, "-i(vd) = 5.01e-04\nPDRL_RC=0\n", ""),
    }
    # order matters for the fake: the sim command also names the ngspice lib, so match it first
    ordered = {"pdrl_probe.cir": ok_out.pop("pdrl_probe.cir"), **ok_out}
    r = at.probe_in_cage(_fake_run(ordered), sg)
    assert r["ok"], r["failures"]
    broken = {
        **ordered,
        "pdrl_probe.cir": (0, "Error: Could not find library file x\nPDRL_RC=1\n", ""),
    }
    r = at.probe_in_cage(_fake_run(broken), sg)
    assert not r["ok"] and "ngspice_sky130_sim" in r["failures"]
    writable = {**ordered, "touch": (0, "rc=0\n", "")}
    assert any(
        f.startswith("pdk_read_only")
        for f in at.probe_in_cage(_fake_run(writable), sg)["failures"]
    )

    ac = at.config("analogcoder")
    py_ok = {
        "command -v ngspice": (0, "ngspice-46\n", ""),
        "PYSPICE_PROBE": (
            0,
            'PYSPICE_PROBE {"python": "x", "pyspice": "1.5", "v_b": 0.5}\n',
            "",
        ),
    }
    assert at.probe_in_cage(_fake_run(py_ok), ac)["ok"]
    py_missing = {
        **py_ok,
        "PYSPICE_PROBE": (1, "", "ModuleNotFoundError: No module named 'PySpice'"),
    }
    r = at.probe_in_cage(_fake_run(py_missing), ac)
    assert (
        r["failures"] == ["pyspice_divider_sim"]
        and "PySpice" in r["checks"]["pyspice_divider_sim"]["stderr_tail"]
    )


def test_compat_and_scripts_compile():
    compile(at.PYSPICE_COMPAT, "sitecustomize.py", "exec")
    compile(at.PYSPICE_SCRIPT, "probe.py", "exec")
    assert (
        "sys.path" not in at.PYSPICE_COMPAT
    )  # the tools venv puts no extra path on sys.path


def test_install_binds_analog_config(env, monkeypatch):
    iso = pytest.importorskip("pdrl_bench.ext_common.isolation")
    from pdrl_bench.ext_common import bare_driver as bd
    from pdrl_loop.sandbox import linux_cage

    # install() repoints the repo modules' launcher: restore it after the test
    for mod, name in (
        (iso, "SANDBOX_EXEC"),
        (bd, "SANDBOX_EXEC"),
        (iso, "NETWORK_MODE"),
    ):
        monkeypatch.setattr(mod, name, getattr(mod, name))
    kw = linux_cage.install(benchmark="analogcoder")
    assert kw["prepare_fn"].keywords["analog"]["needs"] == ["ngspice", "pyspice"]
    assert (
        linux_cage.install(benchmark="verilogeval")["prepare_fn"] is linux_cage.prepare
    )


def test_diag_module_imports():
    from pdrl_loop.adapters import analogcoder_diag as d

    assert d.DEFAULT_TASKS[:3] == ["p19", "p23", "p24"] and "omp1" in d.VARIANTS
