"""scripts/reproduce.py: every published record has a $0 regeneration that matches the
published numbers, a changed record is caught, a check that needs a VM is a SKIP (never a
pass), and `list` covers every shipped config with the hash its pre-registration really has."""

from __future__ import annotations

import hashlib
import importlib.util
import json
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

REPO = Path(__file__).resolve().parents[1]
SCRIPT = REPO / "scripts" / "reproduce.py"

_spec = importlib.util.spec_from_file_location("pdrl_reproduce", SCRIPT)
rp = importlib.util.module_from_spec(_spec)
sys.modules["pdrl_reproduce"] = rp
_spec.loader.exec_module(rp)

RECORD_CHECKS = ["analogcoder", "oracle_records", "preregs", "analysis_example"]


def _run(name, capsys):
    rep = rp.Report()
    rp.CHECKS[name](rep)
    capsys.readouterr()
    return rep


@pytest.mark.parametrize("name", RECORD_CHECKS)
def test_published_numbers_regenerate(name, capsys):
    rep = _run(name, capsys)
    assert rep.count("PASS") > 0
    assert [r for r in rep.rows if r[0] != "PASS"] == []


def test_every_results_dir_and_config_is_covered():
    dirs = sorted(p.name for p in (REPO / "results").iterdir() if p.is_dir())
    assert dirs == sorted(rp.RECORD_CHECKS)
    assert set(rp.RECORD_CHECKS.values()) <= set(rp.CHECKS)
    shipped = {p.stem for p in rp.CONFIGS.glob("*.json")}
    assert shipped == {c for c, _a, _cap in rp.PLAN_MATRIX}
    readme = (REPO / "README.md").read_text()
    experiments = (REPO / "docs" / "experiments.md").read_text()
    for d in dirs:  # the README table and the catalogue name every published record
        assert f"results/{d}" in readme, d
        assert f"results/{d}" in experiments, d
        assert (REPO / "results" / d / "README.md").is_file(), d


def _copy_results(tmp_path, monkeypatch):
    dst = tmp_path / "results"
    shutil.copytree(REPO / "results", dst)
    monkeypatch.setattr(rp, "RESULTS", dst)
    monkeypatch.setattr(rp, "ORACLES", dst / "oracle_2026-11-11")
    return dst


@pytest.mark.parametrize(
    "check, rel, old, new",
    [
        ("oracle_records", "oracle_2026-11-11/README.md", "| 22 | 19 | p18, p19, p20 |", "| 22 | 20 | p18, p19 |"),
        ("oracle_records", "oracle_2026-11-11/oracle_analogcoder.json", '"n_pass": 19', '"n_pass": 20'),
        ("analogcoder", "analogcoder_2026-11-11/runs.csv", None, None),
    ],
)
def test_a_changed_record_is_caught(check, rel, old, new, tmp_path, monkeypatch, capsys):
    dst = _copy_results(tmp_path, monkeypatch)
    f = dst / rel
    text = f.read_text()
    if old is None:  # flip the pass bit of the first final-stage run
        lines = text.splitlines()
        i = next(i for i, ln in enumerate(lines) if ln.split(",")[1] == "final")
        cells = lines[i].split(",")
        cells[7] = "0" if cells[7] == "1" else "1"
        lines[i] = ",".join(cells)
        f.write_text("\n".join(lines) + "\n")
    else:
        assert old in text
        f.write_text(text.replace(old, new, 1))
    rep = _run(check, capsys)
    assert rep.count("FAIL") >= 1


def test_a_check_that_needs_a_vm_is_a_skip_not_a_pass(capsys):
    rep = _run("remote_oracles", capsys)
    assert [s for s, _w, _m in rep.rows] == ["SKIP"]
    assert "verify" in rep.rows[0][2]


def test_check_exit_codes(monkeypatch, capsys):
    assert rp.main(["check", "--only", "nope"]) == 2
    assert rp.main(["check", "--only", "preregs", "--only", "oracle_records"]) == 0
    out = capsys.readouterr().out
    assert "0 failed" in out and "== plans" not in out

    def boom(rep):
        raise RuntimeError("broken check")

    monkeypatch.setitem(rp.CHECKS, "preregs", boom)
    assert rp.main(["check", "--only", "preregs"]) == 1
    assert "RuntimeError: broken check" in capsys.readouterr().out


def test_plan_of_a_pinned_config_prints_the_documented_numbers(tmp_path):
    rc, out, err = rp._plan("paper_analogcoder_claude", "ext:analogcoder", 120, tmp_path)
    assert rc == 0, err
    for needle in rp.PLAN_MUST_PRINT[("paper_analogcoder_claude", "ext:analogcoder")]:
        assert needle in out
    doc = (REPO / "docs/reproduce/analogcoder_2026-11-11.md").read_text()
    assert "cap needed $108.98-$119.83" in doc and "346 at 2 rounds" in doc


def test_list_covers_every_config_with_true_hashes(capsys):
    exps = rp.experiments()
    assert len({e["id"] for e in exps}) == len(exps)
    shipped = {p.stem for p in rp.CONFIGS.glob("*.json")}
    # full_analogcoder is the older AnalogCoder-only form of full_claude (docs/experiments.md)
    assert shipped - {e["config"] for e in exps} == {"full_analogcoder"}
    assert {e["benchmark"] for e in exps} == {"all", "analogcoder"}
    for e in exps:
        assert e["cost"] in ("$0", "paid", "$0 model; VM time")
        if e["cost"] == "paid":
            assert e["cap_usd"] not in ("-", None, "") and e["expected_spend"]
        if e["record"] not in ("-", "results/*"):
            assert (REPO / e["record"]).is_dir(), e["record"]
        if e["prereg_sha256"]:
            got = hashlib.sha256((REPO / e["prereg_path"]).read_bytes()).hexdigest()
            assert got == e["prereg_sha256"] == e["prereg"]
    by = {e["id"]: e for e in exps}
    assert by["paper-analogcoder"]["prereg"].startswith("42a148b822b3")
    assert by["screen-analogcoder"]["prereg"] == "none" and by["regenerate-published"]["cost"] == "$0"
    # the caps and spends quoted in the list are the catalogue's
    doc = (REPO / "docs" / "experiments.md").read_text()
    assert "| 120 | $50.32 |" in doc and "| $36-92 | 105 |" in doc
    assert rp.main(["list"]) == 0
    text = capsys.readouterr().out
    assert "paper_analogcoder_claude  42a148b822b3" in text and "$0 plan:" in text
    assert rp.main(["list", "--json"]) == 0
    assert len(json.loads(capsys.readouterr().out)) == len(exps)


def test_entry_script(tmp_path):
    sh = REPO / "scripts" / "reproduce.sh"
    env = {"PATH": "/usr/bin:/bin", "PDRL_PY": sys.executable}
    assert subprocess.run(["bash", "-n", str(sh)]).returncode == 0
    p = subprocess.run(["bash", str(sh)], capture_output=True, text=True, env=env)
    assert p.returncode == 2 and "reproduce.sh check" in p.stdout
    p = subprocess.run(["bash", str(sh), "list"], capture_output=True, text=True, env=env, cwd=tmp_path)
    assert p.returncode == 0 and "paper-analogcoder" in p.stdout
    p = subprocess.run(["bash", str(sh), "check", "--only", "oracle_records"], capture_output=True, text=True, env=env, cwd=tmp_path)
    assert p.returncode == 0 and "0 failed" in p.stdout
