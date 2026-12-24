"""$0 reproducibility of the published AnalogCoder result (results/analogcoder_2026-11-11/).

The published per-run table (runs.csv) and judge/fixer call table (model_calls.csv) must
re-derive the published numbers with the loop's own pairing and statistics: H0 78.9%, H-PD
82.1%, +3.2 pp, 95% CI [-3.2, 10.5], permutation p_gain 0.27, both A/B rejections, and the
$50.32 spend. Also: the published files carry no transcript / grader / machine data, and the
paper config dry-runs from the repository alone with the published oracle file."""

from __future__ import annotations

import csv
import json
import shutil
from pathlib import Path

from pdrl_loop import cli
from pdrl_loop.publish import RUN_COLUMNS, rebuild_published, scrubber

REPO = Path(__file__).resolve().parents[1]
PUB = REPO / "results" / "analogcoder_2026-11-11"


def test_published_table_rebuilds_the_headline():
    rb = rebuild_published(PUB)
    bad = [c for c in rb["checks"] if not c["ok"]]
    assert not bad, bad
    assert rb["ok"] and len(rb["checks"]) >= 30
    f = rb["final"]
    assert (f["n_tasks"], f["k_per_arm"]) == (19, 5)
    assert round(100 * f["h0"]["pass_rate"], 1) == 78.9
    assert round(100 * f["hpd"]["pass_rate"], 1) == 82.1
    assert round(f["delta_pp"], 1) == 3.2
    assert [round(x, 1) for x in f["delta_ci_pp"]] == [-3.2, 10.5]
    assert round(f["permutation"]["p_gain"], 2) == 0.27
    assert f["reading"] == "not proven"
    assert rb["n_excluded_infra"] == 0
    bd = {g: v["final"] for g, v in rb["breakdown"].items()}
    assert {g: v["n_tasks"] for g, v in bd.items()} == {
        "headroom": 4, "always_pass": 11, "no_prior": 4,
    }  # fmt: skip
    assert round(bd["headroom"]["delta_pp"], 1) == 5.0
    ab = {a["stage"]: a["decision"] for a in rb["ab"]}
    assert set(ab) == {"dispose", "dispose_r2c1"}
    assert not ab["dispose"]["accept"] and not ab["dispose_r2c1"]["accept"]
    assert round(ab["dispose"]["bootstrap"]["lower_bound"], 2) == -0.10
    assert round(ab["dispose_r2c1"]["bootstrap"]["lower_bound"], 2) == -0.30
    s = rb["spend"]
    assert s["n_agent_runs"] == 346 and s["n_model_calls"] == 8
    assert round(s["agent_runs_usd"], 2) == 48.42
    assert round(s["judges_fixer_usd"], 2) == 1.90
    assert round(s["total_usd"], 2) == 50.32


def test_cli_rebuild_published_exit_codes(tmp_path, capsys):
    assert cli.main(["rebuild-results", "--published", str(PUB)]) == 0
    out = capsys.readouterr().out
    assert "H0 78.9%  H-PD 82.1%" in out and "checks match the published files" in out
    # a single flipped final outcome must be caught (the check is not vacuous)
    pub = tmp_path / "pub"
    shutil.copytree(PUB, pub)
    rows = list(csv.DictReader((pub / "runs.csv").open()))
    row = next(r for r in rows if r["stage"] == "final" and r["arm"] == "H0")
    row["passed"] = "0" if row["passed"] == "1" else "1"
    with (pub / "runs.csv").open("w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=list(RUN_COLUMNS), lineterminator="\n")
        w.writeheader()
        w.writerows(rows)
    assert cli.main(["rebuild-results", "--published", str(pub)]) == 1
    assert "MISMATCH final." in capsys.readouterr().out


def test_published_files_are_aggregate_and_scrubbed():
    names = {p.relative_to(PUB).as_posix() for p in PUB.rglob("*") if p.is_file()}
    for banned in ("runs.jsonl", "calls.jsonl", "ledger.jsonl", "jury.json", "state.json"):
        assert banned not in names
    assert not any(n.startswith(("transcripts/", "grader/", "work/", "jury/")) for n in names)
    with (PUB / "runs.csv").open() as fh:
        assert tuple(next(csv.reader(fh))) == RUN_COLUMNS
    text = "\n".join((PUB / n).read_text() for n in sorted(names))
    for s in ("/srv/", "/home/", "/Us" + "ers/", ".internal", "gserviceaccount", "aida-evaluation"):
        assert s not in text, s
    man = json.loads((PUB / "manifest.json").read_text())
    assert man["identity"]["agent"] == "bare" and man["run_id"] == "analogcoder-14-d8caf4e"
    assert "project" not in man["vm"] and "host" not in man["vm"]
    split = json.loads((PUB / "split.json").read_text())
    assert split["prereg"]["path"] == "prereg/analogcoder_2026-11-10.md"


def test_scrubber_replaces_machine_values():
    man = {"vm": {"project": "proj-x", "host": "vm1.zone.c.proj-x.internal"}}
    s = scrubber(man)
    got = s({
        "vm": man["vm"],
        "argv": ["/home/u/pdrl/code/abc-1/loop/pdrl_loop/__main__.py", "/srv/pdrl-runs/r1",
                 "/home/u/pdrl/code/abc-1/TA2", "/Us" + "ers/someone/x", "id proj-x"],
        "grader": "aida-evaluation/benchmarks/analogcoder",
    })  # fmt: skip
    assert got["vm"] == {}
    assert got["argv"] == [
        "<code>/src/pdrl_loop/__main__.py", "$PDRL_STORE/r1", "<code>", "~/x",
        "id <gcp-project>",
    ]  # fmt: skip
    assert got["grader"] == "src/pdrl_bench/analogcoder"


def test_paper_dry_run_from_the_repo_reproduces_the_published_split(
    tmp_path, monkeypatch, capsys
):
    def no_dataset(*_a, **_k):
        raise FileNotFoundError("no grader venv here")

    monkeypatch.setattr("pdrl_loop.adapters.make_dataset", no_dataset)
    assert cli.main(["prereg-check", "--config", "paper_analogcoder_claude", "--repo",
                     str(REPO)]) == 0  # fmt: skip
    assert '"verified": true' in capsys.readouterr().out
    rc = cli.main([
        "run", "--adapter", "ext:analogcoder", "--config", "paper_analogcoder_claude",
        "--cap-usd", "120", "--dry-run", "--oracle-run",
        str(PUB / "oracle_analogcoder.json"), "--runs-root", str(tmp_path / "store"),
    ])  # fmt: skip
    io = capsys.readouterr()
    assert rc == 0, io.err
    split = json.loads((PUB / "split.json").read_text())
    g = split["groups"]
    assert f"headroom = search = check ({len(g['headroom'])}): " in io.out
    for t in g["headroom"]:
        assert f" {t} " in io.out
    ab = json.loads((PUB / "ab_report.json").read_text())
    prot = ", ".join(sorted(ab["protected"], key=lambda t: int(t[1:])))  # pool order
    assert f"protected (fixed, distinct from check): {prot}" in io.out
    assert "registered sizes match: True" in io.out
    assert "(document verified: True)" in io.out
