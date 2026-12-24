"""$0 test of `pdrl_loop annotate`: it appends, never rewrites run history."""

from __future__ import annotations

import json

from pdrl_loop.cli import main


def test_annotate_appends_without_rewriting(tmp_path):
    rd = tmp_path / "tb-6"
    rd.mkdir()
    man = {"run_id": "tb-6", "cap_usd": 17.5, "argv": ["run"]}
    (rd / "manifest.json").write_text(json.dumps(man))
    ev0 = json.dumps({"stage": "run", "phase": "end"}) + "\n"
    (rd / "events.jsonl").write_text(ev0)
    args = ["annotate", "--run", str(rd), "--note", "seeded", "--seeded-from", "tb-5"]
    assert main(args + ["--cap-from", "17", "--cap-to", "17.5"]) == 0
    m = json.loads((rd / "manifest.json").read_text())
    assert m["cap_usd"] == 17.5 and m["argv"] == ["run"]
    assert m["seeded_from"] == {"run": "tb-5", "recorded_by": "annotation"}
    assert m["cap_usd_original"] == 17.0
    assert m["annotations"][0]["cap_change"] == {"from_usd": 17.0, "to_usd": 17.5}
    lines = (rd / "events.jsonl").read_text().splitlines()
    assert lines[0] + "\n" == ev0
    assert json.loads(lines[1])["stage"] == "annotation"
    assert main(args) == 0  # a second note appends, the first one is kept
    m = json.loads((rd / "manifest.json").read_text())
    assert len(m["annotations"]) == 2 and m["cap_usd_original"] == 17.0
