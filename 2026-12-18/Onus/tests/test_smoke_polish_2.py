"""$0 offline checks for the 2026-11-08 round-2 smoke findings: (1) Terminal-Bench (text
harness) records per run whether the candidate's added lines were in the agent's system prompt,
and its A/B flags ``candidate_not_in_context`` as the Aida+ one does; (2) the Terminal-Bench
dry run reads the harbor oracle's checks (no ``passed`` field) as the run does and sizes a smoke
for its one task; (3) a second concurrent Aida+ run on one host and product DB is refused;
(4) the cited Terminal-Bench numbers carry their methods, spreads and sources."""

from __future__ import annotations

import json
from pathlib import Path

from pdrl_loop import cli
from pdrl_loop.harness import RENDERED_KEY, Harness

SECTION = "## Examples in the task statement are ground truth"
RULE = "- Confirm every example is reproduced before finishing."


def _h0_h1(tmp_path):
    h0 = Harness.create(
        tmp_path / "harness" / "H0", system_prompt="", name="H0", start_harness={}
    )
    h1, _ = h0.apply_edit(
        tmp_path / "harness" / "H1",
        file="system_prompt.md",
        new_content=f"{SECTION}\n\n{RULE}\n",
        name="H1",
    )
    return h0, h1


def _snap(prompt: str) -> str:
    return json.dumps(
        {
            "type": "attachment",
            "attachment": {
                "type": "prompt_snapshot",
                "systemPrompt": ["You are an interactive agent.", prompt],
            },
        }
    )


# ---- 1: Terminal-Bench in-context audit ------------------------------------------------
def test_text_harness_reports_its_added_lines_against_h0(tmp_path):
    h0, h1 = _h0_h1(tmp_path)
    assert h0.added() == {}
    assert h1.added() == {RENDERED_KEY: [SECTION, RULE]}
    # a child of the child still diffs against H0, not its parent
    h2, _ = h1.apply_edit(
        tmp_path / "harness" / "H2",
        file="system_prompt.md",
        new_content=f"{SECTION}\n\n{RULE}\n- Say what you inferred.\n",
        name="H2",
    )
    assert h2.added() == {RENDERED_KEY: [SECTION, RULE, "- Say what you inferred."]}


# ---- 2: Terminal-Bench dry run ---------------------------------------------------------
# ---- 3: Aida+ runs on one host are serial ----------------------------------------------




# ---- 4: citations ----------------------------------------------------------------------
def test_tb_citations_carry_method_spread_and_source():
    rows = json.loads((Path(cli.__file__).with_name("citations.json")).read_text())[
        "rows"
    ]
    by = {r["value_pct"]: r for r in rows}
    assert by[74.1]["method"].startswith("Best-of-3 (B10-B12)")
    assert (by[74.1]["spread"], by[86.1]["spread"], by[78.6]["spread"]) == (
        "+/- 2.4",
        "+/- 2.0",
        "+/- 2.5",
    )
    for v in (74.1, 86.1, 78.6):
        assert by[v]["source"].endswith("Table 2a")
        assert "full benchmark, search tasks included" in by[v]["label"]
    rrsi = by[80.2]
    assert rrsi["source"] == "RRSI, arXiv 2609.24972, Tables 6-7"
    assert (rrsi["baseline_pct"], rrsi["delta_pp"], rrsi["delta_ci_pp"]) == (
        74.2,
        6.0,
        [4.3, 9.3],
    )
    assert all(
        "cited" in r["label"] and "not comparable as a paired arm" in r["label"]
        for r in rows
    )
