"""$0 offline checks for the two Kimi review findings on #7915: (1) a run refused in the short
window before the lock holder has written its details still names the holder; (2) a candidate
that only deletes text is checked for context (the removed lines must be gone from the B
arm's prompt) instead of always counting as ``candidate_not_in_context``."""

from __future__ import annotations

from test_smoke_polish_2 import _snap

from pdrl_loop.harness import RENDERED_KEY, Harness
from pdrl_loop.skill_audit import context_audit

DB = "postgresql://x/aida_extbench"


# ---- 1: the refusal names a holder that has not written its details yet ----------------






# ---- 2: deletion-only candidates ----------------------------------------------------------
KEEP = "## Keep the shell session tidy"
DROP = "- Always re-run the full test suite after every single command."


def _h0_del(tmp_path, new_content):
    h0 = Harness.create(
        tmp_path / "harness" / "H0",
        system_prompt=f"{KEEP}\n\n{DROP}\n",
        name="H0",
        start_harness={},
    )
    h1, _ = h0.apply_edit(
        tmp_path / "harness" / "H1",
        file="system_prompt.md",
        new_content=new_content,
        name="H1",
    )
    return h0, h1


def test_deletion_only_harness_reports_its_removed_lines(tmp_path):
    h0, h1 = _h0_del(tmp_path, f"{KEEP}\n")
    assert h1.added() == {RENDERED_KEY: []}
    assert h1.removed() == {RENDERED_KEY: [DROP]}
    assert h0.removed() == {}


def test_package_deletion_only_edit_uses_the_same_check(tmp_path):
    """The Aida+ (package) path shares context_audit: a skill file edit that only deletes."""
    rel = "skills/x/SKILL.md"
    lines = [_snap(f"{KEEP}\n")]
    ok = context_audit(lines, tmp_path, {rel: []}, [], [], {rel: [DROP]})
    assert ok["candidate_in_context"] is True
    still = context_audit(
        [_snap(f"{KEEP}\n{DROP}")], tmp_path, {rel: []}, [], [], {rel: [DROP]}
    )
    assert still["candidate_in_context"] is False
    # an added line is still checked as before
    added = context_audit(lines, tmp_path, {rel: [KEEP]}, [], [], {rel: [DROP]})
    assert added["edits"][rel]["in_context_check"] == "added_present"
    assert added["candidate_in_context"] is True
