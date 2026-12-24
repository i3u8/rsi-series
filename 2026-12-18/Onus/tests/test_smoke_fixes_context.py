"""$0 offline checks for the 2026-11-08 Aida+ smoke finding: every candidate was a NEW skill
file that Aida+ saw listed but never opened, so each A/B was an A/A. Now (1) the fixer may only
edit text that reaches the agent (a prompt fragment its system prompt carries, or a skill it
opened), (2) the candidate probe checks the edit against the ASSEMBLED prompt, (3) every turn
records whether the candidate was in the system prompt the CLI kept (``prompt_snapshot``) or an
edited file was opened, and an A/B whose candidate never reached the agent is
``candidate_not_in_context``: infra, not a rejection. Also: the dry run and the loop price the
final-stage reserve with one computation, ``teardown_all.sh NAME`` deletes only NAME, and
``ship_code`` reports every failed shipment step."""

from __future__ import annotations

import json
import subprocess

import pytest
from test_fleet_scripts import _SSH_STUB, FLEET, _stubbed

from pdrl_loop.cost import CostGuard
from pdrl_loop.fixer import validate_reply_shape
from pdrl_loop.llm import FakeLLM
from pdrl_loop.skill_audit import (
    candidate_context,
    context_audit,
    system_prompt_of,
)

FRAG = "_shared/template_fragments/response_style.md"
UNUSED = "_shared/template_fragments/unused.md"
NEW_SKILL = "AidaPlus/skills/verify-before-done/SKILL.md"


def _snap(prompt: str) -> str:
    return json.dumps(
        {
            "type": "attachment",
            "attachment": {"type": "prompt_snapshot", "systemPrompt": [prompt]},
        }
    )


def _listing(names: list[str]) -> str:
    return json.dumps(
        {
            "type": "attachment",
            "attachment": {
                "type": "skill_listing",
                "content": "\n".join(f"- AidaPlus:{n}: use before done" for n in names),
            },
        }
    )


# ---- (1) the smoke's A/A, reproduced on its transcript shape --------------------------


def test_fragment_edit_in_the_captured_prompt_is_in_context(tmp_path):
    tree = tmp_path / "tree"
    (tree / FRAG).parent.mkdir(parents=True)
    (tree / FRAG).write_text(
        "## Response Style\n\nAnswer plainly.\nRe-read the spec.\n"
    )
    prompt = "BARE\n\n---\n\n## Response Style\n\nAnswer plainly.\nRe-read the spec."
    ctx = context_audit(
        [_snap(prompt)], tree, {FRAG: ["Re-read the spec."]}, [], [FRAG]
    )
    assert ctx["candidate_in_context"] is True and ctx["fragments_in_prompt"] == [FRAG]
    # no prompt captured and nothing opened: fail closed
    none = context_audit([], tree, {FRAG: ["Re-read the spec."]}, [], [FRAG])
    assert none["candidate_in_context"] is False and none["prompt_captured"] is False




def test_system_prompt_of_reads_the_first_snapshot():
    assert system_prompt_of(["not json", _snap("A"), _snap("B")]) == "A"
    assert system_prompt_of([_listing(["x"])]) is None


# ---- (2) the fixer targets the always-loaded surface -----------------------------------
def _fixer_llm(tmp_path, reply):
    g = CostGuard(0.0, tmp_path / "ledger.jsonl", fake=True)
    return FakeLLM(g, lambda role, prompt: reply(prompt))






# ---- (3) the candidate probe checks the ASSEMBLED prompt --------------------------------




# ---- (4) the A/B flags an A/A as infra ---------------------------------------------------








def test_candidate_context_counts_scored_runs_only():
    rec = lambda inc, infra=False: {  # noqa: E731
        "prompt_context": {"candidate_in_context": inc, "edits": {}},
        "infra_error": infra,
    }
    assert candidate_context([rec(True, infra=True), rec(False)])["in_context"] is False
    assert candidate_context([rec(False), rec(True)])["in_context"] is True
    assert candidate_context([{"passed": True}])["applies"] is False  # text harness


# ---- (5) one final-reserve computation for the dry run and the loop ----------------------


# ---- (6) fixer reply shape: defaults only for omitted fields -----------------------------
@pytest.mark.parametrize(
    "test",
    [
        {"file": 0, "must_contain": ["marker"]},
        {"file": None},
        {"must_contain": ""},
        {"must_not_contain": 0},
        {"must_contain": None},
    ],
)
def test_reply_shape_rejects_falsey_wrong_types(test):
    with pytest.raises(ValueError):
        validate_reply_shape({"edits": [], "unit_test": test})


def test_reply_shape_rejects_a_null_unit_test_and_defaults_an_omitted_one():
    with pytest.raises(ValueError):
        validate_reply_shape({"unit_test": None})
    assert validate_reply_shape({}) == {}
    assert validate_reply_shape({"unit_test": {"must_contain": []}}) == {
        "must_contain": []
    }


# ---- (7) fleet: teardown_all respects names; ship_code reports every failure -------------
_GCLOUD_STUB = r"""#!/bin/bash
S="$STUB_DIR"; args="$*"; printf '%s\n' "$args" >> "$S/gcloud.log"
# a re-list by name (teardown checks the resource is ABSENT) sees only that name
nm=""; [[ "$args" =~ name=([A-Za-z0-9_-]+) ]] && nm="${BASH_REMATCH[1]}"
sel() { if [[ -n "$nm" ]]; then grep "^$nm\( \|$\)" "$1"; else cat "$1"; fi; }
touch "$S/fws_deleted"
case "$args" in
  *"instances list"*) if [[ "$args" == *"zone.basename"* ]]; then sel "$S/instances"; else sel "$S/instances" | cut -d' ' -f1; fi ;;
  *"instances delete"*) n=$(echo "$args" | sed -E 's/.*instances delete ([^ ]+).*/\1/'); grep -v "^$n " "$S/instances" > "$S/i.tmp"; mv "$S/i.tmp" "$S/instances" ;;
  *"disks list"*) sel "$S/disks" ;;
  *"disks delete"*) n=$(echo "$args" | sed -E 's/.*disks delete ([^ ]+).*/\1/'); grep -v "^$n " "$S/disks" > "$S/d.tmp"; mv "$S/d.tmp" "$S/disks" ;;
  *"firewall-rules list"*) [ -s "$S/fws_deleted" ] || echo pdrl-eval-ssh-from-mac ;;
  *"firewall-rules delete"*) echo x >> "$S/fws_deleted" ;;
esac
exit 0
"""


def _teardown(tmp_path, *names):
    env, stub = _stubbed(tmp_path)
    (stub / "bin" / "gcloud").write_text(_GCLOUD_STUB)
    (stub / "bin" / "gcloud").chmod(0o755)
    (stub / "instances").write_text("pdrl-eda us-west1-b\nother-vm us-west1-b\n")
    (stub / "disks").write_text("pdrl-eda-data us-west1-b\nother-vm us-west1-b\n")
    p = subprocess.run(
        ["bash", str(FLEET / "teardown_all.sh"), *names],
        env=env,
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert p.returncode == 0, p.stderr
    return (stub / "gcloud.log").read_text(), p.stdout


def test_teardown_all_with_names_deletes_only_those(tmp_path):
    log, out = _teardown(tmp_path, "pdrl-eda")
    assert "instances delete pdrl-eda " in log
    assert "instances delete other-vm" not in log and "disks delete other-vm" not in log
    assert "firewall-rules delete" not in log and "networks delete" not in log
    assert (
        "keep other-vm (not named)" in out and "1 other project=pdrl-eval VM(s)" in out
    )


def test_teardown_all_without_names_deletes_everything(tmp_path):
    log, _ = _teardown(tmp_path)
    for want in (
        "instances delete pdrl-eda ",
        "instances delete other-vm ",
        "disks delete other-vm",
        "firewall-rules delete pdrl-eval-ssh-from-mac",
        "networks delete",
    ):
        assert want in log, want


@pytest.mark.parametrize("fail,rc", [("rsync", 1), ("env", 4), (None, 0)])
def test_ship_code_reports_every_failed_step(tmp_path, fail, rc):
    env, stub = _stubbed(tmp_path)
    ssh = _SSH_STUB.replace(
        'case "$cmd" in',
        'case "$cmd" in\n  *repo_env.sh*) [ -f "$S/fail_env" ] && exit 1; cat > /dev/null ;;',
        1,
    )
    (stub / "bin" / "ssh").write_text(ssh)
    (stub / "bin" / "rsync").write_text(
        '#!/bin/bash\nprintf \'%s\\n\' "$*" >> "$STUB_DIR/rsync.log"\n'
        '[ -f "$STUB_DIR/fail_rsync" ] && exit 23\nexit 0\n'
    )
    if fail == "rsync":
        (stub / "fail_rsync").write_text("")
    if fail == "env":
        (stub / "fail_env").write_text("")
    p = subprocess.run(
        [
            "bash",
            "-c",
            f'source "{FLEET}/common.sh"; rc=0; ship_code pdrl-eda || rc=$?; '
            'echo "rc=$rc sha=${REPO_SHA:-unset}"',
        ],
        env=env,
        capture_output=True,
        text=True,
        timeout=60,
    )
    last = p.stdout.strip().splitlines()[-1]
    assert last.startswith(f"rc={rc} "), (last, p.stderr[-800:])
    assert (last.endswith("sha=unset")) == (fail is not None)
    if fail == "rsync":
        assert (
            len((stub / "rsync.log").read_text().splitlines()) == 1
        )  # stopped at once
