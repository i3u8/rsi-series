"""$0 offline checks for the PD-RL measurement fixes after the 2026-11-11 AnalogCoder paper run:

1. followed-change grounding: the fixer sees the agent's real tool calls; a spec that matches
   no transcript of the round is null (``spec_matched_nothing``) and sends no "not acted on"
   note; a spec that matches no pre-A/B incumbent run is flagged ``spec_unvalidated``;
2. the Kimi judge seat: a per-seat output cap, one "answer in JSON now" retry on an empty or
   unparseable reply (``retried_empty``), the cost reservation at the raised cap;
3. teardown: key shred first with an explicit line, full log saved, success = absent on re-list;
4. the run tracker (``pdrl_loop tracker``) on fixture run dirs.
No model call, no gcloud, no ssh."""

from __future__ import annotations

import datetime as dt
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

from pdrl_loop import behaviour, fixer, jury, results, run_tracker
from pdrl_loop.leak import LeakTerms
from pdrl_loop.llm import LLMResult

LOOP = Path(__file__).resolve().parents[1] / "src"  # holds the pdrl_loop package
FLEET = Path(__file__).resolve().parents[1] / "fleet"
BASH = "/bin/bash" if Path("/bin/bash").exists() else shutil.which("bash")

# ---------------------------------------------------------------------------------- helpers
PYSPICE_CODE = (
    "exec(open('design.py').read())\nan = sim.dc(Vin=slice(0, 1.8, 0.01))\nfor r in [1e3, 2e3]:\n    print(r)\n"
)


def _transcript(tmp: Path, name: str, calls: list[dict], texts=(), outputs=()) -> str:
    """A stream-json transcript: assistant tool calls + text, user tool results."""
    lines = []
    for c in calls:
        lines.append(
            {
                "type": "assistant",
                "message": {"content": [{"type": "tool_use", **c}]},
            }
        )
    for t in texts:
        lines.append({"type": "assistant", "message": {"content": [{"type": "text", "text": t}]}})
    for o in outputs:
        lines.append(
            {
                "type": "user",
                "message": {"content": [{"type": "tool_result", "content": o}]},
            }
        )
    p = tmp / f"{name}.jsonl"
    p.write_text("\n".join(json.dumps(x) for x in lines) + "\n")
    return str(p)


def _pyspice_rec(tmp: Path, name: str, *, passed=False, extra_calls=()) -> dict:
    calls = [
        {"name": "Bash", "input": {"command": "python3 - <<'EOF'\n" + PYSPICE_CODE}},
        *extra_calls,
    ]
    return {
        "run_id": name,
        "passed": passed,
        "transcript_raw": _transcript(tmp, name, calls, outputs=["GRADER SAYS: required_gain not met"]),
    }


#: The analogcoder-14 round-1 spec: a SPICE deck idiom this PySpice agent never writes.
DECK_SPEC = behaviour.validate_spec(
    {
        "summary": "includes the delivered file in a testbench deck and runs a sweep",
        "all_of": [{"input": r"\.include\s+\S+"}],
        "any_of": [{"input": r"\.tran\s+\S+\s+\S+"}],
    }
)
#: The same intent in the agent's own idiom.
PYSPICE_SPEC = behaviour.validate_spec(
    {
        "summary": "runs a PySpice DC sweep of a source",
        "all_of": [{"input": r"\.dc\(\s*\w+\s*=\s*slice\("}],
    }
)


# ---------------------------------------------------- 1. followed-change grounding (a, b, c)
def test_tool_excerpts_show_the_agents_real_calls_redacted_and_never_tool_output(
    tmp_path,
):
    terms = LeakTerms()
    terms.ids.add("p8")
    terms.modules.add("Vin")
    recs = [
        _pyspice_rec(tmp_path, "fail1"),
        _pyspice_rec(
            tmp_path,
            "pass1",
            passed=True,
            extra_calls=[{"name": "Bash", "input": {"command": "echo PASSING-ONLY"}}],
        ),
        {**_pyspice_rec(tmp_path, "infra1"), "infra_error": True},
    ]
    ex = behaviour.tool_excerpts(recs, terms)
    blob = "\n".join(ex)
    assert ex and "Bash:" in blob
    assert "sim.dc(" in blob and "exec(open(" in blob  # the PySpice idiom reaches the fixer
    assert "PASSING-ONLY" not in blob  # failing runs only
    assert "GRADER SAYS" not in blob  # tool output never
    assert "Vin=" not in blob and behaviour.REDACTED in blob  # leak terms redacted
    assert len(blob) <= behaviour.EXCERPT_TOTAL_CHARS + len(ex)


def test_fixer_prompt_carries_the_excerpts_and_the_idiom_instruction(tmp_path):
    from pdrl_loop.harness import Harness

    h0 = tmp_path / "H0"
    h0.mkdir()
    (h0 / "system_prompt.md").write_text("Be careful.\n")
    seen = []

    class _LLM:
        def call(self, role, model, prompt, **kw):
            seen.append(prompt)
            raise RuntimeError("stop after the prompt")

    fixer.propose(
        _LLM(),
        Harness(h0),
        {"category": "no-self-verification", "summary": "s"},
        LeakTerms(),
        tmp_path / "out",
        excerpts=['Bash: {"command": "exec(open(\'design.py\').read())"}'],
    )
    assert seen and "TOOL CALLS THE AGENT ACTUALLY MADE" in seen[0]
    assert "exec(open('design.py').read())" in seen[0]
    # no excerpts: the old instructions only
    assert "TOOL CALLS" not in fixer.behaviour_block(None)


def test_validate_on_flags_a_spec_that_matches_no_incumbent_run(tmp_path):
    recs = [_pyspice_rec(tmp_path, f"h0_{i}") for i in range(3)]
    bad = behaviour.validate_on(DECK_SPEC, recs, timeout_s=None)
    assert bad["status"] == behaviour.SPEC_UNVALIDATED
    assert bad["n_read"] == 3 and bad["n_matched"] == 0
    assert bad["pattern_hits"] == {"all_of": [0], "any_of": [0]}
    good = behaviour.validate_on(PYSPICE_SPEC, recs, timeout_s=None)
    assert good["status"] == "validated" and good["n_matched"] == 3
    assert behaviour.validate_on(None, recs) is None


def _ab_recs(tmp: Path, spec: dict, n: int = 3) -> tuple[list[dict], list[dict]]:
    b, a = [], []
    for i in range(n):
        rb = _pyspice_rec(tmp, f"b{i}")
        rb["arm"] = "B"
        rb["followed_change"] = behaviour.followed(rb, [spec], timeout_s=None)["value"]
        b.append(rb)
        ra = _pyspice_rec(tmp, f"a{i}")
        ra["arm"] = "A"
        a.append(ra)
    return b, a


def test_spec_that_matched_nothing_is_null_and_sends_no_ignored_note(tmp_path):
    """analogcoder-14 round 1: 0/35 in both arms by construction. Before the fix the rate
    was 0.0 and the fixer was told 'not acted on 35/35'."""
    b, a = _ab_recs(tmp_path, DECK_SPEC)
    pre = behaviour.validate_on(DECK_SPEC, [_pyspice_rec(tmp_path, "h0")], timeout_s=None)
    fc = behaviour.summarize(b, a, DECK_SPEC, {}, rendered=True, pre_ab=pre)
    assert fc["n_followed"] == 0 and fc["n_matched"] == 3
    assert fc["rate"] is None and fc["control_rate"] is None
    assert fc["null_reason"] == behaviour.SPEC_MATCHED_NOTHING
    assert fc["reliable"] is False
    assert fc["spec_validation"]["status"] == behaviour.SPEC_UNVALIDATED
    assert behaviour.ignored_note(fc, {}) is None


def test_spec_that_matched_a_pre_ab_run_still_sends_the_note(tmp_path):
    """Positive control: the spec recognises the agent's idiom (an incumbent run matched), so
    a B arm that never shows it is a real 'not acted on'."""
    b, a = _ab_recs(tmp_path, DECK_SPEC)
    deck = _transcript(
        tmp_path,
        "h0deck",
        [
            {
                "name": "Bash",
                "input": {"command": "printf '.include x.sp\\n.tran 1n 1u'"},
            }
        ],
    )
    pre = behaviour.validate_on(DECK_SPEC, [{"run_id": "h0d", "transcript_raw": deck}], timeout_s=None)
    assert pre["status"] == "validated"
    fc = behaviour.summarize(b, a, DECK_SPEC, {}, rendered=True, pre_ab=pre)
    assert fc["rate"] == 0.0 and fc["null_reason"] is None and fc["reliable"] is True
    assert "not acted on in 3/3" in behaviour.ignored_note(fc, {})


def test_results_report_the_unreliable_measure(tmp_path):
    b, a = _ab_recs(tmp_path, DECK_SPEC)
    pre = behaviour.validate_on(DECK_SPEC, [_pyspice_rec(tmp_path, "h0")], timeout_s=None)
    fc = behaviour.summarize(b, a, DECK_SPEC, {}, rendered=True, pre_ab=pre)
    rd = tmp_path / "run"
    rd.mkdir()
    (rd / "ab_report.json").write_text(
        json.dumps(
            {
                "ab_stage": "dispose",
                "candidate": {"name": "H1"},
                "decision": {"accept": False},
                "followed_change": fc,
                "fixer_note_next_round": None,
            }
        )
    )
    rep = results.followed_report(rd, [])
    x = rep["ab"][0]
    assert x["null_reason"] == behaviour.SPEC_MATCHED_NOTHING and x["reliable"] is False
    md = "\n".join(results.followed_md(rep))
    assert "UNRELIABLE (spec_matched_nothing" in md


# ---------------------------------------------------------------------- 2. Kimi judge seat
_JSON = json.dumps({"findings": [{"category": "no-self-verification", "summary": "s"}]})


class _ScriptedLLM:
    """Replies per role in order; records (role, max_tokens, prompt)."""

    def __init__(self, replies: dict):
        self.replies = {k: list(v) for k, v in replies.items()}
        self.calls = []

    def call(self, role, model, prompt, *, max_tokens, effort=None):
        self.calls.append((role, max_tokens, prompt))
        text = self.replies[role].pop(0)
        return LLMResult(text=text, model=model, route="direct", effort=effort, cost_usd=0.01)


def test_kimi_seat_gets_its_own_cap_and_one_answer_now_retry():
    llm = _ScriptedLLM(
        {
            "judge-claude": [_JSON],
            "judge-gpt": [_JSON],
            "judge-kimi": [""],  # the whole allowance went to reasoning
            "judge-kimi-retry": [_JSON],
        }
    )
    v = jury.call_judges(llm, "PROMPT", max_tokens=8000, max_tokens_seat=jury.SEAT_MAX_TOKENS)
    caps = {r: mt for r, mt, _ in llm.calls}
    assert caps["judge-claude"] == 8000 and caps["judge-gpt"] == 8000
    assert caps["judge-kimi"] == 32000 and caps["judge-kimi-retry"] == 32000
    retry_prompt = next(p for r, _, p in llm.calls if r == "judge-kimi-retry")
    assert retry_prompt.startswith("PROMPT") and "Answer in the required JSON now" in retry_prompt
    k = v["kimi"]
    assert k["retried_empty"] is True and k["error"] is None and k["findings"]
    assert k["first_attempt"]["error"].startswith("unparseable")
    assert k["cost_usd_total"] == pytest.approx(0.02)
    assert v["claude"]["retried_empty"] is False
    ag = jury.agree(v)
    assert ag["quorum"] and sorted(ag["votes"]["no-self-verification"]) == [
        "claude",
        "gpt",
        "kimi",
    ]


def test_kimi_still_silent_after_retry_is_a_missing_vote_and_quorum_holds():
    llm = _ScriptedLLM(
        {
            "judge-claude": [_JSON],
            "judge-gpt": [_JSON],
            "judge-kimi": ["thinking..."],
            "judge-kimi-retry": ["still thinking"],
        }
    )
    v = jury.call_judges(llm, "P", max_tokens_seat={"kimi": 32000})
    assert v["kimi"]["retried_empty"] is True and v["kimi"]["error"]
    ag = jury.agree(v)
    assert ag["quorum"] and ag["answered"] == ["claude", "gpt"]
    assert ag["agreed_categories"] == ["no-self-verification"]


def test_seat_caps_parse_and_refuse_unknown_seats():
    assert jury.parse_seat_tokens("kimi=32000, gpt=9000") == {
        "kimi": 32000,
        "gpt": 9000,
    }
    assert jury.parse_seat_tokens(None) == {}
    with pytest.raises(ValueError):
        jury.parse_seat_tokens("grok=1000")
    with pytest.raises(ValueError):
        jury.parse_seat_tokens("kimi=0")


def test_the_reservation_covers_the_raised_cap(monkeypatch):
    """The guard reserves the worst case of the call it makes: at the seat's 32k cap the
    kimi reservation covers 32k output tokens (8k did not: 8,003 output, all reasoning)."""
    from pdrl_loop import llm as llm_mod
    from pdrl_loop.cost import usd

    reserved = []

    class _Guard:
        def reserve(self, label, worst):
            reserved.append((label, worst))
            raise RuntimeError("stop before any request")

    real = llm_mod.LLM(_Guard(), prices=None)
    with pytest.raises(RuntimeError):
        real.call("judge-kimi", "kimi-k3", "x" * 1000, max_tokens=32000)
    label, worst = reserved[0]
    assert label == "judge-kimi:kimi-k3"
    assert worst >= usd("kimi-k3", out=32000)


# --------------------------------------------------------------------------- 3. teardown
_GCLOUD = r"""#!/bin/bash
args="$*"
printf '%s\n' "$args" >> "$STUB_DIR/gcloud.log"
printf 'gcloud %s\n' "$args" >> "$STUB_DIR/order.log"
case "$args" in
  *"instances "*) kind=instances ;; *"disks "*) kind=disks ;; *"firewall-rules "*) kind=fws ;;
  *"subnets "*) kind=subnets ;; *"networks "*) kind=nets ;; *) exit 0 ;;
esac
f="$STUB_DIR/$kind"; touch "$f"
# rows "NAME LOCATION [unlabelled]": a label filter hides unlabelled rows, --zones/--regions
# hide rows in another location, a delete removes the row in its --zone/--region only
name=""; [[ "$args" =~ name=([A-Za-z0-9_-]+) ]] && name="${BASH_REMATCH[1]}"
loc=""; [[ "$args" =~ --(zones|regions)=([A-Za-z0-9_-]+) ]] && loc="${BASH_REMATCH[2]}"
set -- $args
verb=""; target=""; dloc=""
while [ $# -gt 0 ]; do
  case "$1" in list) verb=list ;; delete) verb=delete; target="$2" ;;
    --zone|--region) dloc="$2" ;; esac; shift
done
if [ "$verb" = list ]; then
  [ -n "$LIST_FAIL" ] && exit 1
  while read -r n z tag; do
    [ -z "$n" ] && continue
    [ -n "$name" ] && [ "$n" != "$name" ] && continue
    case "$args" in *labels.project=pdrl-eval*) [ "$tag" = unlabelled ] && continue ;; esac
    [ -n "$loc" ] && [ -n "$z" ] && [ "$z" != "$loc" ] && continue
    case "$args" in *zone.basename*) echo "$n $z" ;; *) echo "$n" ;; esac
  done < "$f"
  exit 0
fi
if [ "$verb" = delete ]; then
  c="$STUB_DIR/del_$target"; echo x >> "$c"
  if [ -n "$DELETE_STRIPS_LABEL" ]; then  # the delete fails server-side; the label is gone
    awk -v t="$target" '$1==t {print $1, $2, "unlabelled"; next} {print}' "$f" > "$f.tmp"
    mv "$f.tmp" "$f"
  elif [ "$(wc -l < "$c")" -gt "${NOOP_DELETES:-0}" ]; then
    awk -v t="$target" -v d="$dloc" '$1==t && (d=="" || $2=="" || $2==d) {next} {print}' \
      "$f" > "$f.tmp"; mv "$f.tmp" "$f"
  fi
  exit "${DELETE_RC:-0}"
fi
exit 0
"""
_SSH = r"""#!/bin/bash
cmd="${@: -1}"
case "$cmd" in
  *pdrl-reachable*)
    printf 'ssh keys\n' >> "$STUB_DIR/order.log"
    case "${KEYS_MODE:-ok}" in
      ok) printf 'pdrl-reachable\nhad-keys-file\nkeys-file-absent\n' ;;
      none) printf 'pdrl-reachable\nkeys-file-absent\n' ;;
      failed) printf 'pdrl-reachable\nhad-keys-file\nshred-failed\nkeys-file-present\n' ;;
      unreachable) exit 255 ;;
    esac ;;
esac
exit 0
"""


def _fleet_env(tmp: Path, **extra) -> dict:
    stub = tmp / "stub"
    (stub / "bin").mkdir(parents=True, exist_ok=True)
    for name, text in (("gcloud", _GCLOUD), ("ssh", _SSH)):
        p = stub / "bin" / name
        p.write_text(text)
        p.chmod(0o755)
    (stub / "instances").write_text("pdrl-eda us-west1-b\n")
    (stub / "disks").write_text("")
    (stub / "fws").write_text("pdrl-eval-ssh-from-mac\n")
    (stub / "subnets").write_text("pdrl-eval-usw1 us-west1\n")
    (stub / "nets").write_text("pdrl-eval-net\n")
    env = {k: v for k, v in os.environ.items() if not k.startswith("PDRL_")}
    env.update(
        HOME=str(tmp),
        PDRL_STORE=str(tmp / "store"),
        PDRL_FLEET_ENV=str(tmp / "no-fleet.env"),
        PDRL_PROJECT="test-project",
        PDRL_ACCOUNT="fleet@test-project.iam.example",
        STUB_DIR=str(stub),
        PATH=f"{stub / 'bin'}:{env['PATH']}",
    )
    env.update(extra)
    vms = tmp / "store" / "_fleet_state" / "vms"
    vms.mkdir(parents=True, exist_ok=True)
    (vms / "pdrl-eda.ip").write_text("10.0.0.9\n")
    (vms / "pdrl-eda.json").write_text(json.dumps({"zone": "us-west1-b"}))
    return env


def _sh(script: str, args: list[str], env: dict) -> subprocess.CompletedProcess:
    return subprocess.run(
        [BASH, str(FLEET / script), *args],
        capture_output=True,
        text=True,
        env=env,
        timeout=60,
    )


def _log(tmp: Path, name: str) -> str:
    logs = sorted((tmp / "store" / "_fleet" / "teardown").glob(f"*/{name}"))
    assert logs, f"no {name} saved"
    return logs[-1].read_text()


def _deletes(tmp: Path, what: str) -> int:
    log = (tmp / "stub" / "gcloud.log").read_text().splitlines()
    return sum(1 for c in log if f"{what} delete" in c)


def test_teardown_delete_error_but_vm_gone_is_success_and_log_is_saved(tmp_path):
    """pdrl-acp-claude: gcloud reported an error for a delete that had succeeded."""
    env = _fleet_env(tmp_path, DELETE_RC="1")
    p = _sh("teardown_all.sh", [], env)
    assert p.returncode == 0, p.stdout + p.stderr
    log = _log(tmp_path, "teardown_all.log")
    assert "KEYS pdrl-eda result=shredded" in log  # the key line is captured in full
    assert "OK instance pdrl-eda absent on re-list" in log
    assert "OK network pdrl-eval-net absent on re-list" in log
    assert _deletes(tmp_path, "instances") == 1
    order = (tmp_path / "stub" / "order.log").read_text().splitlines()
    first_delete = next(i for i, x in enumerate(order) if "instances delete" in x)
    assert order.index("ssh keys") < first_delete  # keys shredded FIRST


def test_teardown_retries_a_delete_once_when_still_listed(tmp_path):
    env = _fleet_env(tmp_path, NOOP_DELETES="1")
    p = _sh("teardown_all.sh", ["pdrl-eda"], env)
    assert p.returncode == 0, p.stdout + p.stderr
    log = _log(tmp_path, "teardown_all.log")
    assert "RETRY instance pdrl-eda still listed" in log
    assert _deletes(tmp_path, "instances") == 2


def test_teardown_fails_when_still_listed_after_the_retry(tmp_path):
    env = _fleet_env(tmp_path, NOOP_DELETES="5")
    p = _sh("teardown_all.sh", ["pdrl-eda"], env)
    assert p.returncode == 1
    assert "FAIL instance pdrl-eda still listed after one retry" in _log(tmp_path, "teardown_all.log")
    assert _deletes(tmp_path, "instances") == 2


def test_teardown_fails_when_reachable_and_shred_fails_but_still_deletes(tmp_path):
    env = _fleet_env(tmp_path, KEYS_MODE="failed")
    p = _sh("teardown_all.sh", [], env)
    assert p.returncode == 1
    log = _log(tmp_path, "teardown_all.log")
    assert "KEYS pdrl-eda result=FAILED (VM reachable, key file not shredded)" in log
    assert _deletes(tmp_path, "instances") == 1  # the disk with the key goes anyway


def test_teardown_unreachable_vm_is_logged_not_failed(tmp_path):
    env = _fleet_env(tmp_path, KEYS_MODE="unreachable")
    p = _sh("teardown_all.sh", [], env)
    assert p.returncode == 0, p.stdout + p.stderr
    assert "KEYS pdrl-eda result=unreachable" in _log(tmp_path, "teardown_all.log")


def test_teardown_relist_failure_is_a_failure(tmp_path):
    env = _fleet_env(tmp_path)
    (tmp_path / "stub" / "instances").write_text("")  # nothing to delete
    env["LIST_FAIL"] = "1"
    p = _sh("teardown_all.sh", ["pdrl-eda"], env)
    assert p.returncode == 1
    assert "FAIL: cannot list instances" in _log(tmp_path, "teardown_all.log")


def test_delete_vm_shreds_first_and_checks_absence(tmp_path):
    env = _fleet_env(tmp_path, DELETE_RC="1", KEYS_MODE="none")
    p = _sh("delete_vm.sh", ["pdrl-eda"], env)
    assert p.returncode == 0, p.stdout + p.stderr
    log = _log(tmp_path, "delete_vm_pdrl-eda.log")
    assert "KEYS pdrl-eda result=no-keys-file" in log
    assert "OK instance pdrl-eda absent on re-list" in log
    order = (tmp_path / "stub" / "order.log").read_text().splitlines()
    assert order.index("ssh keys") < next(i for i, x in enumerate(order) if "instances delete" in x)


# CodeRabbit round 1: absence is the exact name in its location, never the discovery label
def test_delete_vm_survivor_that_lost_its_label_is_not_reported_deleted(tmp_path):
    env = _fleet_env(tmp_path, DELETE_STRIPS_LABEL="1")
    p = _sh("delete_vm.sh", ["pdrl-eda"], env)
    assert p.returncode == 1
    log = _log(tmp_path, "delete_vm_pdrl-eda.log")
    assert "FAIL instance pdrl-eda still listed after one retry" in log
    rec = json.loads((tmp_path / "store" / "_fleet_state" / "vms" / "pdrl-eda.json").read_text())
    assert "deleted_utc" not in rec


def test_teardown_survivor_that_lost_its_label_is_a_failure(tmp_path):
    env = _fleet_env(tmp_path, DELETE_STRIPS_LABEL="1")
    p = _sh("teardown_all.sh", ["pdrl-eda"], env)
    assert p.returncode == 1
    log = _log(tmp_path, "teardown_all.log")
    assert "FAIL instance pdrl-eda still listed after one retry" in log


def test_teardown_relists_in_the_deletion_location_only(tmp_path):
    """Same-named VM / disk / subnet elsewhere: each re-list is scoped to where it deleted."""
    env = _fleet_env(tmp_path)
    stub = tmp_path / "stub"
    (stub / "instances").write_text("pdrl-eda us-west1-b\npdrl-eda us-east1-c\n")
    (stub / "disks").write_text("pdrl-d us-west1-b\npdrl-d us-east1-c\n")
    (stub / "subnets").write_text("pdrl-eval-usw1 us-west1\npdrl-eval-usw1 us-east1\n")
    p = _sh("teardown_all.sh", [], env)
    log = _log(tmp_path, "teardown_all.log")
    assert p.returncode == 0, log
    assert "RETRY" not in log and "FAIL" not in log
    assert "OK subnet pdrl-eval-usw1 absent on re-list" in log
    assert (stub / "subnets").read_text().split() == ["pdrl-eval-usw1", "us-east1"]


# ----------------------------------------------------------------------------- 4. tracker
def _w(p: Path, obj) -> None:
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(json.dumps(obj))


def _run_dir(tmp: Path, *, final_done: bool) -> Path:
    rd = tmp / "analogcoder-99-abc1234"
    _w(rd / "manifest.json", {"run_id": rd.name, "status": "running", "cap_usd": 120.0})
    (rd / "stage_markers.log").write_text("PDRL_STAGE_DONE h0 ok 2026-11-11T06:30:00Z\nPDRL_STAGE_DONE dispose ok x\n")
    (rd / "calls.jsonl").write_text(
        "\n".join(
            json.dumps(x)
            for x in (
                {"kind": "llm", "cost_usd": 0.5, "is_total": False},
                {"kind": "agent_msg", "cost_usd": 0.25, "is_total": False},
                {"kind": "agent_run", "cost_usd": 0.25, "is_total": True},
            )
        )
        + "\n"
    )
    finding = {
        "category": "no-self-verification",
        "judges": ["claude", "gpt"],
        "summary": "no check",
    }
    _w(
        rd / "fix.json",
        {
            "finding": finding,
            "candidate": "/x/H1",
            "attempts": [{"rationale": "add a check step", "file": "skills/check.md"}],
            "spec_validation": {"status": "spec_unvalidated"},
        },
    )
    _w(
        rd / "jury.json",
        {
            "verdicts": {"claude": {}, "gpt": {}, "kimi": {"error": "unparseable"}},
            "retried_empty": ["kimi"],
        },
    )
    _w(
        rd / "ab_report.json",
        {
            "val_tasks": ["t1"],
            "pairs": {"t1": {"A": [0, 1], "B": [1, 1]}},
            "decision": {
                "accept": False,
                "bootstrap": {"lower_bound": -0.1},
                "permutation": {"p_gain": 0.25},
            },
            "followed_change": {
                "rate": None,
                "n_followed": 0,
                "n_scored_b": 2,
                "null_reason": "spec_matched_nothing",
                "in_context_rate": 1.0,
            },
        },
    )
    _w(
        rd / "rounds" / "r2c1_fix.json",
        {
            "finding": finding,
            "candidate": None,
            "attempts": [{"error": "FloorReached: x"}],
        },
    )
    _w(rd / "jury_r2.json", {"verdicts": {}})
    _w(rd / "rounds.json", {"rounds": [{"round": 3, "note": "no failure"}]})
    _w(rd / "split.json", {"split": {"test": ["t1", "t2"]}})
    runs = [
        {"stage": "final", "arm": "H0", "task": "t1", "rep": 0},
        {"stage": "final", "arm": "current", "task": "t1", "rep": 0},
        {"stage": "final", "arm": "current", "task": "t1", "rep": 0, "attempt": 1},
    ]
    (rd / "runs.jsonl").write_text("\n".join(json.dumps(r) for r in runs) + "\n")
    ev = [
        {"t": "2026-11-11T10:00:00Z", "stage": "final", "phase": "start"},
        {"stage": "final", "phase": "plan", "n_runs_total": 4},
    ]
    (rd / "events.jsonl").write_text("\n".join(json.dumps(e) for e in ev) + "\n")
    if final_done:
        fin = {
            "h0": {"pass_rate": 0.5},
            "hpd": {"pass_rate": 0.75},
            "delta_pp": 25.0,
            "delta_ci_pp": [-10, 50],
            "permutation": {"p_gain": 0.3, "p_loss": 0.9},
            "reading": "not proven",
            "n_tasks": 2,
            "k_per_arm": 2,
        }
        _w(
            rd / "results.json",
            {
                "results": {
                    "final": fin,
                    "k_final": 1,
                    "n_accepted": 0,
                    "breakdown": {"headroom": {"tasks": ["t1"], "final": fin}},
                }
            },
        )
    return rd


def test_tracker_rounds_spend_and_final_progress(tmp_path):
    rd = _run_dir(tmp_path, final_done=False)
    now = dt.datetime(2026, 11, 11, 10, 20, tzinfo=dt.timezone.utc)
    body = run_tracker.build({"claude": rd}, now=now)
    e = body["runs"]["claude"]
    assert e["run_id"] == rd.name and e["stage"] == "PDRL_STAGE_DONE dispose ok x"
    assert e["spent_usd"] == 0.75  # is_total rows not double counted
    r1, r2, r3 = e["rounds"]
    assert r1["round"] == 1 and r1["jury_finding"].startswith("no-self-verification")
    assert r1["followed_null_reason"] == "spec_matched_nothing" and r1["followed"] == "0/2"
    assert r1["spec_validation"] == "spec_unvalidated"
    assert r1["jury_silent_seats"] == ["kimi"] and r1["jury_retried_empty"] == ["kimi"]
    assert r1["ab"]["a_pass"] == "1/2" and r1["ab"]["b_pass"] == "2/2"
    assert r2["round"] == 2 and r2["change"].startswith("no candidate: FloorReached")
    assert r3["round"] == 3 and "no failure" in r3["jury_finding"]
    fp = e["final_progress"]
    # 2 distinct runs of 4 in 20 min -> 20 more min
    assert fp["runs_done"] == 2 and fp["runs_total"] == 4
    assert fp["eta_utc"] == "2026-11-11T10:40Z"
    assert e["final"] is None


def test_tracker_final_from_results_and_notes_survive_a_refresh(tmp_path):
    rd = _run_dir(tmp_path, final_done=True)
    out = tmp_path / "trk" / "tracker.json"

    def cli(*extra):
        return subprocess.run(
            [
                sys.executable,
                "-m",
                "pdrl_loop",
                "tracker",
                "--run",
                f"claude={rd}",
                "--out",
                str(out),
                *extra,
            ],
            cwd=LOOP,
            capture_output=True,
            text=True,
            timeout=60,
        )

    p = cli("--note", "claude=final started", "--status", "claude=final")
    assert p.returncode == 0, p.stderr
    p = cli()  # a plain refresh (follow_run.sh) keeps both
    assert p.returncode == 0, p.stderr
    e = json.loads(out.read_text())["runs"]["claude"]
    assert e["final"]["h0_pass_pct"] == 50.0 and e["final"]["hpd_pass_pct"] == 75.0
    assert e["final"]["headroom_breakdown"]["tasks"] == ["t1"]
    assert "final_progress" not in e
    assert len(e["notes"]) == 1 and e["notes"][0].endswith("final started")
    assert e["status_override"] == "final"
    bad = cli("--note", "nobody=x")
    assert bad.returncode != 0 and "unknown run label" in bad.stderr


def test_follow_run_refreshes_the_tracker_when_asked():
    text = (FLEET / "follow_run.sh").read_text()
    assert "PDRL_TRACKER_OUT" in text and 'run_env.sh" tracker' in text


# ------------------------------------------------------------- review round 1 (GPT seat)
def test_teardown_logs_a_key_line_for_a_vm_without_an_ip_record(tmp_path):
    """Every VM that is deleted gets its KEYS line first, also one with no local .ip record
    (live_vms skipped it, but the instance loop deleted it)."""
    env = _fleet_env(tmp_path)
    (tmp_path / "stub" / "instances").write_text("pdrl-eda us-west1-b\nother-vm us-west1-b\n")
    p = _sh("teardown_all.sh", [], env)
    assert p.returncode == 0, p.stdout + p.stderr
    log = _log(tmp_path, "teardown_all.log")
    assert "KEYS other-vm result=unreachable (no " in log
    assert log.index("KEYS other-vm") < log.index("OK instance other-vm absent")


def test_quorum_retry_makes_one_call_per_seat():
    """The loop's quorum retry passes answer_now_retry=False: with the first call and its
    answer-now retry, no seat is called more than twice per jury (what _jury_usd prices)."""
    llm = _ScriptedLLM({"judge-kimi": [""]})
    v = jury.call_judges(llm, "P", judges=("kimi",), answer_now_retry=False)
    assert [r for r, _, _ in llm.calls] == ["judge-kimi"]
    assert v["kimi"]["error"] and v["kimi"]["retried_empty"] is False
    src = (LOOP / "pdrl_loop" / "loop.py").read_text()
    assert 'if not verdicts[j].get("retried_empty")' in src
    assert "answer_now_retry=False" in src


def test_excerpts_redact_a_dot_preceded_task_or_module_name(tmp_path):
    """Kimi seat: a name after a dot (``circuit.OTA2``, ``import pkg.p12``) is a whole token
    to leak.check, so the excerpts redact it too."""
    terms = LeakTerms()
    terms.ids.add("p12")
    terms.modules.add("OTA2")
    rec = {
        "run_id": "f",
        "passed": False,
        "transcript_raw": _transcript(
            tmp_path,
            "dot",
            [
                {
                    "name": "Bash",
                    "input": {"command": "import pkg.p12; x = circuit.OTA2"},
                }
            ],
        ),
    }
    blob = "\n".join(behaviour.tool_excerpts([rec], terms))
    assert "p12" not in blob and "OTA2" not in blob


def test_tracker_refresh_keeps_runs_it_does_not_follow(tmp_path):
    rd = _run_dir(tmp_path, final_done=True)
    prev = {"runs": {"other-arm": {"run_id": "other", "notes": ["kept"]}}}
    body = run_tracker.build({"claude": rd}, prev=prev)
    assert body["runs"]["other-arm"] == prev["runs"]["other-arm"]
    assert body["runs"]["claude"]["run_id"] == rd.name


# ------------------------------------------------------------- review round 2 (CodeRabbit)
@pytest.mark.parametrize(
    "pre",
    [
        None,
        {"status": "error", "error": "TimeoutError: x"},
        {"status": "no_transcripts", "n_runs": 2, "n_read": 0, "n_matched": 0},
    ],
)
def test_unchecked_baseline_is_not_spec_matched_nothing(tmp_path, pre):
    """A pre-A/B check that failed or read no transcript is unknown, not '0 matches': the
    rates stand and the note is sent, flagged spec_baseline_unchecked."""
    b, a = _ab_recs(tmp_path, DECK_SPEC)
    fc = behaviour.summarize(b, a, DECK_SPEC, {}, rendered=True, pre_ab=pre)
    assert fc["null_reason"] is None and fc["rate"] == 0.0
    assert fc["reliable"] is False
    assert fc["unreliable_reason"] == behaviour.SPEC_BASELINE_UNCHECKED
    assert "not acted on in 3/3" in behaviour.ignored_note(fc, {})


def test_unavailable_measurement_is_not_reliable(tmp_path):
    b, a = _ab_recs(tmp_path, DECK_SPEC)
    for r in b:
        r["followed_change"] = None
    no_spec = behaviour.summarize(b, a, None, {}, rendered=True)
    assert no_spec["rate"] is None and no_spec["reliable"] is False
    assert no_spec["null_reason"] == behaviour.NO_SPEC
    none_read = behaviour.summarize(b, [], DECK_SPEC, {}, rendered=True)
    assert none_read["rate"] is None and none_read["reliable"] is False
    assert none_read["null_reason"] == behaviour.NO_MATCHABLE_RUNS
    assert behaviour.ignored_note(none_read, {}) is None


@pytest.mark.parametrize(
    "reply",
    [
        '{"findings": 3}',
        '{"findings": "none"}',
        '{"findings": {"a": 1}}',
        '{"findings": null}',
    ],
)
def test_malformed_findings_is_an_unparseable_vote(reply):
    llm = _ScriptedLLM(
        {
            "judge-claude": [_JSON],
            "judge-gpt": [_JSON],
            "judge-kimi": [reply],
            "judge-kimi-retry": [reply],
        }
    )
    v = jury.call_judges(llm, "P")
    k = v["kimi"]
    assert k["error"].startswith("unparseable") and k["findings"] == []
    assert k["retried_empty"] is True
    assert jury.agree(v)["quorum"]


def test_quorum_retry_budget_refusal_is_a_budget_stop():
    verdicts = {
        "claude": {
            "findings": [],
            "error": "HTTPError: 500",
            "error_class": "HTTPError",
        },
        "gpt": {"findings": [], "error": "HTTPError: 500", "error_class": "HTTPError"},
        "kimi": {"findings": [], "error": None},
    }
    again = {
        "claude": {
            "findings": [],
            "error": "FloorReached: reserve",
            "error_class": "FloorReached",
        },
        "gpt": {"findings": [], "error": None},
    }
    jury.merge_quorum_retry(verdicts, again)
    assert verdicts["gpt"]["retried"] is True
    assert verdicts["claude"]["retry_error_class"] == "FloorReached"
    assert verdicts["claude"]["error_class"] == "HTTPError"  # the first error is kept
    assert jury.floor_refused(verdicts) == ["claude"]
    src = (LOOP / "pdrl_loop" / "loop.py").read_text()
    assert "merge_quorum_retry(verdicts, again)" in src
    assert "floor_hit = floor_refused(verdicts)" in src


def _tracker_args(rd: Path, out: Path, *, status=(), note=()):
    import argparse

    return argparse.Namespace(run=[f"claude={rd}"], out=str(out), status=list(status), note=list(note))


def test_tracker_holds_a_stable_lock_from_load_to_replace(tmp_path, monkeypatch):
    import fcntl

    rd = _run_dir(tmp_path, final_done=True)
    out = tmp_path / "trk" / "tracker.json"
    lock = out.with_name(out.name + ".lock")
    seen = []

    def held() -> bool:
        lock.parent.mkdir(parents=True, exist_ok=True)
        with open(lock, "a") as f:
            try:
                fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                return True
            fcntl.flock(f, fcntl.LOCK_UN)
            return False

    real_load, real_replace = run_tracker._load, os.replace

    def load(p):
        if Path(p) == out:
            seen.append(("load", held()))
        return real_load(p)

    def replace(src, dst):
        if Path(dst) == out:
            seen.append(("replace", held()))
        return real_replace(src, dst)

    monkeypatch.setattr(run_tracker, "_load", load)
    monkeypatch.setattr(run_tracker.os, "replace", replace)
    assert run_tracker.main(_tracker_args(rd, out, note=["claude=n1"])) == 0
    assert seen == [("load", True), ("replace", True)]
    assert not held()  # released after the write


def test_tracker_writes_strict_json_for_non_finite_spend(tmp_path):
    rd = _run_dir(tmp_path, final_done=True)
    with open(rd / "calls.jsonl", "a") as f:
        f.write('{"cost_usd": NaN}\n')
    out = tmp_path / "trk" / "tracker.json"
    assert run_tracker.main(_tracker_args(rd, out)) == 0

    def strict(c):
        raise ValueError(f"non-standard JSON literal {c}")

    body = json.loads(out.read_text(), parse_constant=strict)
    assert body["runs"]["claude"]["spent_usd"] is None
