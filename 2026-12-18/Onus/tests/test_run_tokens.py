"""$0 offline checks: run-level thinking totals and recorded dataset exclusions."""

import json

from pdrl_loop.adapters.ext import recorded_exclusions
from pdrl_loop.loop import Loop


def test_run_thinking_total_from_message_rows(tmp_path):
    tr = tmp_path / "t.jsonl"
    msgs = [
        {
            "type": "assistant",
            "message": {
                "id": f"m{i}",
                "model": "claude-opus-5-5",
                "usage": {
                    "input_tokens": 1,
                    "output_tokens": 5,
                    "output_tokens_details": {"thinking_tokens": n},
                },
            },
        }
        for i, n in enumerate((7, 3))
    ]
    tr.write_text("\n".join(json.dumps(m) for m in msgs))
    calls = []

    class Tracker:
        def call(self, **kw):
            calls.append(kw)

    loop = object.__new__(Loop)
    loop.tracker, loop.fake, loop.prices = Tracker(), True, {}
    rec = {
        "arm": "H0",
        "run_id": "x",
        "task": "p1",
        "rep": 0,
        "passed": True,
        "transcript_raw": str(tr),
        "tokens": {"input": 2, "output": 10, "thinking": None},
    }
    loop._track_run(rec)
    assert rec["tokens"]["thinking"] == 10
    assert calls[-1]["kind"] == "agent_run" and calls[-1]["is_total"] is True
    assert sum(c["tokens"]["thinking"] for c in calls if c["kind"] == "agent_msg") == 10


def test_analogcoder_upstream_unscoreable_tasks_are_excluded():
    assert recorded_exclusions("analogcoder") == ["p23", "p24"]
    assert recorded_exclusions("rtllm") == []
