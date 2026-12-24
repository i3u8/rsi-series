"""$0 offline checks for the PR #7716 review fixes (loop side): ledger replay counts unsettled
reservations, the agent-run reservation covers one call past the CLI budget, a malformed fixer
unit_test is a rejected attempt, a stage hook / mirror failure never escapes after_stage, the
oracle runner records a raising task as failed, and the cage's egress proxy only forwards the
CLI's endpoints and meters + caps its model spend. No model, no network beyond loopback."""

from __future__ import annotations

import importlib.util
import json
import os
import socket
import subprocess
import sys
import threading
import time
import types
from pathlib import Path

import pytest

from pdrl_loop import tracking
from pdrl_loop.cost import (
    CapExceeded,
    CapUnenforceable,
    CostGuard,
    call_bound_usd,
    load_prices,
)
from pdrl_loop.harness import Harness
from pdrl_loop.leak import LeakTerms
from pdrl_loop.llm import LLMResult
from pdrl_loop.sandbox import cage_exec as cx
from pdrl_loop.tests.selftest_v2 import _unix_request
from pdrl_loop.tracking import Tracker

PDRL = Path(__file__).resolve().parents[1]
OPUS = "claude-opus-5-5"


# ---- cost: ledger replay -------------------------------------------------------------------
def _ledger(path: Path, events: list[dict]) -> None:
    path.write_text("".join(json.dumps(e) + "\n" for e in events))


def test_replay_counts_a_reservation_that_never_settled(tmp_path):
    led = tmp_path / "ledger.jsonl"
    _ledger(
        led,
        [
            {"event": "open"},
            {"event": "reserve", "rid": 1, "max_usd": 0.5},
            {"event": "settle", "rid": 1, "actual_usd": 0.2},
            {"event": "reserve", "rid": 2, "max_usd": 0.75},  # killed mid-call
            {"event": "open"},  # resumed session: rid restarts at 1
            {"event": "reserve", "rid": 1, "max_usd": 0.3},
            {"event": "settle", "rid": 1, "actual_usd": 0.1},
            {"event": "reserve", "rid": 2, "max_usd": 0.4},  # killed again
        ],
    )
    g = CostGuard(5.0, led)
    assert g.spent == pytest.approx(0.2 + 0.75 + 0.1 + 0.4)
    assert g.spent_unsettled == pytest.approx(1.15)
    opened = json.loads(led.read_text().splitlines()[-1])
    assert opened["unsettled_prior"] == pytest.approx(1.15)


# ---- cost: one call past the CLI's own budget ----------------------------------------------
def test_call_bound_is_full_context_plus_output_cap():
    p = load_prices()[OPUS]
    want = (200_000 * max(p["in"], p["cache_write"]) + 32_000 * p["out"]) / 1e6
    assert call_bound_usd(OPUS, 32_000) == pytest.approx(want)
    with pytest.raises(CapUnenforceable):
        call_bound_usd(OPUS, 0)


@pytest.mark.parametrize("cap", [1.2, 1.5, 1.74, 2.0, 3.0])
def test_final_stage_budget_is_fixed_and_the_cap_stays_hard(tmp_path, cap):
    g = CostGuard(cap, tmp_path / "l.jsonl")
    ov = 1.0
    b = g.run_budget(0.75, fixed=0.3, overshoot=ov)
    assert b == 0.3  # the fixed final ceiling, whatever is left under the cap
    if b + ov <= cap + 1e-9:
        g.reserve("agent", b + ov)  # fits: reserved in full
    else:
        with pytest.raises(CapExceeded):
            g.reserve("agent", b + ov)


class _Stop(Exception):
    pass


def _capture_reserve(guard: CostGuard) -> list:
    seen = []

    def reserve(label, amount):
        seen.append(amount)
        raise _Stop

    guard.reserve = reserve  # type: ignore[method-assign]
    return seen


def test_ext_run_reserves_budget_plus_one_call(tmp_path):
    from pdrl_loop.adapters.ext import EXT_MAX_OUTPUT_TOKENS, BareExtRunner

    g = CostGuard(50.0, tmp_path / "l.jsonl")
    ds = types.SimpleNamespace(benchmark="verilogeval", task=lambda ref: None)
    cfg = {"run_ceiling_usd": 0.75, "model": OPUS, "work_root": str(tmp_path)}
    r = BareExtRunner(ds, tmp_path, g, cfg)
    r.stage0 = None
    seen = _capture_reserve(g)
    with pytest.raises(_Stop):
        r.run("t1", None, stage="h0", arm="H0", rep=0)
    assert seen == [pytest.approx(0.75 + call_bound_usd(OPUS, EXT_MAX_OUTPUT_TOKENS))]


def test_proxy_metered_usd_reads_past_the_offset(tmp_path):
    from pdrl_loop.adapters.ext import proxy_metered_usd

    log = tmp_path / "egress.jsonl"
    assert proxy_metered_usd(log) is None
    log.write_text(json.dumps({"kind": "http", "usd": 0.5}) + "\n")
    off = log.stat().st_size
    with open(log, "a") as f:
        f.write(json.dumps({"kind": "http", "usd": 0.25}) + "\n")
        f.write(json.dumps({"kind": "connect"}) + "\n")
    assert proxy_metered_usd(log) == pytest.approx(0.75)
    assert proxy_metered_usd(log, off) == pytest.approx(0.25)


# ---- fixer: malformed unit_test ------------------------------------------------------------
@pytest.mark.parametrize(
    "reply",
    [
        {"file": "system_prompt.md", "new_content": "x", "unit_test": "contains x"},
        {"file": "system_prompt.md", "new_content": "x", "unit_test": ["x"]},
        {
            "file": "system_prompt.md",
            "new_content": "x",
            "unit_test": {"must_contain": "x"},
        },
        {
            "file": "system_prompt.md",
            "new_content": "x",
            "unit_test": {"must_contain": [1]},
        },
        ["not", "an", "object"],
    ],
    ids=["str", "list", "must_contain-str", "must_contain-int", "top-level-list"],
)
def test_malformed_fixer_reply_is_a_rejected_attempt(tmp_path, reply):
    from pdrl_loop.fixer import propose

    h = Harness.create(
        tmp_path / "H0", system_prompt="BASE\n", name="H0", start_harness={}
    )

    class _LLM:
        def call(self, role, model, prompt, **kw):
            return LLMResult(
                text=json.dumps(reply),
                model=model,
                route="direct",
                effort="high",
                cost_usd=0.0,
            )

    fx = propose(_LLM(), h, None, LeakTerms(), tmp_path / "fx", attempts=2)
    assert fx["candidate"] is None
    assert len(fx["attempts"]) == 2
    assert all(a["rejected"].startswith("ValueError") for a in fx["attempts"])


# ---- tracking: a sync failure never escapes after_stage ------------------------------------
def test_stage_hook_timeout_and_missing_rsync_are_logged_not_raised(
    tmp_path, monkeypatch
):
    t = Tracker(
        tmp_path / "run",
        "r-1",
        mirror_to=tmp_path / "mirror",
        stage_hook="exec /bin/sleep 5",
        echo_markers=False,
    )
    monkeypatch.setattr(Tracker, "HOOK_TIMEOUT_S", 0.2)
    empty = tmp_path / "nobin"
    empty.mkdir()
    monkeypatch.setenv("PATH", str(empty))  # no rsync on PATH
    t.after_stage("propose", "ok")  # must not raise
    errs = [r for r in t.sync_log if r.get("error")]
    assert {("mirror" in r) or ("stage_hook" in r) for r in errs} == {True}
    assert any("FileNotFoundError" in r["error"] for r in errs)
    assert any("TimeoutExpired" in r["error"] for r in errs)
    lines = (tmp_path / "run" / "sync.jsonl").read_text().splitlines()
    assert len([ln for ln in lines if '"error"' in ln]) == 2
    assert (
        "PDRL_STAGE_DONE propose ok"
        in (tmp_path / "run" / "stage_markers.log").read_text()
    )
    assert tracking.Tracker.HOOK_TIMEOUT_S == 0.2


# ---- oracle_all: a raising task is one failed attempt ---------------------------------------
def test_oracle_all_records_a_raising_task_and_writes_the_file(tmp_path, monkeypatch):
    import pdrl_loop.adapters as adapters

    class _DS:
        benchmark = "fakebench"
        default_exclude: list = []
        slice_spec = None
        grade_concurrency = 1

        def all_ids(self):
            return ["a", "b", "c"]

        def oracle_check(self, ref, work):
            if ref == "b":
                raise FileNotFoundError("seed file gone")
            return {"passed": True, "error": None}

    monkeypatch.setattr(adapters, "make_dataset", lambda name, repo: _DS())
    spec = importlib.util.spec_from_file_location(
        "_oracle_all", PDRL / "fleet" / "remote" / "oracle_all.py"
    )
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    monkeypatch.setattr(
        sys, "argv", ["oracle_all.py", "ext:fake", str(tmp_path), "--repo", "x"]
    )
    assert mod.main() == 0
    rec = json.loads((tmp_path / "oracle_fakebench.json").read_text())
    assert rec["n_pass"] == 2 and rec["failed"] == ["b"]
    err = next(a["error"] for a in rec["attempts"] if a["task_ref"] == "b")
    assert err.startswith("oracle_exception: FileNotFoundError")


# ---- api_preflight.py: a failed transport exits non-zero ------------------------------------
_FAKE_COST = """
class CostGuard:
    def __init__(self, cap, path):
        pass

    def summary(self):
        return {"spent_usd": 0.0}
"""
_FAKE_LLM = """
import os
from types import SimpleNamespace


class LLM:
    def __init__(self, g):
        pass

    def call(self, role, model, prompt, **kw):
        if role in os.environ.get("FAIL_ROLES", "").split(","):
            raise RuntimeError("401 invalid x-api-key")
        return SimpleNamespace(model=model, text='{"ok": true}', cost_usd=0.0,
                               tokens={}, request_id="r", wall_s=0.1)
"""


@pytest.mark.parametrize("fail,rc", [("", 0), ("pf-kimi", 1)])
def test_api_preflight_exit_code(tmp_path, fail, rc):
    pkg = tmp_path / "pdrl" / "loop" / "pdrl_loop"
    pkg.mkdir(parents=True)
    (pkg / "__init__.py").write_text("")
    (pkg / "cost.py").write_text(_FAKE_COST)
    (pkg / "llm.py").write_text(_FAKE_LLM)
    env = {"HOME": str(tmp_path), "PATH": os.environ["PATH"], "FAIL_ROLES": fail}
    p = subprocess.run(
        [
            sys.executable,
            str(PDRL / "fleet" / "remote" / "api_preflight.py"),
            str(tmp_path / "out"),
        ],
        capture_output=True,
        text=True,
        env=env,
        timeout=60,
    )
    assert p.returncode == rc, p.stderr
    assert (tmp_path / "out" / "preflight.json").is_file()


# ---- cage egress proxy: endpoint allowlist + metered run budget -----------------------------
def test_usage_meter_reads_split_chunked_sse_at_every_boundary():
    events = (
        b'event: message_start\ndata: {"type":"message_start","message":{"usage":'
        b'{"input_tokens":1200,"cache_creation_input_tokens":3000,'
        b'"cache_read_input_tokens":45000,"output_tokens":1}}}\n\n'
        b'event: content_block_delta\ndata: {"delta":{"text":"\\"output_tokens\\": 999999"}}\n\n'
        b'event: message_delta\ndata: {"type":"message_delta","usage":{"output_tokens":5321}}\n\n'
    )
    body = b"".join(
        b"%x\r\n" % len(events[i : i + 37]) + events[i : i + 37] + b"\r\n"
        for i in range(0, len(events), 37)
    )
    resp = (
        b"HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\n"
        b"Transfer-Encoding: chunked\r\n\r\n" + body + b"0\r\n\r\n"
    )
    want = {
        "input_tokens": 1200,
        "output_tokens": 5321,
        "cache_creation_input_tokens": 3000,
        "cache_read_input_tokens": 45000,
    }
    for step in (1, 2, 7, 64, len(resp)):
        m = cx.UsageMeter()
        for i in range(0, len(resp), step):
            m.feed(resp[i : i + step])
        assert m.usage == want, step
    price = {"in": 4.0, "out": 20.0, "cache_read": 0.2, "cache_write": 5.0}
    assert m.usd(price) == pytest.approx(
        (1200 * 4 + 3000 * 5 + 45000 * 0.2 + 5321 * 20) / 1e6
    )


class _RawUpstream:
    """Loopback upstream that answers every request with one canned raw response."""

    def __init__(self, response: bytes) -> None:
        self.response = response
        self.requests: list[bytes] = []
        self.srv = socket.socket()
        self.srv.bind(("127.0.0.1", 0))
        self.srv.listen(8)
        self.port = self.srv.getsockname()[1]
        threading.Thread(target=self._serve, daemon=True).start()

    def _serve(self):
        while True:
            try:
                c, _ = self.srv.accept()
            except OSError:
                return
            buf = b""
            while b"\r\n\r\n" not in buf:
                d = c.recv(65536)
                if not d:
                    break
                buf += d
            self.requests.append(buf)
            for i in range(0, len(self.response), 50):  # dribble it out
                c.sendall(self.response[i : i + 50])
            c.close()


def _egress(tmp_path, up_port, **eg) -> tuple[cx.Egress, str, Path]:
    log = tmp_path / "egress.jsonl"
    prof = {
        "tag": "t",
        "egress": {
            "mode": "inject",
            "allow": [],
            "port": 3128,
            "key_env": "ANTHROPIC_API_KEY",
            "log": str(log),
            "upstream": {"host": "127.0.0.1", "port": up_port, "tls": False},
            **eg,
        },
    }
    e = cx.Egress(prof, {"ANTHROPIC_API_KEY": "sk-ant-REAL"})
    sock_dir = f"/tmp/pdrl-rf-{os.getpid()}-{time.monotonic_ns() % 10**6}"
    return e, e.start(sock_dir), log


_MSG = b'{"usage":{"input_tokens":100000,"output_tokens":10000}}'
_RESP = (
    b"HTTP/1.1 200 OK\r\nrequest-id: req_1\r\nContent-Length: "
    + str(len(_MSG)).encode()
    + b"\r\nConnection: close\r\n\r\n"
    + _MSG
)


def _post(sock, path=b"/v1/messages?beta=true"):
    return _unix_request(
        sock,
        b"POST " + path + b" HTTP/1.1\r\nHost: 127.0.0.1:3128\r\n"
        b"Accept-Encoding: gzip\r\nContent-Length: 2\r\n\r\n{}",
    )


def test_egress_forwards_only_the_cli_endpoints(tmp_path):
    up = _RawUpstream(_RESP)
    e, sock, log = _egress(tmp_path, up.port)
    try:
        for path in (b"/v1/files", b"/v1/messages/batches", b"/api/oauth/x"):
            assert _post(sock, path).startswith(b"HTTP/1.1 403"), path
        assert _unix_request(
            sock, b"DELETE /v1/models HTTP/1.1\r\nHost: x\r\n\r\n"
        ).startswith(b"HTTP/1.1 403")
        assert up.requests == []
        assert _post(sock).startswith(b"HTTP/1.1 200")
        assert len(up.requests) == 1
        assert b"accept-encoding" not in up.requests[0].lower()
    finally:
        e.stop()
    denied = [json.loads(x) for x in log.read_text().splitlines()]
    assert sum(1 for x in denied if x.get("reason") == "endpoint not allowed") == 4


def test_egress_meters_and_refuses_calls_past_the_run_budget(tmp_path):
    up = _RawUpstream(_RESP)
    price = {"in": 4.0, "out": 20.0}
    one = (100000 * 4 + 10000 * 20) / 1e6  # $0.60 per call
    e, sock, log = _egress(tmp_path, up.port, budget_usd=1.0, price=price)
    try:
        assert _post(sock).startswith(b"HTTP/1.1 200")  # $0.60 < $1.00
        assert _post(sock).startswith(
            b"HTTP/1.1 200"
        )  # $1.20: the last call is let through
        assert _post(sock).startswith(b"HTTP/1.1 403")  # budget spent: refused
        assert len(up.requests) == 2
    finally:
        e.stop()
    recs = [json.loads(x) for x in log.read_text().splitlines()]
    assert [r["usd"] for r in recs if "usd" in r] == [pytest.approx(one)] * 2
    assert e.spent == pytest.approx(2 * one)
    assert any("run budget" in (r.get("reason") or "") for r in recs)


def test_egress_with_a_budget_but_no_price_fails_closed(tmp_path):
    up = _RawUpstream(_RESP)
    e, sock, log = _egress(tmp_path, up.port, budget_usd=1.0, price={})
    try:
        assert _post(sock).startswith(b"HTTP/1.1 403")
        assert up.requests == []
    finally:
        e.stop()
