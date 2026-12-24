"""$0 self-checks added for the GCP smoke (0.2.0): Linux cage (pure parts + the host-side
egress proxy and in-cage forwarder, which run on any POSIX host), tracking contract,
clean halts, H0-failure search split, adapter hygiene. No dataset, no paid call; the
only network use is loopback."""

from __future__ import annotations

import http.server
import json
import os
import socket
import subprocess
import sys
import threading
import time
from pathlib import Path
from types import SimpleNamespace


def _check(name, cond, results):
    results.append((name, bool(cond)))


def _free_port() -> int:
    s = socket.socket()
    s.bind(("127.0.0.1", 0))
    p = s.getsockname()[1]
    s.close()
    return p


def _unix_request(sock: str, payload: bytes, timeout=10) -> bytes:
    c = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    c.settimeout(timeout)
    c.connect(sock)
    c.sendall(payload)
    out = b""
    try:
        while True:
            d = c.recv(65536)
            if not d:
                break
            out += d
    except socket.timeout:
        pass
    c.close()
    return out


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
        read_only=[str(tmp / "home/u/ext_bench_root/pdk"), "/usr/local/ngspice"],
        must_read=[],
        protected=[str(tmp / "home/u/.ssh"), "/etc/pdrl-secret"],
        must_deny=[],
        shared_tmp=[],
        deny_regexes=["/pdrl_bench(/|$)"],
    )


SOCK_IN_TXT = "/run/pdrl-egress/egress.sock"


def sandbox_tests(res, tmp: Path):
    from pdrl_loop.sandbox import linux_cage

    cx = linux_cage.cage_exec_module()
    s = _spec(tmp)
    hide = [str(tmp / "home"), str(tmp / "srv"), "/tmp"]
    always = lambda p: True  # noqa: E731
    prof = linux_cage.build_profile(
        s,
        cli="/usr/lib/node_modules/claude/cli.js",
        cli_home=s.cli_dir + "/home",
        egress_dir=str(tmp / "eg"),
        sock_dir="/tmp/x",
        mode="inject",
        hide=hide,
        must_hide=[str(tmp / "home/u/.pdrl/model_keys.env"), str(tmp / "srv/runs")],
        exists=always,
    )
    _check(
        "cage: rw roots are exactly workspace + cli dir",
        prof["rw_binds"] == [s.workspace, s.cli_dir],
        res,
    )
    # RTLLM grade cage: the repo's own seatbelt text (``SANDBOX_EXEC -p``) -> bubblewrap, gdir only, no net
    gd = tmp / "srv" / "run" / "oracle" / "JC" / "_rtllm_grade"
    gd.mkdir(parents=True, exist_ok=True)
    if True:  # the RTLLM grade-cage profile shape (the adapter is not in this repository)
        sbpl = (
            '(version 1)\n(allow default)\n(deny file-read* file-write*\n  (subpath "/x/ext")\n)\n'
            f'(allow file-read* file-write* (subpath "{gd.resolve()}"))\n(deny network*)\n'
        )
    gp = cx.grade_profile_from_sbpl(sbpl)
    gb = " ".join(cx.bwrap_argv(gp, None, str(gd), ["iverilog"]))
    _check(
        "grade cage (-p): only the grade dir is rw, no egress socket, net unshared, /home hidden",
        gp["rw_binds"] == [str(gd.resolve())]
        and "--unshare-net" in gb
        and SOCK_IN_TXT not in gb
        and ("/home" in gp["hide_dirs"] or not Path("/home").is_dir()),
        res,
    )
    try:
        cx.grade_profile_from_sbpl("(version 1)(allow default)")
        _check(
            "grade cage (-p): a profile without an rw grade dir is refused", False, res
        )
    except ValueError:
        _check(
            "grade cage (-p): a profile without an rw grade dir is refused", True, res
        )
    _check(
        "cage: ext root never bound",
        all(not p == s.ext_root for p in prof["ro_binds"] + prof["rw_binds"]),
        res,
    )
    _check(
        "cage: protected path outside hidden roots is masked",
        "/etc/pdrl-secret" in prof["hide_files"],
        res,
    )
    _check(
        "cage: protected path inside hidden root needs no mask",
        str(tmp / "home/u/.ssh") not in prof["hide_files"] + prof["redeny_dirs"],
        res,
    )
    _check(
        "cage: skeleton dirs listing-denied",
        str(tmp / "srv/runs/r1/work") in prof["listing_denied"]
        and str(tmp / "home/u") in prof["listing_denied"]
        and s.workspace not in prof["listing_denied"],
        res,
    )
    _check(
        "cage: every hidden root (not private tmp) is listing-denied",
        str(tmp / "home") in prof["listing_denied"]
        and str(tmp / "srv") in prof["listing_denied"]
        and "/tmp" not in prof["listing_denied"],
        res,
    )
    _check(
        "cage: escape binaries listed for masking",
        "/usr/bin/bwrap" in linux_cage.MASK_EXEC
        and "/usr/bin/sudo" in linux_cage.MASK_EXEC,
        res,
    )
    for bad, why in (
        (
            {"cli": str(tmp / "home/u/.local/bin/claude")},
            "CLI under hidden root refused",
        ),
        (
            {"must_hide": ["/opt/keys.env"]},
            "must-hide path outside hidden roots refused",
        ),
    ):
        kw = dict(
            cli="/usr/bin/claude",
            cli_home="/x",
            egress_dir="/e",
            sock_dir="/s",
            mode="inject",
            hide=hide,
            must_hide=[],
            exists=always,
        )
        kw.update(bad)
        try:
            linux_cage.build_profile(s, **kw)
            _check(f"cage: {why}", False, res)
        except ValueError:
            _check(f"cage: {why}", True, res)
    argv = cx.bwrap_argv(prof, "/tmp/x/abc.sock", s.workspace, ["claude", "-p"])
    joined = " ".join(argv)
    _check(
        "cage: bwrap isolates net/pid/user and dies with parent",
        all(
            f in argv
            for f in (
                "--unshare-net",
                "--unshare-pid",
                "--unshare-user",
                "--die-with-parent",
                "--new-session",
            )
        )
        and argv[argv.index("--cap-drop") + 1] == "ALL",
        res,
    )
    _check(
        "cage: root read-only, hidden roots tmpfs, workspace rw",
        "--ro-bind / /" in joined
        and f"--tmpfs {tmp / 'home'}" in joined
        and f"--bind {s.workspace} {s.workspace}" in joined,
        res,
    )
    _check(
        "cage: egress socket bound and forwarder wraps argv",
        "--bind /tmp/x/abc.sock /run/pdrl-egress/egress.sock" in joined
        and argv[-2:] == ["claude", "-p"]
        and linux_cage.FWD in argv,
        res,
    )
    _check(
        "cage: --chmod comes after every bind",
        max(i for i, x in enumerate(argv) if x in ("--bind", "--ro-bind"))
        < min(i for i, x in enumerate(argv) if x == "--chmod"),
        res,
    )
    host = {
        "PATH": "/usr/bin",
        "ANTHROPIC_API_KEY": "sk-ant-REAL-KEY-123456789",
        "OPENROUTER_API_KEY": "sk-or-x",
        "GH_TOKEN": "ghp_x",
        "MY_SECRET": "x",
        "AWS_PROFILE": "p",
        "PYTHONPATH": "/repo",
        "LANG": "C",
    }
    env = cx.cage_env(prof, host)
    _check(
        "cage env (inject): no real secret, placeholder key + loopback base URL",
        "sk-ant-REAL-KEY-123456789" not in json.dumps(env)
        and env["ANTHROPIC_API_KEY"] == linux_cage.PLACEHOLDER_KEY
        and env["ANTHROPIC_BASE_URL"].startswith("http://127.0.0.1:")
        and not any(
            k in env
            for k in (
                "OPENROUTER_API_KEY",
                "GH_TOKEN",
                "MY_SECRET",
                "AWS_PROFILE",
                "PYTHONPATH",
            )
        )
        and env["LANG"] == "C"
        and env["HOME"] == s.cli_dir + "/home",
        res,
    )
    env_c = cx.cage_env({**prof, "egress": {**prof["egress"], "mode": "connect"}}, host)
    _check(
        "cage env (connect): only the model key passes",
        env_c.get("ANTHROPIC_API_KEY") == host["ANTHROPIC_API_KEY"]
        and "OPENROUTER_API_KEY" not in env_c
        and "ANTHROPIC_BASE_URL" not in env_c,
        res,
    )

    # host-side egress proxy against a local plain-HTTP upstream (stands in for api.anthropic.com)
    seen = {}

    class Up(http.server.BaseHTTPRequestHandler):
        def log_message(self, *a):
            pass

        def _reply(self):
            seen["key"] = self.headers.get("x-api-key")
            seen["host"] = self.headers.get("Host")
            seen["path"] = self.path
            n = int(self.headers.get("Content-Length") or 0)
            seen["body"] = self.rfile.read(n) if n else b""
            body = b'{"ok":true}'
            if (
                self.path == "/v1/messages?slow=1"
            ):  # headers, then a silent gap longer than the connect timeout
                self.send_response(200)
                self.send_header("request-id", "req_slow")
                self.send_header("Content-Length", str(len(body)))
                self.send_header("Connection", "close")
                self.end_headers()
                self.wfile.flush()
                time.sleep(2.5)
                self.wfile.write(body)
                return
            self.send_response(200)
            self.send_header("request-id", "req_test_123")
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Connection", "close")
            self.end_headers()
            self.wfile.write(body)

        do_GET = do_POST = _reply

    up_port = _free_port()
    srv = http.server.ThreadingHTTPServer(("127.0.0.1", up_port), Up)
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    sock_dir = Path(f"/tmp/pdrl-st-{os.getpid()}")
    log = tmp / "egress.jsonl"
    eprof = {
        "tag": "t",
        "egress": {
            "mode": "inject",
            "allow": [f"127.0.0.1:{up_port}"],
            "port": 3128,
            "key_env": "ANTHROPIC_API_KEY",
            "log": str(log),
            "sock_dir": str(sock_dir),
            "upstream": {"host": "127.0.0.1", "port": up_port, "tls": False},
        },
    }
    eg = cx.Egress(eprof, {"ANTHROPIC_API_KEY": "sk-ant-REAL-KEY-123456789"})
    sock = eg.start(str(sock_dir))
    try:
        r = _unix_request(
            sock, b"CONNECT example.com:443 HTTP/1.1\r\nHost: example.com:443\r\n\r\n"
        )
        _check(
            "egress: CONNECT to a non-allowlisted host -> 403",
            r.startswith(b"HTTP/1.1 403"),
            res,
        )
        body = b'{"model":"x"}'
        r = _unix_request(
            sock,
            b"POST /v1/messages/count_tokens HTTP/1.1\r\nHost: 127.0.0.1:3128\r\n"
            b"x-api-key: PDRL_CAGE_PLACEHOLDER\r\nContent-Type: application/json\r\n"
            b"Content-Length: " + str(len(body)).encode() + b"\r\n\r\n" + body,
        )
        _check(
            "egress: reverse proxy injects the real key, drops the placeholder",
            r.startswith(b"HTTP/1.0 200") or r.startswith(b"HTTP/1.1 200"),
            res,
        )
        _check(
            "egress: upstream saw real key, upstream host, path and body",
            seen.get("key") == "sk-ant-REAL-KEY-123456789"
            and seen.get("host") == "127.0.0.1"
            and seen.get("path") == "/v1/messages/count_tokens"
            and seen.get("body") == body,
            res,
        )
        # cvdp-3-e94ee09 regression: the connect timeout (20 s) was also the READ timeout, so a
        # silent gap (non-streaming retry, long thinking) cut the call and the client hung.
        ct, rt = cx.Egress.CONNECT_TIMEOUT_S, cx.Egress.READ_TIMEOUT_S
        try:
            cx.Egress.CONNECT_TIMEOUT_S = 1
            r = _unix_request(
                sock,
                b"POST /v1/messages?slow=1 HTTP/1.1\r\nHost: 127.0.0.1:3128\r\nContent-Length: 0\r\n\r\n",
            )
            _check(
                "egress: a silent upstream gap longer than the connect timeout is not cut",
                r.startswith(b"HTTP/1.0 200") and r.endswith(b'{"ok":true}'),
                res,
            )
            cx.Egress.READ_TIMEOUT_S = 1
            t_s = time.monotonic()
            r = _unix_request(
                sock,
                b"POST /v1/messages?slow=1 HTTP/1.1\r\nHost: 127.0.0.1:3128\r\nContent-Length: 0\r\n\r\n",
            )
            _check(
                "egress: an upstream read timeout closes the client at once (no hang)",
                time.monotonic() - t_s < 5 and not r.endswith(b'{"ok":true}'),
                res,
            )
        finally:
            cx.Egress.CONNECT_TIMEOUT_S, cx.Egress.READ_TIMEOUT_S = ct, rt
        r = _unix_request(
            sock, b"GET http://example.com/ HTTP/1.1\r\nHost: example.com\r\n\r\n"
        )
        _check(
            "egress: absolute-URI request to another host -> 403",
            r.startswith(b"HTTP/1.1 403"),
            res,
        )
        time.sleep(0.2)
        logs = [json.loads(x) for x in log.read_text().splitlines()]
        http_ok = [x for x in logs if x.get("kind") == "http" and x.get("allowed")]
        _check(
            "egress: log records status + request id, never the key",
            http_ok
            and http_ok[0]["status"] == 200
            and http_ok[0]["request_id"] == "req_test_123"
            and "sk-ant-REAL" not in log.read_text()
            and sum(1 for x in logs if x.get("allowed") is False) == 2
            and any("timed out" in (x.get("error") or "") for x in http_ok),
            res,
        )
        # in-cage forwarder end to end (no namespace here: loopback port -> unix socket -> proxy)
        fport = _free_port()
        client = (
            "import socket,sys;c=socket.create_connection(('127.0.0.1',%d),5);"
            "c.sendall(b'CONNECT evil.example:443 HTTP/1.1\\r\\n\\r\\n');print(c.recv(100).split(b'\\r\\n')[0].decode())"
            % fport
        )
        cp = subprocess.run(
            [
                sys.executable,
                "-I",
                linux_cage.FWD,
                sock,
                str(fport),
                "--",
                sys.executable,
                "-c",
                "import time;time.sleep(0.5);" + client,
            ],
            capture_output=True,
            text=True,
            timeout=30,
            stdin=subprocess.DEVNULL,
        )
        _check(
            "forwarder: loopback port reaches the host proxy (403 for a foreign host)",
            cp.stdout.strip() == "HTTP/1.1 403 Forbidden",
            res,
        )
    finally:
        eg.stop()
        srv.shutdown()
        try:
            sock_dir.rmdir()
        except OSError:
            pass


def tracking_tests(res, tmp: Path):
    from pdrl_loop import tracking as tr

    h1, h2 = tr.code_hash(), tr.code_hash()
    _check(
        "tracking: code hash is 7 hex and stable",
        len(h1) == 7 and h1 == h2 and int(h1, 16) >= 0,
        res,
    )
    _check(
        "tracking: dataset slugs",
        tr.dataset_slug("ext:verilogeval") == "verilogeval"
        and tr.dataset_slug("ext:analogcoder") == "analogcoder",
        res,
    )
    root = tmp / "runs"
    (root / "cvdp-1-abcdef0").mkdir(parents=True)
    (root / "cvdp-3-1234567").mkdir()
    (root / "cvdp-x-1234567").mkdir()
    _check(
        "tracking: next attempt",
        tr.next_attempt(root, "cvdp") == 4 and tr.next_attempt(root, "rtllm") == 1,
        res,
    )
    lines = [
        json.dumps({"type": "user", "timestamp": "2026-11-06T00:00:00.000Z"}),
        json.dumps(
            {
                "type": "assistant",
                "requestId": "req_1",
                "timestamp": "2026-11-06T00:00:03.000Z",
                "message": {
                    "id": "m1",
                    "model": "claude-opus-5-5",
                    "usage": {
                        "input_tokens": 2,
                        "cache_read_input_tokens": 100,
                        "cache_creation_input_tokens": 50,
                        "output_tokens": 10,
                        "output_tokens_details": {"thinking_tokens": 4},
                    },
                },
            }
        ),
        json.dumps(
            {
                "type": "assistant",
                "requestId": "req_1",
                "timestamp": "2026-11-06T00:00:04.000Z",
                "message": {
                    "id": "m1",
                    "model": "claude-opus-5-5",
                    "usage": {
                        "input_tokens": 2,
                        "cache_read_input_tokens": 100,
                        "cache_creation_input_tokens": 50,
                        "output_tokens": 30,
                        "output_tokens_details": {"thinking_tokens": 4},
                    },
                },
            }
        ),
        json.dumps({"type": "user", "timestamp": "2026-11-06T00:00:05.000Z"}),
        json.dumps(
            {
                "type": "assistant",
                "requestId": "req_2",
                "timestamp": "2026-11-06T00:00:07.500Z",
                "message": {
                    "id": "m2",
                    "model": "claude-opus-5-5",
                    "usage": {"output_tokens": 5},
                },
            }
        ),
    ]
    calls = tr.agent_calls_from_lines(lines)
    _check(
        "tracking: per-message calls deduped with request id, thinking and latency",
        len(calls) == 2
        and calls[0]["request_id"] == "req_1"
        and calls[0]["tokens"]["output"] == 30
        and calls[0]["tokens"]["thinking"] == 4
        and calls[0]["latency_s"] == 3.0
        and calls[1]["latency_s"] == 2.5,
        res,
    )
    t = tr.Tracker(
        tmp / "vm" / "r1",
        "cvdp-9-abcdef0",
        mirror_to=tmp / "mac" / "r1",
        echo_markers=False,
    )
    t.update_manifest(dataset="ext:cvdp", status="running")
    t.stage_start("split", 0.0)
    t.call(
        kind="llm",
        role="judge-claude",
        model="m",
        tokens={"input": 5, "output": 7, "thinking": 2},
        cost_usd=0.01,
        latency_s=1.0,
        request_id="req_x",
    )
    try:
        raise ValueError("boom")
    except ValueError as exc:
        tb = t.write_traceback("split", exc)
        t.stage_end("split", "halted", 0.01, error=exc, traceback_path=tb)
    ev = [json.loads(x) for x in (tmp / "vm/r1/events.jsonl").read_text().splitlines()]
    end = ev[-1]
    _check(
        "tracking: stage end has status, error class/message, traceback, cost, tokens",
        end["status"] == "halted"
        and end["error_class"] == "ValueError"
        and end["error_message"] == "boom"
        and Path(end["traceback_path"]).is_file()
        and end["cost_usd"] == 0.01
        and end["tokens"]["output"] == 7
        and end["n_calls"] == 1,
        res,
    )
    _check(
        "tracking: run dir mirrored after the stage (rsync)",
        (tmp / "mac/r1/events.jsonl").is_file()
        and (tmp / "mac/r1/manifest.json").is_file()
        and "PDRL_STAGE_DONE split halted"
        in (tmp / "mac/r1/stage_markers.log").read_text(),
        res,
    )
    c = json.loads((tmp / "vm/r1/calls.jsonl").read_text().splitlines()[0])
    _check(
        "tracking: calls.jsonl has the contract fields",
        all(
            k in c
            for k in (
                "stage",
                "model",
                "input_tokens",
                "cache_read_tokens",
                "cache_write_tokens",
                "output_tokens",
                "thinking_tokens",
                "cost_usd",
                "latency_s",
                "request_id",
            )
        ),
        res,
    )
    tr.index_append(tmp / "index.jsonl", tr.index_record(tmp / "vm/r1", "/mac/r1"))
    tr.index_append(tmp / "index.jsonl", tr.index_record(tmp / "vm/r1", "/mac/r1"))
    rows = [json.loads(x) for x in (tmp / "index.jsonl").read_text().splitlines()]
    _check(
        "tracking: index lines carry run_id, dataset, status, cost, path",
        len(rows) == 2
        and rows[0]["run_id"] == "cvdp-9-abcdef0"
        and rows[0]["path"] == "/mac/r1"
        and "cost_usd" in rows[0]
        and rows[0]["status"] == "running",
        res,
    )


class _StubTerms:
    ids = {"t1"}

    def size(self):
        return {}


class _StubDS:
    kind = "ext"
    name = "ext:stub"
    default_exclude = ["t9"]

    def __init__(self, fail_tasks=(), raise_on=None):
        self.fail_tasks, self.raise_on = set(fail_tasks), raise_on

    def leak_terms(self):
        from pdrl_loop.leak import LeakTerms

        t = LeakTerms()
        t.ids.add("t1")
        return t

    def license(self):
        return "test"

    def base_system_prompt(self):
        return "BASE", {"source": "stub"}

    def oracle_pool(
        self, *, seed, need, exclude, work, oracle_run=None, pool=None, fake=False
    ):
        ids = [
            f"t{i}"
            for i in range(1, 10)
            if f"t{i}" not in set(exclude) | set(self.default_exclude)
        ]
        return ids, {"source": "stub"}

    def runner(self, *, fake, out, guard, cfg):
        ds = self

        class R:
            def run(self, ref, harness, *, stage, arm, rep):
                from pdrl_loop.adapters import save_transcripts

                if ds.raise_on and ds.raise_on == (stage, ref):
                    raise _IsoErr(
                        "isolation probe failed (refusing the paid turn): ['shell_cat']"
                    )
                rec = {
                    "stage": stage,
                    "arm": arm,
                    "harness": harness.name,
                    "harness_sha": harness.sha,
                    "task": ref,
                    "rep": rep,
                    "passed": ref not in ds.fail_tasks,
                    "score": None,
                    "grade_error": None,
                    "cost_usd": 0.0,
                    "cost_metered": True,
                    "tokens": {},
                    "wall_s": 0.0,
                    "route": "fake",
                    "model": "fake",
                    "effort": None,
                    "error": None,
                    "grade_detail": {"log": "x" * 30},
                }
                return save_transcripts(
                    out, rec, [json.dumps({"type": "result", "result": "done"})]
                )

        return R()


class _IsoErr(RuntimeError):
    pass


_IsoErr.__name__ = "IsolationError"


def _cfg(out: Path, **kw):
    c = {
        "out": str(out),
        "fake_model": True,
        "cap_usd": 0.0,
        "seed": 7,
        "n_search": 1,
        "n_val": 1,
        "n_test": 1,
        "smoke_pool": True,
        "search_from_h0_fails": True,
        "n_screen": 4,
        "k_search": 1,
        "k_ab": 1,
        "k_final": 1,
        "k_protect": 0,
        "exclude": [],
        "oracle_run": None,
        "task_pool": None,
        "driver": "auto",
        "model": "m",
        "effort": "high",
        "route": "direct",
        "judge_route": "direct",
        "stage_routes": {},
        "or_provider": "x",
        "run_ceiling_usd": 1.0,
        "timeout_s": 10,
        "max_turns": 5,
        "work_root": str(out / "work"),
        "judge_max_tokens": 100,
        "judge_effort": "high",
        "fixer_max_tokens": 100,
        "fixer_effort": "high",
        "fixer_attempts": 2,
        "alpha": 0.05,
        "n_boot": 200,
        "tolerance": 0.0,
        "protected_lcb": 0.9,
    }
    c.update(kw)
    return c


def loop_tests(res, tmp: Path):
    from pdrl_loop.loop import Loop
    from pdrl_loop.tracking import Tracker

    # search split drawn from the candidate H0 fails
    out = tmp / "loopA"
    probe = Loop(_StubDS(), _cfg(out / "probe"))
    probe.stage_split()
    cands = probe.state["search_candidates"]
    target = cands[1]
    tr = Tracker(out / "run", "stub-1-abcdef0", echo_markers=False)
    lp = Loop(_StubDS(fail_tasks=[target]), _cfg(out / "run"), tracker=tr)
    r = lp.run()
    sp = json.loads((out / "run/split.json").read_text())
    _check(
        "loop: search split = the screened candidate H0 failed",
        sp["split"]["search"] == [target]
        and sp["search_selection"]["h0_failed"] == [target]
        and len(sp["search_selection"]["screened"]) == 2,
        res,
    )
    _check(
        "loop: val/test registered before any run and unchanged",
        sp["registered"]["val"] == sp["split"]["val"]
        and sp["registered"]["test"] == sp["split"]["test"],
        res,
    )
    _check(
        "loop: dataset default excludes applied",
        "t9" not in json.dumps(sp["split"]) and "t9" in sp["exclude"],
        res,
    )
    _check(
        "loop: full fake run completes with all stages",
        r["status"] == "complete"
        and r["stages_done"]
        == ["split", "h0", "jury", "fix", "dispose", "final", "results"],
        res,
    )
    from pdrl_loop.loop import STAGES

    ev = [json.loads(x) for x in (out / "run/events.jsonl").read_text().splitlines()]
    sev = [e for e in ev if e["stage"] in STAGES]
    _check(
        "loop: one start + one end event per stage",
        sum(1 for e in sev if e["phase"] == "start") == 7
        and sum(1 for e in sev if e["phase"] == "end" and e["status"] == "ok") == 7,
        res,
    )
    _check(
        "loop: grader logs written per run",
        len(list((out / "run/grader").glob("*.json"))) == len(r["runs"]),
        res,
    )
    _check(
        "loop: jury raw replies per vendor",
        all(
            (out / f"run/jury/raw/{j}.txt").is_file() for j in ("claude", "gpt", "kimi")
        ),
        res,
    )
    # no H0 failure: fallback recorded
    lp2 = Loop(_StubDS(), _cfg(tmp / "loopB"))
    lp2.run(stages=["split", "h0"])
    sp2 = json.loads((tmp / "loopB/split.json").read_text())
    _check(
        "loop: no H0 failure -> fallback to a passing task, noted",
        sp2["search_selection"]["note"]
        and len(sp2["split"]["search"]) == 1
        and sp2["search_selection"]["h0_failed"] == [],
        res,
    )
    # an isolation error is a clean halt that still writes results
    out3 = tmp / "loopC"
    tr3 = Tracker(out3, "stub-2-abcdef0", echo_markers=False)
    lp3 = Loop(_StubDS(raise_on=("h0", cands[0])), _cfg(out3), tracker=tr3)
    r3 = lp3.run()
    ev3 = [json.loads(x) for x in (out3 / "events.jsonl").read_text().splitlines()]
    h0_end = [e for e in ev3 if e["stage"] == "h0" and e["phase"] == "end"][0]
    _check(
        "loop: IsolationError -> clean halt, results.json + manifest written",
        r3["status"] == "halted"
        and (out3 / "results.json").is_file()
        and json.loads((out3 / "manifest.json").read_text())["status"] == "halted"
        and h0_end["error_class"] == "IsolationError"
        and Path(h0_end["traceback_path"]).is_file()
        and (out3 / "halts.jsonl").is_file(),
        res,
    )


def guard_tests(res, tmp: Path):
    from pdrl_loop.cost import CostGuard

    g = CostGuard(5.0, tmp / "ledger_nc.jsonl")
    r = g.reserve("agent:h0", 3.0)
    g.settle(r, 0.0, no_model_call=True)
    _check(
        "guard: a run with no model call settles at $0",
        g.spent == 0.0 and g.remaining() == 5.0,
        res,
    )


def hygiene_tests(res, tmp: Path):
    from pdrl_loop.adapters import ext

    _check(
        "hygiene: AnalogCoder graded at concurrency 1; proxy refs map to their target",
        ext.GRADE_CONCURRENCY["analogcoder"] == 1
        and ext.target_of("t_0001@proxy:t_0004") == "t_0001"
        and ext.target_of("p1") == "p1"
        and ext.known_upstream_defects("no_such_bench") == {},
        res,
    )


def run_v2(res, tmp: Path):
    for fn in (sandbox_tests, tracking_tests, loop_tests, guard_tests, hygiene_tests):
        try:
            fn(res, tmp)
        except Exception as exc:  # noqa: BLE001 - a crashing group is a failing check, not a crash
            import traceback

            traceback.print_exc()
            res.append((f"{fn.__name__} crashed: {type(exc).__name__}: {exc}", False))
