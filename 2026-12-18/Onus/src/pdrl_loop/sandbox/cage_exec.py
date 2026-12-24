#!/usr/bin/python3 -I
"""Linux stand-in for ``sandbox-exec -f <profile> argv...`` (PD-RL loop, merged backend).

Merges the three scratch smoke cages (RTLLM: home tmpfs + listing denial; CVDP:
in-process host allowlist proxy + unix-socket forward; SGAnalog: escape-binary masks,
extra probe). Stdlib only, runs host-side as the run user with ``python3 -I``.

The profile is the JSON written by ``linux_cage.prepare``. ``argv`` runs under
bubblewrap with:
* ``/`` read-only; ``/home /root /srv /mnt /media /opt/pdrl-secrets /var/log
  /var/lib/cloud /run`` (and whatever the profile adds) replaced by empty tmpfs, so
  EXT_BENCH_ROOT (references, graders, other runs), the repo copy, the run store and
  the key file are ABSENT from the mount namespace; ``/tmp /var/tmp /dev/shm`` are
  private tmpfs;
* only the task workspace and the task's private CLI dir bound back read-write; the
  declared toolchain roots read-only; skeleton dirs on the way to them execute-only
  (stat yes, list no); protected paths inside an exposed root masked again;
* escape binaries (sudo, su, ssh, bwrap, unshare, nsenter, ...) masked with /dev/null;
* private user/pid/ipc/uts/net/cgroup namespaces, ``--die-with-parent``,
  ``--new-session``, all capabilities dropped;
* NO network but loopback. A forwarder inside (cage_fwd.py) turns 127.0.0.1:<port>
  into a unix socket served by THIS process outside the cage, which:
    - tunnels ``CONNECT host:port`` only for the allowlist (api.anthropic.com:443);
    - in ``inject`` mode also reverse-proxies plain HTTP to https://api.anthropic.com,
      replacing the in-cage PLACEHOLDER key with the real one, so the real model key
      never enters the cage (env, /proc, files): the agent cannot read it. Only the
      endpoints the CLI uses pass (``ALLOWED_HTTP``); with no host key only the free
      ``GET /v1/models`` goes upstream, unauthenticated (the keyless verify probe's 401),
      and every other allowed endpoint is answered 502; every /v1/messages response is
      metered from its ``usage`` and, with a profile ``budget_usd``, a new call is refused
      once the metered spend reaches it, so a caged process calling the proxy directly
      cannot spend past the run budget (the run's reservation covers the last call);
  and logs every attempt (target, verdict, status, request-id, bytes; never headers
  or payload) to the profile's egress log, which lives outside every rw root.
"""

from __future__ import annotations

import json
import os
import re
import signal
import socket
import ssl
import subprocess
import sys
import threading
import time
import uuid

BWRAP = "/usr/bin/bwrap"
SOCK_IN_DIR = "/run/pdrl-egress"
SOCK_IN = SOCK_IN_DIR + "/egress.sock"
PRIVATE_TMP = ("/tmp", "/var/tmp", "/dev/shm")
# Env names that never enter the cage (matched per "_" token, plus exact names).
SECRET_TOKENS = {
    "KEY",
    "KEYS",
    "TOKEN",
    "TOKENS",
    "SECRET",
    "SECRETS",
    "PASS",
    "PASSWD",
    "PASSWORD",
    "CREDENTIAL",
    "CREDENTIALS",
    "AUTH",
    "COOKIE",
    "SESSION",
    "PAT",
}
SECRET_EXACT = {
    "ANTHROPIC_API_KEY",
    "ANTHROPIC_AUTH_TOKEN",
    "CLAUDE_CODE_OAUTH_TOKEN",
    "ANTHROPIC_BASE_URL",
    "ANTHROPIC_CUSTOM_HEADERS",
    "OPENROUTER_API_KEY",
    "OPEN_AI_API",
    "OPENAI_API_KEY",
    "KIMI_API",
    "GOOGLE_APPLICATION_CREDENTIALS",
    "SSH_AUTH_SOCK",
    "PDRL_KEYS_FILE",
    "DATABASE_URL",
    "PYTHONPATH",
    "HTTPS_PROXY",
    "HTTP_PROXY",
    "https_proxy",
    "http_proxy",
    "ALL_PROXY",
    "NO_PROXY",
    "no_proxy",
    "BASH_ENV",
    "ENV",
    "LD_PRELOAD",
    "LD_LIBRARY_PATH",
}
SECRET_PREFIXES = (
    "AWS_",
    "GCE_",
    "GCLOUD_",
    "CLOUDSDK_",
    "GH_",
    "GITHUB_",
    "HF_",
    "OTEL_EXPORTER_OTLP_HEADERS",
)


def secret_like(name: str) -> bool:
    up = name.upper()
    if name in SECRET_EXACT or up in SECRET_EXACT or up.startswith(SECRET_PREFIXES):
        return True
    toks = set(up.split("_"))
    return bool(toks & SECRET_TOKENS) or up.endswith("_API")


def cage_env(profile: dict, host_env: dict) -> dict:
    """Env the caged process gets: host env minus anything secret-like, plus the
    profile's settings. Inject mode sets a PLACEHOLDER key + the loopback base URL."""
    env = {k: v for k, v in host_env.items() if not secret_like(k)}
    env.update(profile.get("setenv") or {})
    eg = profile.get("egress") or {}
    port = str(eg.get("port", 3128))
    px = f"http://127.0.0.1:{port}"
    for k in ("HTTPS_PROXY", "https_proxy", "HTTP_PROXY", "http_proxy"):
        env[k] = px
    env["NO_PROXY"] = env["no_proxy"] = "127.0.0.1,localhost"
    mode = eg.get("mode", "inject")
    if mode == "inject":
        env["ANTHROPIC_BASE_URL"] = px
        env["ANTHROPIC_API_KEY"] = eg.get("placeholder", "PDRL_CAGE_PLACEHOLDER")
    elif mode == "connect":
        k = eg.get("key_env", "ANTHROPIC_API_KEY")
        if host_env.get(k):
            env[k] = host_env[
                k
            ]  # connect mode: the CLI holds the real key (documented residual)
    return env


def bwrap_argv(
    profile: dict, sock_path: str | None, cwd: str, argv: list[str]
) -> list[str]:
    """Pure: the bubblewrap command line for ``argv`` under ``profile``."""
    a = [
        profile.get("bwrap", BWRAP),
        "--die-with-parent",
        "--new-session",
        "--unshare-user",
        "--unshare-pid",
        "--unshare-ipc",
        "--unshare-uts",
        "--unshare-net",
        "--unshare-cgroup-try",
        "--cap-drop",
        "ALL",
        "--hostname",
        "pdrl-cage",
        "--ro-bind",
        "/",
        "/",
        "--dev",
        "/dev",
        "--proc",
        "/proc",
    ]
    for d in profile["hide_dirs"]:
        a += ["--perms", "1777" if d in PRIVATE_TMP else "0755", "--tmpfs", d]
    for f in profile.get("hide_files", []):
        a += ["--ro-bind", "/dev/null", f]
    for p in profile["ro_binds"]:
        a += ["--ro-bind", p, p]
    for src, dst in (
        profile.get("ro_bind_map") or []
    ):  # analog: $PDK_ROOT at /foss/pdks, ...
        a += ["--ro-bind", src, dst]
    for p in profile["rw_binds"]:
        a += ["--bind", p, p]
    for p in profile.get("redeny_dirs", []):
        a += ["--perms", "0000", "--tmpfs", p]
    for p in profile.get("mask_exec", []):
        a += ["--ro-bind", "/dev/null", p]
    fwd = profile.get("fwd")
    if sock_path:
        a += ["--dir", SOCK_IN_DIR, "--bind", sock_path, SOCK_IN]
    for d in profile.get("listing_denied", []):
        a += ["--chmod", "0111", d]
    a += ["--chdir", cwd, "--"]
    if sock_path and fwd:
        port = str((profile.get("egress") or {}).get("port", 3128))
        a += [profile.get("python", "/usr/bin/python3"), "-I", fwd, SOCK_IN, port, "--"]
    return a + list(argv)


# --------------------------------------------------------------------------- egress
class UsageMeter:
    """Reads the token ``usage`` out of one Anthropic Messages response as it streams past
    (plain JSON or SSE; chunked transfer-encoding decoded for the scan only, the bytes the
    client gets are untouched). The largest value seen per field is the call's usage:
    message_start carries the input counts, message_delta the cumulative output count."""

    FIELDS = (
        "input_tokens",
        "output_tokens",
        "cache_creation_input_tokens",
        "cache_read_input_tokens",
    )
    RX = re.compile(
        rb'"(input_tokens|output_tokens|cache_creation_input_tokens|cache_read_input_tokens)"'
        rb"\s*:\s*(\d+)"
    )

    def __init__(self) -> None:
        self.usage = dict.fromkeys(self.FIELDS, 0)
        self._head = b""
        self._body = False
        self._chunked = False
        self._cbuf = b""
        self._cleft = 0
        self._cskip = 0
        self._tail = b""

    def feed(self, d: bytes) -> None:
        if not self._body:
            self._head += d
            if b"\r\n\r\n" not in self._head:
                return
            h, _, d = self._head.partition(b"\r\n\r\n")
            self._body, self._head = True, b""
            self._chunked = b"transfer-encoding: chunked" in h.lower()
        self._scan(self._dechunk(d) if self._chunked else d)

    def _dechunk(self, d: bytes) -> bytes:
        out = bytearray()
        self._cbuf += d
        while self._cbuf:
            if self._cleft:
                take = self._cbuf[: self._cleft]
                out += take
                self._cbuf = self._cbuf[len(take) :]
                self._cleft -= len(take)
                if self._cleft:
                    break
                self._cskip = 2  # the CRLF after the chunk data
            if self._cskip:
                n = min(self._cskip, len(self._cbuf))
                self._cbuf, self._cskip = self._cbuf[n:], self._cskip - n
                if self._cskip:
                    break
            i = self._cbuf.find(b"\r\n")
            if i < 0:
                break
            line, self._cbuf = self._cbuf[:i], self._cbuf[i + 2 :]
            try:
                self._cleft = int(line.split(b";")[0].strip() or b"0", 16)
            except ValueError:
                self._cleft = 0
            if not self._cleft:
                self._cbuf = b""  # last chunk (or garbage): nothing more to scan
                break
        return bytes(out)

    def _scan(self, d: bytes) -> None:
        buf = self._tail + d
        for m in self.RX.finditer(buf):
            if m.end() == len(buf):
                continue  # the number may go on in the next read; the tail re-scans it
            k = m.group(1).decode()
            self.usage[k] = max(self.usage[k], int(m.group(2)))
        self._tail = buf[-256:]

    def usd(self, price: dict) -> float:
        u, pin = self.usage, float(price["in"])
        return (
            u["input_tokens"] * pin
            + u["cache_creation_input_tokens"] * float(price.get("cache_write", pin))
            + u["cache_read_input_tokens"] * float(price.get("cache_read", pin))
            + u["output_tokens"] * float(price["out"])
        ) / 1e6


class Egress:
    """Host-side allowlist proxy on a unix socket (one per cage-exec invocation)."""

    #: (method, path without query) the inject-mode reverse proxy forwards; all else is 403.
    #: The CLI's own traffic in every smoke egress log was POST /v1/messages + GET /v1/models.
    ALLOWED_HTTP = {
        ("POST", "/v1/messages"),
        ("POST", "/v1/messages/count_tokens"),
        ("GET", "/v1/models"),
    }
    METERED = "/v1/messages"
    #: the one request forwarded when the host has no key: free, unauthenticated, answered 401
    KEYLESS_HTTP = ("GET", "/v1/models")

    def __init__(self, profile: dict, host_env: dict) -> None:
        eg = profile.get("egress") or {}
        self.allow = set(eg.get("allow") or ["api.anthropic.com:443"])
        self.mode = eg.get("mode", "inject")
        up = eg.get("upstream") or {}
        self.up_host = up.get("host", "api.anthropic.com")
        self.up_port = int(up.get("port", 443))
        self.up_tls = bool(up.get("tls", True))
        self.port = int(eg.get("port", 3128))
        self.key = (
            host_env.get(eg.get("key_env", "ANTHROPIC_API_KEY"))
            if self.mode == "inject"
            else None
        )
        self.log_path = eg.get("log")
        #: run budget the proxy enforces on metered /v1/messages calls (None: no proxy budget)
        self.budget = None if eg.get("budget_usd") is None else float(eg["budget_usd"])
        self.price = eg.get("price") or {}
        self.spent = 0.0
        self.tag = profile.get("tag")
        self._lock = threading.Lock()
        self.srv = None
        self.sock_path = None

    def log(self, rec: dict) -> None:
        if not self.log_path:
            return
        rec = {
            "t": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
            "tag": self.tag,
            **rec,
        }
        with self._lock, open(self.log_path, "a") as f:
            f.write(json.dumps(rec) + "\n")

    def start(self, sock_dir: str) -> str:
        os.makedirs(sock_dir, exist_ok=True)
        self.sock_path = os.path.join(sock_dir, uuid.uuid4().hex[:12] + ".sock")
        self.srv = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        self.srv.bind(self.sock_path)
        os.chmod(self.sock_path, 0o600)
        self.srv.listen(64)
        threading.Thread(target=self._serve, daemon=True).start()
        return self.sock_path

    def stop(self) -> None:
        try:
            if self.srv:
                self.srv.close()
            if self.sock_path:
                os.unlink(self.sock_path)
        except OSError:
            pass

    def _serve(self) -> None:
        while True:
            try:
                c, _ = self.srv.accept()
            except OSError:
                return
            threading.Thread(target=self.handle, args=(c,), daemon=True).start()

    @staticmethod
    def _pump(a, b, ctr, k):
        try:
            while True:
                d = a.recv(65536)
                if not d:
                    break
                b.sendall(d)
                ctr[k] += len(d)
        except OSError:
            pass
        finally:
            try:
                b.shutdown(socket.SHUT_WR)
            except OSError:
                pass

    # 20 s bounds the TCP/TLS handshake only. The READ timeout must outlast the longest silent
    # gap of a model call: after a stream error the Claude CLI retries NON-streaming, and the
    # first upstream byte then only arrives when the whole (thinking) response is done. A 20 s
    # read timeout cut every such retry at 20 s (cvdp-3-e94ee09: 3 x "Request timed out", stall).
    CONNECT_TIMEOUT_S = 20
    READ_TIMEOUT_S = 900

    def _upstream(self, host: str, port: int, tls: bool):
        s = socket.create_connection((host, port), self.CONNECT_TIMEOUT_S)
        if tls:
            s = ssl.create_default_context().wrap_socket(s, server_hostname=host)
        s.settimeout(self.READ_TIMEOUT_S)
        return s

    @staticmethod
    def _hard_close(*socks) -> None:
        """shutdown() before close(): a plain close() does not wake the pump thread blocked in
        recv() on the same socket, so the in-cage client never saw EOF and hung until its own
        5-minute request timeout."""
        for s in socks:
            try:
                s.shutdown(socket.SHUT_RDWR)
            except OSError:
                pass
            try:
                s.close()
            except OSError:
                pass

    def handle(self, c) -> None:
        t0 = time.monotonic()
        try:
            buf = b""
            while b"\r\n\r\n" not in buf and len(buf) < 65536:
                d = c.recv(8192)
                if not d:
                    break
                buf += d
            head, _, rest = buf.partition(b"\r\n\r\n")
            lines = head.decode("latin-1", "replace").split("\r\n")
            parts = lines[0].split()
            meth, target = (parts[0], parts[1]) if len(parts) >= 2 else ("?", "?")
            if meth == "CONNECT":
                self._connect(c, target, rest, t0)
            elif self.mode == "inject":
                self._reverse(c, meth, target, lines[1:], rest, t0)
            else:
                self._deny(c, "http", meth, target)
        except Exception as e:  # noqa: BLE001
            self.log(
                {
                    "kind": "error",
                    "error": f"{type(e).__name__}: {e}"[:200],
                    "allowed": None,
                }
            )
            try:
                c.close()
            except OSError:
                pass

    def _deny(self, c, kind, meth, target, reason=None):
        rec = {"kind": kind, "method": meth, "target": target[:200], "allowed": False}
        if reason:
            rec["reason"] = reason
        self.log(rec)
        try:
            c.sendall(
                b"HTTP/1.1 403 Forbidden\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
            )
        finally:
            c.close()

    def _connect(self, c, target, rest, t0):
        if target not in self.allow:
            return self._deny(c, "connect", "CONNECT", target)
        host, port = target.rsplit(":", 1)
        up = self._upstream(host, int(port), False)
        c.sendall(b"HTTP/1.1 200 Connection established\r\n\r\n")
        if rest:
            up.sendall(rest)
        ctr = {"up": len(rest), "down": 0}
        t = threading.Thread(target=self._pump, args=(c, up, ctr, "up"), daemon=True)
        t.start()
        self._pump(up, c, ctr, "down")
        self._hard_close(up, c)
        t.join(5)
        self.log(
            {
                "kind": "connect",
                "target": target,
                "allowed": True,
                "bytes_up": ctr["up"],
                "bytes_down": ctr["down"],
                "ms": int((time.monotonic() - t0) * 1000),
            }
        )

    def _reverse(self, c, meth, target, header_lines, rest, t0):
        path = target
        if target.startswith(("http://", "https://")):
            hostport = target.split("://", 1)[1].split("/", 1)[0]
            ok_hosts = {
                f"127.0.0.1:{self.port}",
                f"localhost:{self.port}",
                self.up_host,
                f"{self.up_host}:{self.up_port}",
            }
            if hostport not in ok_hosts:
                return self._deny(c, "http", meth, target)
            path = (
                "/" + target.split("://", 1)[1].split("/", 1)[1]
                if "/" in target.split("://", 1)[1]
                else "/"
            )
        if not path.startswith("/"):
            return self._deny(c, "http", meth, target)
        route = path.split("?", 1)[0]
        if (meth, route) not in self.ALLOWED_HTTP:
            return self._deny(c, "http", meth, target, "endpoint not allowed")
        metered = route == self.METERED
        if metered and self.budget is not None:
            if not self.price.get("in") or not self.price.get("out"):
                return self._deny(c, "http", meth, target, "no price: cannot meter")
            with self._lock:
                spent = self.spent
            if spent >= self.budget:
                return self._deny(
                    c,
                    "http",
                    meth,
                    target,
                    f"run budget ${self.budget:.4f} spent (${spent:.4f} metered)",
                )
        # No host key (verify runs before push_keys.sh): only the free GET /v1/models goes
        # upstream, unauthenticated, so the cage probe sees the real API's 401 and proves the
        # cage -> proxy -> api path end to end. Everything else (POST /v1/messages,
        # count_tokens) still fails closed with 502: nothing billable leaves without a key.
        keyless_probe = not self.key and (meth, route) == self.KEYLESS_HTTP
        if not self.key and not keyless_probe:
            self.log(
                {
                    "kind": "http",
                    "method": meth,
                    "path": path[:200],
                    "allowed": False,
                    "error": "no key on the host side (inject mode)",
                }
            )
            c.sendall(
                b"HTTP/1.1 502 Bad Gateway\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
            )
            c.close()
            return
        drop = {
            "host",
            "x-api-key",
            "authorization",
            "connection",
            "keep-alive",
            "proxy-connection",
            "proxy-authorization",
            "te",
            "upgrade",
            "accept-encoding",  # identity bodies: the usage meter reads them
        }
        out = [f"{meth} {path} HTTP/1.1", f"Host: {self.up_host}"]
        if self.key:
            out.append(f"x-api-key: {self.key}")
        out.append("Connection: close")
        out += [
            h
            for h in header_lines
            if h and h.split(":", 1)[0].strip().lower() not in drop
        ]
        up = self._upstream(self.up_host, self.up_port, self.up_tls)
        up.sendall(("\r\n".join(out) + "\r\n\r\n").encode("latin-1") + rest)
        ctr = {"up": len(rest), "down": 0}
        t = threading.Thread(target=self._pump, args=(c, up, ctr, "up"), daemon=True)
        t.start()
        status, req_id, first = None, None, True
        meter = UsageMeter() if metered else None
        try:
            while True:
                d = up.recv(65536)
                if not d:
                    break
                if meter:
                    meter.feed(d)
                if first:
                    first = False
                    hd = (
                        d.split(b"\r\n\r\n", 1)[0]
                        .decode("latin-1", "replace")
                        .split("\r\n")
                    )
                    try:
                        status = int(hd[0].split()[1])
                    except (IndexError, ValueError):
                        status = None
                    for h in hd[1:]:
                        k, _, v = h.partition(":")
                        if k.strip().lower() == "request-id":
                            req_id = v.strip()[:80]
                c.sendall(d)
                ctr["down"] += len(d)
        except OSError as e:
            err = f"{type(e).__name__}: {e}"[:200]
        else:
            err = None
        rec = {
            "kind": "http",
            "method": meth,
            "path": path.split("?")[0][:200],
            "allowed": True,
            "upstream": self.up_host,
            "status": status,
            "request_id": req_id,
            "bytes_up": ctr["up"],
            "bytes_down": ctr["down"],
            "ms": int((time.monotonic() - t0) * 1000),
        }
        if err:
            rec["error"] = err
        if keyless_probe:
            rec["keyless"] = True
        if meter and self.price.get("in") and self.price.get("out"):
            cost = meter.usd(self.price)
            with self._lock:
                self.spent += cost
                rec["spent_usd"] = round(self.spent, 6)
            rec["usage"] = meter.usage
            rec["usd"] = round(cost, 6)
        self.log(rec)
        self._hard_close(up, c)


# --------------------------------------------------------------------------- grade cage (-p)
# The repo's RTLLM grader runs ``SANDBOX_EXEC -p <seatbelt text> iverilog|vvp|verilator ...``
# around the candidate's compile + sim (deny EXT_BENCH_ROOT / home creds, allow ONLY the grade
# dir, no network). On Linux that text is translated to the same bubblewrap cage: every
# hidden root absent, the grade dir(s) the profile allows bound back read-write, no network
# at all (no egress proxy), escape binaries masked, secrets stripped from the env.
GRADE_HIDE = [
    "/home",
    "/root",
    "/srv",
    "/mnt",
    "/media",
    "/opt/pdrl-secrets",
    "/var/log",
    "/var/lib/cloud",
    "/var/lib/google",
    "/var/lib/docker",
    "/var/backups",
    "/var/mail",
    "/var/spool",
    "/run",
    "/snap",
    "/tmp",
    "/var/tmp",
    "/dev/shm",
]
GRADE_MASK = [
    "/usr/bin/sudo",
    "/usr/bin/su",
    "/bin/su",
    "/usr/bin/pkexec",
    "/usr/bin/ssh",
    "/usr/bin/scp",
    "/usr/bin/sftp",
    "/usr/bin/at",
    "/usr/bin/crontab",
    "/usr/bin/screen",
    "/usr/bin/tmux",
    "/usr/bin/systemd-run",
    "/usr/bin/nsenter",
    "/usr/bin/unshare",
    "/usr/bin/bwrap",
    "/usr/bin/docker",
    "/usr/bin/gcloud",
    "/usr/bin/gsutil",
    "/snap/bin/gcloud",
    "/usr/bin/newuidmap",
    "/usr/bin/newgidmap",
    "/usr/bin/setpriv",
    "/usr/bin/chroot",
    "/usr/sbin/chroot",
]
_SBPL_RW = re.compile(
    r'\(allow file-read\* file-write\*\s+\(subpath\s+"((?:[^"\\]|\\.)*)"\)\)'
)


def grade_profile_from_sbpl(
    sbpl: str, exists=os.path.exists, isdir=os.path.isdir
) -> dict:
    """Pure (given exists/isdir): bubblewrap profile for a seatbelt grade-cage text.
    Raises ValueError unless it allows at least one existing absolute rw subpath, and none is '/'."""
    rw = [m.replace('\\"', '"').replace("\\\\", "\\") for m in _SBPL_RW.findall(sbpl)]
    if not rw:
        raise ValueError(
            "grade cage: no (allow file-read* file-write* (subpath ...)) rule"
        )
    for p in rw:
        if not p.startswith("/") or os.path.realpath(p) == "/" or not exists(p):
            raise ValueError(f"grade cage: bad rw subpath {p!r}")
    if "(deny network*)" not in sbpl:
        raise ValueError("grade cage: profile does not deny the network")
    hide = [d for d in GRADE_HIDE if isdir(d)]
    listing = set(d for d in hide if d not in PRIVATE_TMP)
    for b in rw:
        cur = os.path.dirname(b)
        while cur and cur != "/":
            if (
                any(cur == h or cur.startswith(h + "/") for h in hide)
                and cur not in PRIVATE_TMP
                and cur not in rw
            ):
                listing.add(cur)
            cur = os.path.dirname(cur)
    return {
        "version": 2,
        "mechanism": "grade-cage(-p) bubblewrap, no network",
        "hide_dirs": hide,
        "hide_files": [],
        "ro_binds": [],
        "rw_binds": rw,
        "redeny_dirs": [],
        "mask_exec": [p for p in GRADE_MASK if exists(p)],
        "listing_denied": sorted(listing, key=lambda x: (x.count("/"), x)),
        "setenv": {"HOME": rw[0]},
    }


def grade_env(profile: dict, host_env: dict) -> dict:
    env = {k: v for k, v in host_env.items() if not secret_like(k)}
    env.update(profile.get("setenv") or {})
    return env


def main_grade(argv: list[str]) -> int:
    try:
        profile = grade_profile_from_sbpl(argv[2])
    except ValueError as exc:
        sys.stderr.write(f"cage_exec.py -p: {exc}\n")
        return 70
    cmd = argv[3:]
    b = bwrap_argv(profile, None, os.getcwd(), cmd)
    p = subprocess.Popen(b, env=grade_env(profile, dict(os.environ)))

    def fw(sig, _f):
        try:
            p.send_signal(sig)
        except ProcessLookupError:
            pass

    for s_ in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP):
        signal.signal(s_, fw)
    rc = p.wait()
    return rc if rc >= 0 else 128 - rc


def main(argv: list[str]) -> int:
    if len(argv) >= 4 and argv[1] == "-p":
        return main_grade(argv)
    if len(argv) < 4 or argv[1] != "-f":
        sys.stderr.write(
            "usage: cage_exec.py -f <profile.json> argv... | -p <seatbelt grade profile> argv...\n"
        )
        return 64
    with open(argv[2]) as f:
        profile = json.load(f)
    cmd = argv[3:]
    host_env = dict(os.environ)
    eg = None
    sock = None
    if profile.get("egress"):
        eg = Egress(profile, host_env)
        sock = eg.start(profile["egress"]["sock_dir"])
    b = bwrap_argv(profile, sock, os.getcwd(), cmd)
    p = subprocess.Popen(b, env=cage_env(profile, host_env))

    def fw(sig, _f):
        try:
            p.send_signal(sig)
        except ProcessLookupError:
            pass

    for s in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP):
        signal.signal(s, fw)
    rc = p.wait()
    if eg:
        eg.stop()
    return rc if rc >= 0 else 128 - rc


if __name__ == "__main__":
    sys.exit(main(sys.argv))
