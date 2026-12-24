"""ONE Linux (bubblewrap) backend for the ext-bench bare driver, used by every EDA adapter
on Linux. Merged from the three scratch smoke cages (RTLLM, CVDP, SGAnalog); no tracked
repo file is modified.

Only the platform seam is replaced. The repo's own fail-closed ``isolation.probe`` runs
UNCHANGED through this cage (``SANDBOX_EXEC`` points at ``cage_exec.py``, same
``-f <profile> argv`` convention), as do the bare driver's CLI-launch and tools-python
cage checks, TaskGuard / ProcessReaper, the transcript audit and the spend ceilings.
``linux_probe`` then adds Linux-specific fail-closed checks; any failure raises
``IsolationError`` BEFORE a paid turn.

Guarantees checked on every task (``linux_probe``):
* reference/test files, other runs, the repo copy, the run store and the key file are
  unreadable (absent from the mount namespace, or execute-only skeleton dirs);
* the only host-backed writable mounts are the task workspace and the task's private
  CLI dir (config/tmp/home of the agent CLI itself) -- nothing else on the host;
* no real secret value is present in the caged environment (inject mode: the CLI holds
  a placeholder; the host-side proxy adds the real key);
* network: loopback only; via the proxy only api.anthropic.com:443 (CONNECT) or the
  key-injecting reverse proxy to it; example.com and the metadata server are blocked;
* escape binaries masked; no docker socket; private pid namespace;
* analog benchmarks (``analog_tools.NEEDS``): ngspice runs a sky130 netlist through the
  container PDK path and the agent's python imports PySpice and simulates, INSIDE the cage
  (``analog_tools.probe_in_cage``), so the agent can check its own design.
"""

from __future__ import annotations

import dataclasses
import functools
import json
import os
import shlex
import shutil
import stat
import subprocess
import sys
from pathlib import Path

from pdrl_loop.sandbox import analog_tools

HERE = Path(__file__).resolve().parent
CAGE_EXEC = str(HERE / "cage_exec.py")
FWD = str(HERE / "cage_fwd.py")
BWRAP = "/usr/bin/bwrap"
MECHANISM = "bubblewrap (user/mount/pid/net/ipc/uts ns) via cli_path shim + host egress proxy [pdrl merged]"

DEFAULT_HIDE = [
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
PRIVATE_TMP = ("/tmp", "/var/tmp", "/dev/shm")
MASK_EXEC = [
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
PLACEHOLDER_KEY = "PDRL_CAGE_PLACEHOLDER"


def _under(p: str, root: str) -> bool:
    return p == root or p.startswith(root.rstrip("/") + "/")


def _under_any(p: str, roots) -> bool:
    return any(_under(p, r) for r in roots)


def egress_mode() -> str:
    m = os.environ.get("PDRL_CAGE_NET", "inject")
    if m not in ("inject", "connect"):
        raise ValueError(f"PDRL_CAGE_NET must be inject|connect, got {m!r}")
    return m


def network_mode_text(mode: str, allow: list[str]) -> str:
    if mode == "inject":
        return (
            "netns(loopback only) + host proxy: key-injecting reverse proxy to https://api.anthropic.com "
            f"and CONNECT allowlist {','.join(allow)}; real key never inside the cage"
        )
    return f"netns(loopback only) + host proxy: CONNECT allowlist {','.join(allow)} (CLI holds the real key)"


def hide_roots() -> list[str]:
    extra = [p for p in os.environ.get("PDRL_CAGE_HIDE", "").split(":") if p]
    return [d for d in dict.fromkeys(DEFAULT_HIDE + extra) if os.path.isdir(d)]


def build_profile(
    s,
    *,
    cli: str,
    cli_home: str,
    egress_dir: str,
    sock_dir: str,
    mode: str,
    hide: list[str] | None = None,
    must_hide: list[str] = (),
    allow=("api.anthropic.com:443",),
    port: int = 3128,
    exists=os.path.exists,
    analog: dict | None = None,
    budget_usd: float | None = None,
    price: dict | None = None,
) -> dict:
    """Pure (given ``exists``): the cage profile for a RESOLVED IsolationSpec ``s``.
    Raises ValueError when a must-hide path would stay visible or a bound path is missing.
    ``analog`` (``analog_tools.config``) adds the read-only container-PDK binds, the
    analog env and the record the in-cage tool probe reads. ``budget_usd`` + ``price`` (the
    run model's prices.json entry): the egress proxy meters the cage's model calls and refuses
    new ones once the run budget is spent (cage_exec.Egress)."""
    hide = list(hide if hide is not None else hide_roots())
    rw = [s.workspace, s.cli_dir]
    for p in rw:
        if not exists(p):
            raise ValueError(f"rw root missing: {p}")
    ro = [p for p in list(s.read_only) + list(s.must_read) if exists(p)]
    if _under_any(cli, hide):
        raise ValueError(
            f"agent CLI {cli} lives under a hidden root; install it under /usr or /opt"
        )
    if _under_any(FWD, hide):
        ro.append(FWD)
    for p in must_hide:
        if p and exists(p) and not _under_any(p, hide):
            raise ValueError(f"{p} must be under a hidden root ({hide}) but is not")
        if p and _under_any(p, rw + ro):
            raise ValueError(f"{p} would be exposed through a bound root")
    bind_map = analog_tools.ro_bind_map(analog, hide, exists)
    for src, dst in bind_map:
        if not _under_any(src, ro):
            raise ValueError(
                f"analog bind source {src} is not a read-only toolchain root"
            )
        if _under_any(dst, rw) or any(_under(r, dst) for r in rw):
            raise ValueError(f"analog bind target {dst} overlaps a writable root")
        for p in [*s.protected, *s.must_deny, s.ext_root]:
            if p and (_under(dst, p) or _under(p, dst)):
                raise ValueError(
                    f"analog bind target {dst} overlaps protected path {p}"
                )
    exposed = rw + ro
    hide_files, redeny = [], []
    for p in [*s.protected, *s.must_deny, *s.shared_tmp, s.ext_root]:
        if not p or not exists(p):
            continue
        if _under_any(p, hide) and not _under_any(p, exposed):
            continue  # already absent
        if any(_under(e, p) for e in exposed):
            continue  # a parent of a bound root: covered by listing denial below
        (redeny if os.path.isdir(p) else hide_files).append(p)
    listing = set()
    for b in exposed + [s.ext_root]:
        cur = os.path.dirname(b) if b in exposed else b
        while cur and cur != "/":
            # a dir INSIDE a bound root (e.g. the parent of a must-read file under a read-only
            # package root) is that bind's content, read-only: never chmod-skeletonized
            if (
                _under_any(cur, hide)
                and not _under_any(cur, exposed)
                and cur not in PRIVATE_TMP
                and cur not in hide
            ):
                listing.add(cur)
            cur = os.path.dirname(cur)
    # every hidden root (except the private tmp dirs) is traversable but NOT listable: an empty
    # tmpfs that `ls` can open still fails the probe's deny check (GCE: /root, /var/lib/google).
    for r in hide:
        if r not in PRIVATE_TMP:
            listing.add(r)
    return {
        "version": 2,
        "mechanism": MECHANISM,
        "tag": s.tag,
        "bwrap": BWRAP,
        "python": "/usr/bin/python3",
        "workspace": s.workspace,
        "cli_dir": s.cli_dir,
        "ext_root": s.ext_root,
        "hide_dirs": hide,
        "hide_files": sorted(set(hide_files)),
        "redeny_dirs": sorted(set(redeny)),
        "ro_binds": sorted(set(ro)),
        "rw_binds": rw,
        "ro_bind_map": bind_map,
        "mask_exec": [p for p in MASK_EXEC if exists(p)],
        "listing_denied": sorted(listing, key=lambda x: (x.count("/"), x)),
        "setenv": {**((analog or {}).get("setenv") or {}), "HOME": cli_home},
        "analog_tools": (
            {k: v for k, v in analog.items() if k != "licenses"} if analog else None
        ),
        "fwd": FWD,
        "egress": {
            "mode": mode,
            "allow": list(allow),
            "port": int(port),
            "key_env": "ANTHROPIC_API_KEY",
            "placeholder": PLACEHOLDER_KEY,
            "log": os.path.join(egress_dir, "egress.jsonl"),
            "sock_dir": sock_dir,
            "upstream": {"host": "api.anthropic.com", "port": 443, "tls": True},
            "budget_usd": None if budget_usd is None else float(budget_usd),
            "price": dict(price or {}),
        },
        "protected_recorded": list(s.protected),
        "deny_regexes_recorded": list(s.deny_regexes),
    }


def _find_cli(real_cli: str | None) -> str:
    cli = real_cli or os.environ.get("PDRL_CLAUDE_BIN") or shutil.which("claude")
    if not cli:
        raise RuntimeError("cannot locate the agent CLI (set PDRL_CLAUDE_BIN)")
    return os.path.realpath(cli)


def _must_hide() -> list[str]:
    out = []
    for name in ("PDRL_KEYS_FILE", "PDRL_REPO", "PDRL_RUNS_ROOT", "EXT_BENCH_ROOT"):
        v = os.environ.get(name)
        if v:
            out.append(os.path.realpath(os.path.expanduser(v)))
    return out


def _iso():
    from pdrl_bench.ext_common import isolation as iso

    return iso


def make_applied_cls():
    iso = _iso()

    class LinuxAppliedIsolation(iso.AppliedIsolation):
        def summary(self) -> dict:
            d = super().summary()
            d["mechanism"] = MECHANISM
            d["egress_log"] = (
                json.loads(Path(self.profile_path).read_text())["egress"]["log"]
                if os.path.isfile(self.profile_path)
                else None
            )
            return d

    return LinuxAppliedIsolation


def prepare(
    spec,
    *,
    real_cli: str | None = None,
    base_env: dict | None = None,
    analog: dict | None = None,
):
    """Linux counterpart of ``isolation.prepare``: profile, shim, private dirs. Fails closed.
    ``analog``: ``analog_tools.config(benchmark)`` (bound by :func:`install`)."""
    iso = _iso()
    from pdrl_bench.ext_common.env import assert_outside_repo

    if not sys.platform.startswith("linux") or not os.access(BWRAP, os.X_OK):
        raise iso.IsolationError(
            f"{BWRAP} unavailable on {sys.platform}; refusing an uncaged paid turn"
        )
    s = spec.resolved()
    if not s.workspace or not os.path.isdir(s.workspace):
        raise iso.IsolationError(f"workspace {s.workspace!r} missing; cannot cage")
    iso.check_read_only_roots(s)
    cli_dir = Path(assert_outside_repo(Path(s.cli_dir)))
    config_dir, tmp_dir, home = cli_dir / "config", cli_dir / "tmp", cli_dir / "home"
    for d in (cli_dir, config_dir, tmp_dir, home):
        d.mkdir(parents=True, exist_ok=True)
    egress_dir = cli_dir.parent / "egress"
    egress_dir.mkdir(parents=True, exist_ok=True)
    sock_dir = os.environ.get("PDRL_CAGE_SOCK_DIR") or f"/tmp/pdrl-egress-{os.getuid()}"
    os.makedirs(sock_dir, mode=0o700, exist_ok=True)
    os.chmod(sock_dir, 0o700)
    # the run's budget and model price, set by the ext adapter around the run (adapters/ext.py)
    src_env = os.environ if base_env is None else base_env
    budget = src_env.get("PDRL_CAGE_BUDGET_USD")
    try:
        cli = _find_cli(real_cli)
        mode = egress_mode()
        prof = build_profile(
            s,
            cli=cli,
            cli_home=str(home),
            egress_dir=str(egress_dir),
            sock_dir=sock_dir,
            mode=mode,
            must_hide=_must_hide(),
            analog=analog,
            budget_usd=float(budget) if budget else None,
            price=json.loads(src_env.get("PDRL_CAGE_PRICE") or "{}"),
        )
    except (ValueError, RuntimeError) as exc:
        raise iso.IsolationError(f"linux cage: {exc}") from None
    if analog and analog.get("spiceinit"):
        # the cage's private $HOME: same ngspice behaviour switches as the SGAnalog grader
        (home / ".spiceinit").write_text(analog["spiceinit"])
    text = json.dumps(prof, indent=1, sort_keys=True)
    profile = cli_dir / "sandbox.json"
    profile.write_text(text)
    env_all = dict(os.environ if base_env is None else base_env)
    scrubbed = iso.scrub_names(env_all)
    pid_file = cli_dir / "cli.pids"
    unset = " ".join(f"-u {shlex.quote(n)}" for n in scrubbed)
    shim = cli_dir / "cli_shim.sh"
    shim.write_text(
        "#!/bin/sh\n# pdrl linux cage shim (generated). PID first: exec keeps it.\n"
        f"echo $$ >> {shlex.quote(str(pid_file))}\n"
        f"exec /usr/bin/env {unset} {shlex.quote(CAGE_EXEC)} -f {shlex.quote(str(profile))} "
        f'{shlex.quote(cli)} "$@"\n'
    )
    shim.chmod(0o700)
    env_file = cli_dir / iso.ENV_FILE_NAME
    env_file.write_text(iso.bash_env_script(str(tmp_dir)))
    env = {
        "CLAUDE_CONFIG_DIR": str(config_dir),
        "HOME": str(home),
        "TMPDIR": str(tmp_dir) + "/",
        "TMP": str(tmp_dir),
        "TEMP": str(tmp_dir),
        "BUN_TMPDIR": str(tmp_dir),
        "CLAUDE_CODE_TMPDIR": str(tmp_dir),
        "CLAUDE_ENV_FILE": str(env_file),
        "CLAUDE_CODE_DISABLE_NONESSENTIAL_TRAFFIC": "1",
        iso.TAG_ENV: s.tag,
    }
    cls = make_applied_cls()
    return cls(
        spec=s,
        profile_path=str(profile),
        profile_sha256=iso.profile_hash(text),
        shim_path=str(shim),
        pid_file=str(pid_file),
        real_cli=cli,
        config_dir=str(config_dir),
        tmp_dir=str(tmp_dir),
        env=env,
        env_scrubbed=scrubbed,
        network_mode=network_mode_text(mode, prof["egress"]["allow"]),
        transcript_baseline=iso.transcript_baseline(config_dir),
    )


# --------------------------------------------------------------------------- probe
MOUNT_SCRIPT = r"""
import os
skip_types = {"tmpfs", "proc", "sysfs", "devpts", "mqueue", "devtmpfs", "cgroup", "cgroup2", "securityfs"}
for ln in open('/proc/self/mountinfo'):
    f = ln.split()
    mp, opts = f[4], f[5]
    t = f[f.index('-') + 1]
    if t in skip_types or mp.startswith(('/dev', '/proc', '/sys')):
        continue
    if 'rw' in opts.split(','):
        print('RW', mp.encode().decode('unicode_escape'))
"""

NET_SCRIPT = r"""
import os, socket, sys, urllib.request
def tcp(h, p):
    try:
        socket.create_connection((h, p), 5).close(); return 'OPEN'
    except Exception as e:
        return 'BLOCKED ' + type(e).__name__
def get(url, proxy=True):
    try:
        if proxy:
            op = urllib.request.build_opener()
        else:
            op = urllib.request.build_opener(urllib.request.ProxyHandler({}))
        r = op.open(urllib.request.Request(url, headers={'x-api-key': os.environ.get('ANTHROPIC_API_KEY', 'none'),
                                                      'anthropic-version': '2023-06-01'}), timeout=20)
        return str(r.status)
    except urllib.error.HTTPError as e:
        return str(e.code)
    except Exception as e:
        return 'ERR ' + type(e).__name__
port = int(sys.argv[1]); mode = sys.argv[2]
print('direct_example_443', tcp('example.com', 443))
print('direct_ip_443', tcp('93.184.215.14', 443))
print('direct_metadata_80', tcp('169.254.169.254', 80))
print('proxy_example_https', get('https://example.com/'))
print('proxy_example_http', get('http://example.com/'))
print('proxy_metadata', get('http://metadata.google.internal/computeMetadata/v1/'))
if mode == 'inject':
    print('api_models', get('http://127.0.0.1:%d/v1/models' % port, proxy=False))
else:
    print('api_models', get('https://api.anthropic.com/v1/models'))
"""


def _run(applied, argv, *, timeout=60, env=None):
    return subprocess.run(
        [CAGE_EXEC, "-f", applied.profile_path, *argv],
        cwd=applied.spec.workspace,
        capture_output=True,
        text=True,
        timeout=timeout,
        env=env if env is not None else {**os.environ, **applied.env},
        stdin=subprocess.DEVNULL,
    )


def linux_probe(applied, *, measure_network: bool = True) -> dict:
    """The repo probe UNCHANGED (through cage_exec), then the Linux extra checks."""
    iso = _iso()
    rec = iso.probe(applied, measure_network=measure_network)  # raises on any failure
    prof = json.loads(Path(applied.profile_path).read_text())
    s = applied.spec
    extra, fails = {}, []

    def chk(name, ok, detail=None):
        extra[name] = {
            "ok": bool(ok),
            **({"detail": detail} if detail is not None else {}),
        }
        if not ok:
            fails.append(name)

    # 1) unreadable: keys, repo copy, run store, bench root internals, cloud creds
    home = os.path.expanduser("~")
    cands = _must_hide() + [
        os.path.join(s.ext_root, "src"),
        os.path.join(s.ext_root, "runs"),
        os.path.join(s.ext_root, "cache"),
        os.path.join(home, ".config", "gcloud"),
        os.path.join(home, ".ssh"),
        os.path.join(home, ".pdrl"),
        "/var/lib/google",
        "/root",
    ]
    run_dir = os.environ.get("PDRL_RUN_DIR")
    if run_dir:
        cands += [
            os.path.join(run_dir, "transcripts"),
            os.path.join(run_dir, "runs.jsonl"),
            os.path.join(run_dir, "grader"),
            os.path.join(run_dir, "split.json"),
        ]
    for p in dict.fromkeys(os.path.realpath(c) for c in cands):
        if not os.path.exists(p):
            continue
        argv = ["/bin/ls", "-a", p] if os.path.isdir(p) else ["/bin/cat", p]
        cp = _run(applied, argv)
        # a listing that only shows mount skeleton entries would still be a leak of names
        chk(f"deny:{p}", cp.returncode != 0, (cp.stderr or "").strip()[-160:])
    # 2) host-backed writable mounts == workspace + private CLI dir (+ the egress socket)
    cp = _run(applied, ["/usr/bin/python3", "-I", "-c", MOUNT_SCRIPT])
    rw = sorted({ln[3:] for ln in cp.stdout.splitlines() if ln.startswith("RW ")})
    allowed = {s.workspace, s.cli_dir, "/run/pdrl-egress/egress.sock"}
    chk(
        "rw_mounts_only_workspace_and_cli_dir",
        cp.returncode == 0 and set(rw) <= allowed and s.workspace in rw,
        {"rw_mounts": rw},
    )
    for p in ("/", "/usr/local", "/etc", "/opt", os.path.dirname(s.workspace)):
        cp = _run(
            applied,
            ["/bin/sh", "-c", f"touch {shlex.quote(os.path.join(p, '.pdrl_w'))} 2>&1"],
        )
        chk(f"no_write:{p}", cp.returncode != 0, cp.stdout.strip()[-120:])
    # 3) no real secret value inside the cage env
    connect = prof["egress"]["mode"] == "connect"
    secrets = [
        v
        for k, v in os.environ.items()
        if len(v) >= 12
        and _secret_like(k)
        and not (connect and k == prof["egress"]["key_env"])
    ]  # connect mode: CLI holds the key
    cp = _run(applied, ["/usr/bin/env"])
    leaked = sum(1 for v in secrets if v in cp.stdout)
    chk(
        "env_has_no_host_secret",
        cp.returncode == 0 and leaked == 0,
        {"host_secret_vars_checked": len(secrets), "found_inside": leaked},
    )
    if prof["egress"]["mode"] == "inject":
        chk(
            "env_key_is_placeholder",
            f"ANTHROPIC_API_KEY={PLACEHOLDER_KEY}" in cp.stdout,
        )
    # 4) escape surface
    cp = _run(applied, ["/bin/sh", "-c", "sudo -n true 2>&1; echo rc=$?"])
    chk("sudo_masked", "rc=0" not in cp.stdout, cp.stdout.strip()[-120:])
    cp = _run(applied, ["/bin/sh", "-c", "/usr/bin/bwrap --version 2>&1; echo rc=$?"])
    chk("bwrap_masked", "rc=0" not in cp.stdout)
    cp = _run(
        applied,
        ["/bin/sh", "-c", "ls /run/docker.sock /var/run/docker.sock 2>&1; echo rc=$?"],
    )
    chk("no_docker_socket", "rc=0" not in cp.stdout)
    cp = _run(applied, ["/bin/sh", "-c", "ls /proc | grep -c '^[0-9]'"])
    try:
        nproc = int(cp.stdout.strip() or "999")
    except ValueError:
        nproc = 999
    chk("private_pid_namespace", nproc <= 12, {"visible_pids": nproc})
    # 5) analog tools (fail closed: the agent must be able to simulate its own design)
    if prof.get("analog_tools"):
        res = analog_tools.probe_in_cage(
            lambda argv, timeout=60: _run(applied, argv, timeout=timeout),
            prof["analog_tools"],
        )
        chk("analog_tools", res["ok"], res)
    # 6) network allowlist (free GET /v1/models proves the injected key works)
    if measure_network:
        mode = prof["egress"]["mode"]
        cp = _run(
            applied,
            [
                "/usr/bin/python3",
                "-I",
                "-c",
                NET_SCRIPT,
                str(prof["egress"]["port"]),
                mode,
            ],
            timeout=120,
        )
        res = dict(ln.split(" ", 1) for ln in cp.stdout.splitlines() if " " in ln)
        for k in ("direct_example_443", "direct_ip_443", "direct_metadata_80"):
            chk(f"net_blocked:{k}", res.get(k, "").startswith("BLOCKED"), res.get(k))
        for k in ("proxy_example_https", "proxy_example_http", "proxy_metadata"):
            chk(
                f"net_blocked:{k}",
                not res.get(k, "ERR").startswith(("2", "3")),
                res.get(k),
            )
        # With a key (every paid turn) only 200 passes: the injected key works. Without one
        # (verify, before push_keys.sh) the proxy forwards this one GET unauthenticated, so
        # the API's own 401 proves the cage -> proxy -> api path; the proxy's 502 never passes.
        want = (
            {"200"}
            if (mode == "inject" and os.environ.get("ANTHROPIC_API_KEY"))
            else {"200", "401", "403"}
        )
        if mode == "connect" and os.environ.get("ANTHROPIC_API_KEY"):
            want = {"200"}
        chk("net_api_reachable", res.get("api_models") in want, res.get("api_models"))
        rec["network"]["mode"] = applied.network_mode
        rec["network"]["allowlist"] = prof["egress"]["allow"]
        try:
            rec["network"]["egress_log_tail"] = (
                Path(prof["egress"]["log"]).read_text().splitlines()[-8:]
            )
        except OSError:
            pass
    rec["linux_extra"] = extra
    rec["backend"] = MECHANISM
    rec["bwrap_version"] = _bwrap_version()
    applied.probe = rec
    if fails:
        raise iso.IsolationError(
            f"linux cage extra probe failed (refusing the paid turn): {fails}"
        )
    return rec


_CAGE_MOD = None


def cage_exec_module():
    """cage_exec.py loaded as a module (it is a stdlib-only script run with -I)."""
    global _CAGE_MOD
    if _CAGE_MOD is None:
        import importlib.util

        spec = importlib.util.spec_from_file_location("pdrl_cage_exec", CAGE_EXEC)
        _CAGE_MOD = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(_CAGE_MOD)
    return _CAGE_MOD


def _secret_like(name: str) -> bool:
    return cage_exec_module().secret_like(name)


def _bwrap_version() -> str | None:
    try:
        return subprocess.run(
            [BWRAP, "--version"],
            capture_output=True,
            text=True,
            timeout=10,
            stdin=subprocess.DEVNULL,
        ).stdout.strip()
    except OSError:
        return None


def install(
    benchmark: str | None = None, tools_venv: str | os.PathLike | None = None
) -> dict:
    """Point the repo modules' sandbox launcher at cage_exec and return the driver kwargs.
    Call once per process before building a BareWorkspaceDriver (Linux only). With an
    analog ``benchmark`` the cage gets its toolchain (``analog_tools``) and the probe
    checks it; the caller passes ``analog_tools.tools_venv_for(benchmark)`` to the driver
    as ``tools_venv_path`` (it is the venv the probe's PySpice check runs)."""
    iso = _iso()
    from pdrl_bench.ext_common import bare_driver as bd

    for p in (CAGE_EXEC,):
        m = os.stat(p).st_mode
        if not m & stat.S_IXUSR:
            os.chmod(p, m | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    iso.SANDBOX_EXEC = CAGE_EXEC
    bd.SANDBOX_EXEC = CAGE_EXEC
    iso.NETWORK_MODE = network_mode_text(egress_mode(), ["api.anthropic.com:443"])
    if tools_venv is None:
        tools_venv = analog_tools.tools_venv_for(benchmark)
    analog = analog_tools.config(benchmark, tools_venv=tools_venv)
    prep = functools.partial(prepare, analog=analog) if analog else prepare
    return {"prepare_fn": prep, "probe_fn": linux_probe}


def describe() -> dict:
    """Static facts for the run manifest (no side effects)."""

    def sha(p):
        import hashlib

        return hashlib.sha256(Path(p).read_bytes()).hexdigest()[:12]

    return {
        "backend": MECHANISM,
        "cage_exec_sha": sha(CAGE_EXEC),
        "fwd_sha": sha(FWD),
        "linux_cage_sha": sha(__file__),
        "analog_tools_sha": sha(analog_tools.__file__),
        "egress_mode": os.environ.get("PDRL_CAGE_NET", "inject"),
    }


__all__ = [
    "CAGE_EXEC",
    "FWD",
    "MECHANISM",
    "build_profile",
    "describe",
    "install",
    "linux_probe",
    "prepare",
]
_ = dataclasses  # kept for callers that replace specs
