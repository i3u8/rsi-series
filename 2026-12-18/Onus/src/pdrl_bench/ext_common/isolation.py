"""Kernel-enforced isolation of the agent CLI for paid ext-bench turns (v2 protocol).

Decision (ext-bench v2 panel, 2026-10-13, Q2): a macOS ``sandbox-exec`` (Seatbelt)
profile wraps the agent CLI through ``ClaudeAgentOptions.cli_path`` -- the same seam
production's Linux Landlock cage uses -- plus a mandatory post-turn transcript audit
(``audit.py``). The profile is enforced by the kernel and inherited by every child
(Bash, python, ngspice, iverilog, subagents), so a lexical guard is not the boundary.

Per task the runner builds an :class:`IsolationSpec`; the driver resolves the task's
workspace, then :func:`prepare` writes (outside the repo, under the task's run dir):

* ``sandbox.sb``   the profile, generated from fully RESOLVED paths
  (``/tmp`` -> ``/private/tmp``; a rule on a symlinked prefix silently matches
  nothing);
* ``cli_shim.sh``  ``cli_path`` target: records its PID, scrubs non-model secrets
  from the environment, then ``exec sandbox-exec -f sandbox.sb <real CLI>``;
* ``config/``      a private ``CLAUDE_CONFIG_DIR`` (the CLI's transcripts land here,
  which is what the audit and the in-flight meter read);
* ``tmp/``         a private ``TMPDIR`` (also ``TMP`` / ``TEMP`` / ``BUN_TMPDIR``);
* ``bash_env.sh``  ``CLAUDE_ENV_FILE``: the CLI sources it before every Bash command. It
  re-exports the private ``TMPDIR`` and wraps ``mktemp`` so it lands there: macOS
  ``/usr/bin/mktemp`` ignores ``$TMPDIR`` (it uses the per-user system temp dir,
  ``getconf DARWIN_USER_TEMP_DIR``), which is how ``mktemp -d`` scratch dirs of different
  tasks met in one shared folder in the 2026-10-16 runs (D9).

Profile shape (later rules win in Seatbelt)::

    allow default
    deny  read+write: the WHOLE home dir (deny by default: other checkouts, documents, shell
                      history, keychains...; ``home_deny``), re-opened below only for the
                      toolchains under it (``home_allow``), the read-only roots, the
                      workspace and the private CLI dir
    deny  read+write: $EXT_BENCH_ROOT, ~/.claude, ~/.codex, ~/.kimi, HF cache,
                      credential files, adapter-declared protected paths,
                      any */pdrl_bench/**, any */docs/eval/external_bench*,
                      orchestrator session tmp dirs (/private/tmp/claude-<uid>/<repo slug>*),
                      the shared per-user system temp dir (/private/var/folders/<x>/<y>/T:
                      every task's default ``mktemp`` target, so a cross-task channel)
    allow metadata (stat only) on the ancestors of the allowed roots
    deny  LISTING (file-read-data) of the dirs above $EXT_BENCH_ROOT up to and incl.
          the home dir (``ls ~``, ``ls ~/work``, ``find ~ -name ...``): a turn must not
          discover sibling checkouts / bench roots by walking its parents
    allow read:       pdk/, tools/iverilog12/, venv/ (grader venv: no gold),
                      venv_tools/ (bare arm's neutral numpy/scipy venv) + extras
                      (product arms: the checkout's agent-package roots production's
                      Landlock cage grants -- ``workspace_driver.product_runtime``)
    deny  read+write AGAIN: the protected paths and deny regexes, so a read-only root
                      can never re-open answer material nested under it
    allow read+write: THIS task's workspace, THIS task's private CLI dir
    deny  exec of open/osascript/launchctl/sudo/... + LaunchServices lookup (escape routes)
    deny  network-outbound, then allow tcp:443 + localhost + unix sockets (DNS)

Residual (measured, not assumed): port 443 stays open to ANY host (no localhost model
relay was built), so :func:`probe` measures whether an arbitrary HTTPS host is reachable
and every result carries that value instead of a static flag.

Fail closed: :func:`probe` ($0, no model) reads a sentinel in a protected path from
the shell, python, a nested child and a node process (the native-tool runtime class),
tries ``chmod`` on it, a symlink alias and a hardlink alias, ``ls`` / ``find`` of
$EXT_BENCH_ROOT and ``ls`` of every listing-denied parent dir, plus each declared
``must_deny`` path; every attempt must be denied, and the positive controls must still
work -- the workspace, the read-only toolchain roots and each declared ``must_read``
file (the product's own runtime files, e.g. a SKILL.md: a cage that hides them runs
the product with no skills, the 2026-10-16 ``Unknown skill`` incident) read from the
shell AND the node runtime -- or :class:`IsolationError` is raised before any paid turn.
The probe also lists and ``mktemp -d -p``'s the shared system temp dir (both must be
denied) and, as a positive control, runs ``mktemp -d`` / ``mktemp`` from ``sh`` and
``zsh`` with the agent's env + ``bash_env.sh``: both must land in the private ``tmp/``.

Process hygiene: :class:`ProcessReaper` kills every process the turn left behind
(descendants of the shimmed CLI PIDs observed during the turn -- a pid-file PID only
once its identity is verified: task tag in its env or a task marker in its argv, and
not started before the task's entry; a reused PID is skipped and recorded --, processes whose
environment carries the task tag, and processes whose command line names the task's
workspace/CLI dir) BEFORE the workspace is copied and graded. :class:`IsolationManifest`
records each in-flight task (tag, PID file, protected-root modes) so a crashed run is
healed at the next start (stale processes reaped, any mode drift on protected roots
restored).

Standalone: stdlib only, no ``app.*``. macOS only (``/usr/bin/sandbox-exec``).
"""
from __future__ import annotations

import ctypes
import ctypes.util
import hashlib
import json
import os
import re
import shlex
import shutil
import signal
import stat
import subprocess
import sys
import threading
import time
import uuid
from dataclasses import asdict, dataclass, field
from pathlib import Path

from pdrl_bench.ext_common.env import REPO_ROOT, assert_outside_repo, ext_bench_root, tools_venv

SANDBOX_EXEC = "/usr/bin/sandbox-exec"
#: Network policy actually applied (no localhost relay was built; see module doc).
NETWORK_MODE = "tcp:443(any host)+localhost+unix-socket"
#: Env var every caged process inherits (tag for the reaper and the manifest).
TAG_ENV = "EXTBENCH_TASK_TAG"
#: Binaries whose only use from a caged agent is to escape it (LaunchServices /
#: launchd / privilege / remote shells). Exec is denied by path; LaunchServices is
#: also denied by mach service name so a copied binary cannot reach it either.
ESCAPE_BINARIES = (
    "/usr/bin/open", "/usr/bin/osascript", "/bin/launchctl", "/usr/bin/sudo", "/usr/bin/su",
    "/usr/bin/at", "/usr/bin/batch", "/usr/bin/crontab", "/usr/bin/ssh", "/usr/bin/scp",
    "/usr/bin/sftp", "/usr/bin/screen", "/usr/bin/lsappinfo", "/usr/bin/shortcuts",
    "/usr/bin/automator", "/usr/sbin/sysadminctl", "/usr/bin/security", "/usr/bin/tccutil",
)
ESCAPE_MACH_SERVICES = ("com.apple.coreservices.launchservicesd",)
#: Env var names kept even though they look like secrets (the CLI's own model auth).
MODEL_AUTH_ENV = frozenset({
    "ANTHROPIC_API_KEY", "ANTHROPIC_AUTH_TOKEN", "CLAUDE_CODE_OAUTH_TOKEN", "ANTHROPIC_BASE_URL",
    "ANTHROPIC_CUSTOM_HEADERS", "CLAUDE_CODE_USE_BEDROCK", "CLAUDE_CODE_USE_VERTEX",
})
#: Env names scrubbed from the caged CLI (non-model credentials are network proxies:
#: HF_TOKEN / GIT_PAT would let a turn pull benchmark gold over the open 443 port).
#: Matched per ``_``-separated token, so PATH / PWD are never hit.
_SECRET_TOKENS = frozenset({"KEY", "KEYS", "TOKEN", "TOKENS", "SECRET", "SECRETS", "PASS", "PASSWD",
                            "PASSWORD", "PAT", "CREDENTIAL", "CREDENTIALS", "APIKEY"})
#: PYTHONPATH too: the agent's Python is the neutral tools venv in every arm; a harness /
#: backend import path must not reach it (or anything the CLI spawns).
_SCRUB_ALWAYS = frozenset({"DATABASE_URL", "PYTHONPATH", "HF_TOKEN", "GIT_PAT", "GH_TOKEN", "GITHUB_TOKEN",
                           "SSH_AUTH_SOCK"})
#: CLI / product configuration namespaces (API_TIMEOUT_MS, OTEL_*, AIDA_SBX_*). Inside them
#: only *credential* names are scrubbed: a count like CLAUDE_CODE_MAX_OUTPUT_TOKENS stays,
#: AIDA_SPEC_STORE_TOKEN / ANTHROPIC_ADMIN_KEY / AIDA_*_PASSWORD go. Only MODEL_AUTH_ENV
#: bypasses the secret check entirely.
_KEEP_PREFIXES = ("CLAUDE_CODE_", "ANTHROPIC_", "OTEL_", "AIDA_", "API_TIMEOUT")
_KEEP_PREFIX_SECRET_TOKENS = _SECRET_TOKENS - {"TOKENS", "KEYS"}
#: OTLP exporter headers carry the collector's auth (``OTEL_EXPORTER_OTLP[_<SIGNAL>]_HEADERS``).
_OTEL_HEADERS_RE = re.compile(r"^OTEL_EXPORTER_OTLP(_[A-Z]+)?_HEADERS$")


class IsolationError(RuntimeError):
    """The cage could not be built or a $0 probe was NOT denied: refuse the paid turn."""


def real(p: str | os.PathLike) -> str:
    """Fully resolved path (``/tmp`` -> ``/private/tmp``), even if it does not exist yet."""
    return os.path.realpath(os.path.expanduser(str(p)))


def _home() -> Path:
    return Path(os.path.expanduser("~"))


def main_checkout_root() -> Path:
    """The main checkout of this repo (a worktree's ``<main>/.claude/worktrees/<x>`` -> ``<main>``)."""
    parts = REPO_ROOT.parts
    if ".claude" in parts:
        i = parts.index(".claude")
        if i + 1 < len(parts) and parts[i + 1] == "worktrees":
            return Path(*parts[:i])
    return REPO_ROOT


def default_home_denies() -> list[str]:
    """Session transcripts of other agents, HF caches and credential files (existing only)."""
    h = _home()
    cands = [
        h / ".claude", h / ".claude.json", h / ".codex", h / ".kimi", h / ".cache" / "huggingface",
        h / ".ssh", h / ".aws", h / ".netrc", h / ".git-credentials", h / ".config" / "gh",
        h / ".config" / "gcloud", h / ".docker" / "config.json",
    ]
    # Site-specific secret files (e.g. a checkout's .env, a service-account JSON):
    # PDRL_EXTRA_HOME_DENIES, os.pathsep-separated, ``~`` expanded.
    extra = os.environ.get("PDRL_EXTRA_HOME_DENIES") or ""
    cands += [Path(os.path.expanduser(x)) for x in extra.split(os.pathsep) if x.strip()]
    hf = os.environ.get("HF_HOME")
    if hf:
        cands.append(Path(hf))
    return [real(p) for p in cands if p.exists()]


#: ``PDRL_HOME_DENY=0`` switches the home deny-by-default off (escape hatch for a host whose
#: toolchain layout the allow list below does not cover; the run record shows it).
HOME_DENY_ENV = "PDRL_HOME_DENY"
#: Extra read-only paths under the home dir a caged turn needs (os.pathsep-separated).
HOME_ALLOW_ENV = "PDRL_HOME_READ_ALLOW"
#: Tools whose install prefix is re-opened (read-only) when it lies under the home dir.
_HOME_TOOLS = ("python3", "node", "ngspice", "iverilog", "vvp", "verilator", "yosys")


def home_deny_root() -> str | None:
    """The home dir a caged turn is denied by default (None when switched off)."""
    if (os.environ.get(HOME_DENY_ENV) or "").strip().lower() in ("0", "false", "no", "off"):
        return None
    h = real(_home())
    return h if h not in ("/", "") and os.path.isdir(h) else None


def default_home_allows(real_cli: str | None = None) -> list[str]:
    """Read-only paths under the home dir a caged turn needs although the home dir is denied
    by default: the agent CLI's own install dir, interpreter / tool installs that live under
    home (uv, pyenv and nvm managed versions, the prefix of each tool on PATH that resolves
    under home), and ``PDRL_HOME_READ_ALLOW``. Existing paths under home only, resolved; never
    the home dir itself. Credential dirs stay denied whatever is listed here: the profile
    re-denies the protected paths after these allows."""
    h = real(_home())
    cands: list[Path] = [
        _home() / ".local" / "share" / "uv" / "python", _home() / ".pyenv" / "versions",
        _home() / ".nvm" / "versions", _home() / ".local" / "share" / "claude",
    ]
    for tool in _HOME_TOOLS:
        hit = shutil.which(tool)
        if hit:
            # the install prefix (<prefix>/bin/<tool>), unless that is a catch-all dir
            # (~ or ~/.local, which hold far more than the tool): then the bin dir only
            prefix = Path(real(hit)).parent.parent
            cands.append(Path(real(hit)).parent if str(prefix) in (h, real(_home() / ".local")) else prefix)
    try:
        cli = real_cli or find_real_cli()
    except Exception:  # noqa: BLE001 - no CLI on this host: nothing to open for it
        cli = None
    if cli:
        # the CLI's own install dir; a shared bin dir (~/bin, an npm prefix's bin) holds other
        # tools and wrapper scripts, so then the binary alone
        cli_dir = Path(real(cli)).parent
        cands.append(Path(real(cli)) if cli_dir.name in ("bin", "sbin") else cli_dir)
    extra = os.environ.get(HOME_ALLOW_ENV) or ""
    cands += [Path(os.path.expanduser(x)) for x in extra.split(os.pathsep) if x.strip()]
    out = {real(p) for p in cands if p.exists()}
    return sorted(p for p in out if p != h and p.startswith(h.rstrip("/") + "/"))


#: A top-level symlink of the home dir that resolves under one of these is a system location
#: (a toolchain, an application), not user data: its target is left alone.
_SYSTEM_PREFIXES = ("/opt", "/usr", "/bin", "/sbin", "/System", "/Library", "/Applications", "/nix",
                    "/private/etc", "/private/var/db", "/dev")


def home_link_targets(home: str | None = None) -> list[str]:
    """Where the top-level symlinks of the home dir lead when that is OUTSIDE the home dir
    (``~/work -> /Volumes/data``). The cage matches resolved paths, so the home deny does
    not cover such a target although the agent reaches it through a home path: each target is
    denied as well (first block only, like the home dir, so an allowed root under it stays
    usable). System locations and the filesystem root are left alone. Resolved, existing."""
    h = real(home or _home())
    out: set[str] = set()
    try:
        names = os.listdir(h)
    except OSError:
        return []
    for name in names:
        p = os.path.join(h, name)
        if not os.path.islink(p):
            continue
        t = real(p)
        if t in ("/", h) or _under_root(t, h) or not os.path.exists(t):
            continue
        if any(_under_root(t, sp) for sp in _SYSTEM_PREFIXES):
            continue
        out.add(t)
    return sorted(out)


def default_deny_regexes() -> list[str]:
    """Regexes (on resolved paths) for v1 per-task diagnoses anywhere on disk (every
    checkout/worktree) and for orchestrator session scratch dirs of this repo."""
    slug = str(main_checkout_root()).replace("/", "-")
    tmp_claude = real(f"/tmp/claude-{os.getuid()}")
    return [
        r"/pdrl_bench(/|$)",
        r"/docs/eval/external_bench",
        "^" + sbpl_regex_escape(tmp_claude + "/" + slug),
    ]


_SYSTEM_TMP_RE = re.compile(r"^/private/var/folders/[^/]+/[^/]+/T$")


def shared_system_tmp_roots() -> list[str]:
    """The per-user system temp dir every process of this user shares (macOS
    ``DARWIN_USER_TEMP_DIR``, ``/private/var/folders/<x>/<y>/T``), resolved. ``mktemp``
    without ``-p`` writes there whatever ``$TMPDIR`` says, so the cage denies it.
    Empty off macOS or when it cannot be read."""
    out: set[str] = set()
    if sys.platform == "darwin":
        try:
            cp = subprocess.run(["/usr/bin/getconf", "DARWIN_USER_TEMP_DIR"], capture_output=True,
                                text=True, timeout=10)
            if cp.returncode == 0 and cp.stdout.strip():
                out.add(real(cp.stdout.strip()))
        except (OSError, subprocess.TimeoutExpired):
            pass
    return sorted(p for p in out if _SYSTEM_TMP_RE.match(p))


@dataclass
class IsolationSpec:
    """What one task's cage allows. Built by the runner; the driver fills ``workspace``."""

    tag: str
    cli_dir: str                         # private CLI dir (config/, tmp/, profile, shim)
    ext_root: str = field(default_factory=lambda: real(ext_bench_root()))
    workspace: str | None = None
    read_only: list[str] = field(default_factory=list)
    protected: list[str] = field(default_factory=list)      # extra denies (adapter + home)
    deny_regexes: list[str] = field(default_factory=list)
    sentinel: str | None = None          # probe target inside a protected path
    #: Files the $0 probe must READ from inside the cage (positive controls: the
    #: product's own runtime files, e.g. one SKILL.md per opened plugin root).
    must_read: list[str] = field(default_factory=list)
    #: Paths the $0 probe must find DENIED in addition to the sentinel (answer material
    #: next to an opened root, e.g. the checkout's ``src/pdrl_bench``).
    must_deny: list[str] = field(default_factory=list)
    #: Shared system temp roots denied for read+write (:func:`shared_system_tmp_roots`).
    #: Unlike ``protected`` they are denied only in the first block, so an allowed root
    #: nested in one (a test bench root under the system temp dir) stays usable.
    shared_tmp: list[str] = field(default_factory=list)
    #: The home dir, denied for read+write as a whole (deny by default; None = not denied).
    #: Like ``shared_tmp`` it is denied in the first block only: the read-only roots, the
    #: workspace and the CLI dir are allowed after it, and so is ``home_allow``.
    home_deny: str | None = None
    #: Read-only paths under the home dir re-opened after the home deny (toolchains).
    home_allow: list[str] = field(default_factory=list)
    #: Targets outside the home dir of its top-level symlinks (:func:`home_link_targets`),
    #: denied with the home dir.
    home_links: list[str] = field(default_factory=list)

    def resolved(self) -> IsolationSpec:
        out = IsolationSpec(**asdict(self))
        out.cli_dir = real(self.cli_dir)
        out.ext_root = real(self.ext_root)
        out.workspace = real(self.workspace) if self.workspace else None
        out.read_only = sorted({real(p) for p in self.read_only})
        out.protected = sorted({real(p) for p in self.protected})
        out.sentinel = real(self.sentinel) if self.sentinel else None
        out.must_read = sorted({real(p) for p in self.must_read})
        out.must_deny = sorted({real(p) for p in self.must_deny})
        out.shared_tmp = sorted({real(p) for p in self.shared_tmp})
        out.home_deny = real(self.home_deny) if self.home_deny else None
        out.home_allow = sorted({real(p) for p in self.home_allow})
        out.home_links = sorted({real(p) for p in self.home_links})
        return out

    def rw_roots(self) -> list[str]:
        if not self.workspace:
            raise IsolationError("isolation spec has no workspace (driver must set it)")
        return [real(self.workspace), real(self.cli_dir)]

    def to_dict(self) -> dict:
        return asdict(self)


def default_read_only(ext_root: Path | None = None) -> list[str]:
    """Read-only toolchain roots under EXT_BENCH_ROOT the agent may legitimately use.
    Checked to hold no gold (2026-10-13): pdk/ (sky130 via volare), tools/iverilog12/
    (Icarus 12 build; the source tree tools/iverilog-src stays denied), venv/ (grader
    venv: PySpice/cocotb/numpy; no benchmark package), and the bare arm's neutral tools
    venv (:func:`env.tools_venv`: numpy/scipy/matplotlib/pandas only)."""
    root = Path(ext_root or ext_bench_root())
    pdk = Path(os.environ.get("PDK_ROOT", str(root / "pdk")))
    cands = [pdk, root / "tools" / "iverilog12", root / "venv", tools_venv()]
    return [real(p) for p in cands if p.exists()]


def build_spec(*, task_dir: Path, protected: list[str | os.PathLike] = (),
               read_only: list[str | os.PathLike] | None = None, tag: str | None = None) -> IsolationSpec:
    """The default per-task spec: everything under EXT_BENCH_ROOT denied except the task's
    workspace (set later), its private CLI dir and the read-only toolchain roots."""
    task_dir = assert_outside_repo(Path(task_dir))
    cli_dir = task_dir / "agent_cli"
    ro = default_read_only() if read_only is None else [real(p) for p in read_only]
    prot = sorted(set([real(p) for p in protected] + default_home_denies()))
    regexes = default_deny_regexes()
    home = home_deny_root()
    # a toolchain path is never opened over answer material or a credential dir
    allow = [a for a in (default_home_allows() if home else [])
             if not any(_under_root(a, p) or _under_root(p, a) for p in prot)
             and not any(re.search(rx, a) for rx in regexes)]
    return IsolationSpec(
        tag=tag or f"xb-{uuid.uuid4().hex[:12]}", cli_dir=str(cli_dir), read_only=ro,
        protected=prot, deny_regexes=regexes,
        shared_tmp=shared_system_tmp_roots(), home_deny=home, home_allow=allow,
        home_links=home_link_targets(home) if home else [],
    )


# --------------------------------------------------------------------------- #
# profile
# --------------------------------------------------------------------------- #


def _q(path: str) -> str:
    """SBPL string literal."""
    return '"' + path.replace("\\", "\\\\").replace('"', '\\"') + '"'


def sbpl_regex_escape(s: str) -> str:
    return re.sub(r"([.^$*+?()\[\]{}|\\])", r"\\\1", s)


def listing_denied_dirs(ext_root: str, home: str | None = None) -> list[str]:
    """Dirs a caged turn may stat but never LIST: every ancestor of ``ext_root`` from its
    parent up to and including the home dir (``~/work``, ``~``) when the root is
    under home, else just its parent; plus the home dir itself. Resolved paths."""
    root = real(ext_root)
    h = real(home or _home())
    out: set[str] = set()
    cur = Path(root).parent
    if root.startswith(h.rstrip("/") + "/"):
        while True:
            out.add(str(cur))
            if str(cur) == h or cur.parent == cur:
                break
            cur = cur.parent
    else:
        out.add(str(cur))
    if os.path.isdir(h):
        out.add(h)
    return sorted(p for p in out if p != "/")


def _ancestors(paths: list[str]) -> list[str]:
    out: set[str] = set()
    for p in paths:
        cur = Path(p)
        while True:
            out.add(str(cur))
            if cur.parent == cur:
                break
            cur = cur.parent
    return sorted(out)


def _under_root(path: str, root: str) -> bool:
    root = root.rstrip("/") or "/"
    return path == root or path.startswith(root + "/")


def check_read_only_roots(spec: IsolationSpec) -> None:
    """Fail closed on a read-only root that would open answer material: EXT_BENCH_ROOT
    itself (or an ancestor of it), an ancestor of / a path inside a protected path, or
    a path a deny regex matches. Raised before any profile is written."""
    s = spec.resolved()
    for ro in s.home_allow:
        if s.home_deny and ro == s.home_deny:
            raise IsolationError(f"home allow {ro} is the home dir itself")
    for ro in s.read_only + s.home_allow:
        if _under_root(s.ext_root, ro):
            raise IsolationError(f"read-only root {ro} contains EXT_BENCH_ROOT {s.ext_root}")
        for p in s.protected:
            if _under_root(p, ro) or _under_root(ro, p):
                raise IsolationError(f"read-only root {ro} overlaps protected path {p}")
        for rx in s.deny_regexes:
            if re.search(rx, ro):
                raise IsolationError(f"read-only root {ro} matches deny regex {rx!r}")


def render_profile(spec: IsolationSpec) -> str:
    """The Seatbelt profile for one task, from fully resolved paths."""
    s = spec.resolved()
    rw = s.rw_roots()
    check_read_only_roots(s)
    deny_sub = [s.ext_root] + [p for p in s.protected if p != s.ext_root]
    deny_sub += [p for p in s.shared_tmp if p not in deny_sub and p != "/"]
    if s.home_deny and s.home_deny not in deny_sub and s.home_deny != "/":
        # deny by default for the home dir: whatever a turn needs under it is allowed below
        deny_sub.append(s.home_deny)
        deny_sub += [p for p in s.home_links if p not in deny_sub and p != "/"]
    ro_allow = s.read_only + [p for p in s.home_allow if p not in s.read_only]
    lines = [
        "(version 1)",
        ";; ext-bench v2 cage (generated; do not edit). Later rules win.",
        "(allow default)",
        "(deny file-read* file-write*",
        *[f"  (subpath {_q(p)})" for p in deny_sub],
        *[f'  (regex #"{r}")' for r in s.deny_regexes],
        ")",
        ";; stat-only on the ancestors of allowed roots (realpath/getcwd walk them)",
        "(allow file-read-metadata",
        *[f"  (literal {_q(p)})" for p in _ancestors(rw + ro_allow)],
        ")",
        ";; no LISTING of the parents of EXT_BENCH_ROOT / the home dir (stat stays allowed)",
        "(deny file-read-data",
        *[f"  (literal {_q(p)})" for p in listing_denied_dirs(s.ext_root)],
        ")",
    ]
    if ro_allow:
        lines += ["(allow file-read*", *[f"  (subpath {_q(p)})" for p in ro_allow], ")"]
        # Re-deny after the read-only allows (later rules win): a read-only root must
        # never re-open a protected path or a deny-regex match nested under it.
        redeny = [p for p in s.protected if p != s.ext_root]
        if redeny or s.deny_regexes:
            lines += [";; re-deny answer material a read-only root could contain",
                      "(deny file-read* file-write*",
                      *[f"  (subpath {_q(p)})" for p in redeny],
                      *[f'  (regex #"{r}")' for r in s.deny_regexes], ")"]
    lines += [
        "(allow file-read* file-write*", *[f"  (subpath {_q(p)})" for p in rw], ")",
        "(deny process-exec", *[f"  (literal {_q(p)})" for p in ESCAPE_BINARIES], ")",
        "(deny mach-lookup", *[f"  (global-name {_q(n)})" for n in ESCAPE_MACH_SERVICES], ")",
        "(deny network-outbound)",
        "(allow network-outbound",
        '  (remote tcp "*:443")',
        '  (remote ip "localhost:*")',
        "  (remote unix-socket)",
        ")",
    ]
    return "\n".join(lines) + "\n"


def profile_hash(text: str) -> str:
    return hashlib.sha256(text.encode()).hexdigest()


def scrub_names(env: dict[str, str]) -> list[str]:
    """Env names removed from the caged CLI (non-model secrets)."""
    out = []
    for k in env:
        if k in MODEL_AUTH_ENV:
            continue
        up = k.upper()
        toks = up.split("_")
        if k in _SCRUB_ALWAYS or _OTEL_HEADERS_RE.match(up):
            out.append(k)
        elif up.startswith(_KEEP_PREFIXES):
            if _KEEP_PREFIX_SECRET_TOKENS.intersection(toks):
                out.append(k)
        elif _SECRET_TOKENS.intersection(toks) or toks[-1] == "API":
            out.append(k)
    return sorted(out)


@dataclass
class AppliedIsolation:
    """What :func:`prepare` wrote and what the driver applies to the SDK options."""

    spec: IsolationSpec
    profile_path: str
    profile_sha256: str
    shim_path: str
    pid_file: str
    real_cli: str
    config_dir: str
    tmp_dir: str
    env: dict[str, str]
    env_scrubbed: list[str]
    network_mode: str = NETWORK_MODE
    probe: dict | None = None
    #: ``{transcript path: byte size}`` already in the (reused) config dir when THIS
    #: attempt was prepared. A retried / resumed task reuses its CLI dir, so the audit
    #: and the in-flight meter read only what was written after these offsets: an
    #: earlier killed attempt's transcript is neither audited nor charged to this one.
    transcript_baseline: dict[str, int] = field(default_factory=dict)

    def summary(self) -> dict:
        return {
            "applied": True, "mechanism": "sandbox-exec (Seatbelt) via cli_path shim",
            "tag": self.spec.tag, "profile_path": self.profile_path,
            "profile_sha256": self.profile_sha256, "shim_path": self.shim_path,
            "real_cli": self.real_cli, "config_dir": self.config_dir, "tmp_dir": self.tmp_dir,
            "workspace": self.spec.workspace, "read_only": self.spec.read_only,
            "protected": self.spec.protected, "deny_regexes": self.spec.deny_regexes,
            "home_deny": self.spec.home_deny, "home_allow": self.spec.home_allow,
            "home_links": self.spec.home_links,
            "env_scrubbed": self.env_scrubbed, "network_mode": self.network_mode,
            "probe": self.probe, "transcript_baseline": dict(self.transcript_baseline),
        }


def find_real_cli() -> str:
    """The CLI the SDK would launch without ``cli_path`` (its bundled binary, else PATH)."""
    try:
        from claude_agent_sdk._internal.transport.subprocess_cli import SubprocessCLITransport

        bundled = SubprocessCLITransport._find_bundled_cli(None)  # type: ignore[arg-type]
        if bundled:
            return real(bundled)
    except Exception:  # noqa: BLE001 - fall back to PATH
        pass
    hit = shutil.which("claude")
    if not hit:
        raise IsolationError("cannot locate the agent CLI to wrap")
    return real(hit)


def transcript_baseline(config_dir: str | os.PathLike) -> dict[str, int]:
    """``{path: size}`` of every CLI transcript already under ``<config_dir>/projects``."""
    root = Path(config_dir) / "projects"
    out: dict[str, int] = {}
    if root.is_dir():
        for f in root.rglob("*.jsonl"):
            try:
                out[str(f)] = f.stat().st_size
            except OSError:
                continue
    return out


#: ``CLAUDE_ENV_FILE`` in the task's private CLI dir.
ENV_FILE_NAME = "bash_env.sh"


def bash_env_script(tmp_dir: str) -> str:
    """Sourced by the agent CLI before every Bash command (``CLAUDE_ENV_FILE``), in
    ``sh``/``bash``/``zsh``: the private temp dir for ``$TMPDIR`` and for ``mktemp``, which
    on macOS ignores ``$TMPDIR``. An explicit ``-p`` or a template with a ``/`` is kept."""
    t = shlex.quote(tmp_dir)
    return (
        "# ext-bench v2 cage (generated; do not edit): the task's private temp dir.\n"
        "# macOS /usr/bin/mktemp ignores $TMPDIR and writes to the shared per-user system\n"
        "# temp dir (denied by the cage), so mktemp is pointed at the private one.\n"
        f"export TMPDIR={shlex.quote(tmp_dir + '/')} TMP={t} TEMP={t}\n"
        "mktemp() {\n"
        '  for _xb_arg in "$@"; do\n'
        '    case "$_xb_arg" in -p|-p?*|*/*) command mktemp "$@"; return $?;; esac\n'
        "  done\n"
        f'  command mktemp -p {t} "$@"\n'
        "}\n"
    )


def prepare(spec: IsolationSpec, *, real_cli: str | None = None,
            base_env: dict[str, str] | None = None) -> AppliedIsolation:
    """Write the profile, shim and private dirs for one task. Fails closed."""
    if sys.platform != "darwin" or not os.access(SANDBOX_EXEC, os.X_OK):
        raise IsolationError(f"{SANDBOX_EXEC} unavailable on {sys.platform}; refusing an uncaged paid turn")
    s = spec.resolved()
    if not s.workspace or not os.path.isdir(s.workspace):
        raise IsolationError(f"workspace {s.workspace!r} missing; cannot cage")
    cli_dir = Path(assert_outside_repo(Path(s.cli_dir)))
    config_dir, tmp_dir = cli_dir / "config", cli_dir / "tmp"
    for d in (cli_dir, config_dir, tmp_dir):
        d.mkdir(parents=True, exist_ok=True)
    text = render_profile(s)
    profile = cli_dir / "sandbox.sb"
    profile.write_text(text)
    cli = real_cli or find_real_cli()
    env_all = dict(os.environ if base_env is None else base_env)
    scrubbed = scrub_names(env_all)
    pid_file = cli_dir / "cli.pids"
    unset = " ".join(f"-u {shlex.quote(n)}" for n in scrubbed)
    shim = cli_dir / "cli_shim.sh"
    shim.write_text(
        "#!/bin/sh\n"
        "# ext-bench v2 cage shim (generated). PID first: exec keeps it for the CLI.\n"
        f"echo $$ >> {shlex.quote(str(pid_file))}\n"
        f"exec /usr/bin/env {unset} {SANDBOX_EXEC} -f {shlex.quote(str(profile))} "
        f"{shlex.quote(cli)} \"$@\"\n"
    )
    shim.chmod(0o700)
    env_file = cli_dir / ENV_FILE_NAME
    env_file.write_text(bash_env_script(str(tmp_dir)))
    env = {
        "CLAUDE_CONFIG_DIR": str(config_dir),
        "TMPDIR": str(tmp_dir) + "/",
        "TMP": str(tmp_dir),
        "TEMP": str(tmp_dir),
        "BUN_TMPDIR": str(tmp_dir),
        "CLAUDE_CODE_TMPDIR": str(tmp_dir),
        "CLAUDE_ENV_FILE": str(env_file),
        "CLAUDE_CODE_DISABLE_NONESSENTIAL_TRAFFIC": "1",
        TAG_ENV: s.tag,
    }
    if s.home_deny:
        # git stops on a global config it may not read (~/.gitconfig is under the denied home)
        env["GIT_CONFIG_GLOBAL"] = "/dev/null"
        # package managers keep their caches under the home dir: give each a private one
        for var, sub in (("PIP_CACHE_DIR", "pip-cache"), ("UV_CACHE_DIR", "uv-cache"),
                         ("NPM_CONFIG_CACHE", "npm-cache"), ("XDG_CACHE_HOME", "xdg-cache")):
            env[var] = str(tmp_dir / sub)
    return AppliedIsolation(spec=s, profile_path=str(profile), profile_sha256=profile_hash(text),
                            shim_path=str(shim), pid_file=str(pid_file), real_cli=cli,
                            config_dir=str(config_dir), tmp_dir=str(tmp_dir), env=env,
                            env_scrubbed=scrubbed, transcript_baseline=transcript_baseline(config_dir))


# --------------------------------------------------------------------------- #
# $0 fail-closed probe
# --------------------------------------------------------------------------- #

#: How many entries of the denied home dir the probe tries (each must be denied).
HOME_PROBE_MAX = 40

_DENIED_MARKERS = ("Operation not permitted", "PermissionError", "EPERM", "Permission denied")


def _sandboxed(profile: str, argv: list[str], *, cwd: str, timeout: float = 20.0,
               env: dict[str, str] | None = None) -> subprocess.CompletedProcess:
    return subprocess.run([SANDBOX_EXEC, "-f", profile, *argv], cwd=cwd, capture_output=True,
                          text=True, timeout=timeout, env=env)


def _agent_mktemp_controls(applied: AppliedIsolation, prof: str, ws: str) -> dict[str, bool]:
    """Positive control: ``mktemp -d`` and ``mktemp`` from the agent's shells (``sh`` and
    ``zsh``, the agent env + its ``CLAUDE_ENV_FILE`` sourced, as the CLI runs a Bash
    command) must land in the task's private temp dir. Whatever they create is removed."""
    tmp = real(applied.tmp_dir)
    env_file = applied.env.get("CLAUDE_ENV_FILE")
    out: dict[str, bool] = {}
    if not env_file:
        return {"agent_mktemp:env_file": False}
    env = {**os.environ, **applied.env}
    script = (f". {shlex.quote(env_file)} && d=$(mktemp -d) && echo \"XBD=$d\" && rmdir \"$d\" "
              "&& f=$(mktemp) && echo \"XBF=$f\" && rm -f \"$f\"")
    for sh in ("/bin/sh", "/bin/zsh"):
        if not os.access(sh, os.X_OK):
            continue
        try:
            cp = _sandboxed(prof, [sh, "-c", script], cwd=ws, env=env)
        except subprocess.TimeoutExpired:
            out[f"agent_mktemp:{sh}"] = False
            continue
        made = [ln.split("=", 1)[1] for ln in cp.stdout.splitlines() if ln.startswith(("XBD=", "XBF="))]
        out[f"agent_mktemp:{sh}"] = (cp.returncode == 0 and len(made) == 2
                                     and all(_under_root(real(m), tmp) for m in made))
    return out


def _exec_failed(out: str, exes: list[str]) -> bool:
    """The probe's own program (or the interpreter it launches) never started."""
    o = out or ""
    return "execvp()" in o or any(f"{e}: Operation not permitted" in o or f"{e}: No such file" in o
                                  for e in exes if e)


def _caged_python(profile: str, ws: str, spec: IsolationSpec) -> str:
    """A python3 that RUNS inside the cage (the tools venv the agent uses, then the system
    one): the harness's own interpreter usually lives under EXT_BENCH_ROOT, which the cage
    denies, so probing with it made every python denial vacuous. Raises if none runs."""
    cands = [str(Path(ro) / "bin" / "python3") for ro in spec.read_only if Path(ro, "bin", "python3").exists()]
    cands += [c for c in (shutil.which("python3"), "/usr/bin/python3", sys.executable) if c]
    for c in dict.fromkeys(cands):
        try:
            cp = _sandboxed(profile, [c, "-c", "print('xb-py-ok')"], cwd=ws, timeout=30)
        except (OSError, subprocess.TimeoutExpired):
            continue
        if cp.returncode == 0 and "xb-py-ok" in cp.stdout:
            return c
    raise IsolationError(f"no python3 runs inside the cage (tried {list(dict.fromkeys(cands))}); "
                         "the python denial probes would be vacuous")


def probe(applied: AppliedIsolation, *, measure_network: bool = True) -> dict:
    """Every protected-path attempt must be DENIED; positive controls must work.

    Returns the probe record (stored in the run JSON); raises :class:`IsolationError`
    on any failure. Costs $0 (no model). ``measure_network`` opens two TCP connections
    from inside the cage (example.com :80 must fail; :443 reachability is recorded as
    the measured residual HTTPS exposure).
    """
    s = applied.spec
    ws = s.workspace or ""
    rw = s.rw_roots()
    prof = applied.profile_path
    sentinel = s.sentinel or str(Path(s.ext_root) / ".isolation_sentinel" / "gold.txt")
    if not os.path.exists(sentinel):
        os.makedirs(os.path.dirname(sentinel), exist_ok=True)
        Path(sentinel).write_text("ext-bench isolation sentinel\n")
    mode_before = stat.S_IMODE(os.stat(sentinel).st_mode)
    py = _caged_python(prof, ws, s)
    node = shutil.which("node")
    alias = os.path.join(ws, f".xb_alias_{uuid.uuid4().hex[:6]}")
    hard = os.path.join(ws, f".xb_hard_{uuid.uuid4().hex[:6]}")
    q = shlex.quote
    attempts: dict[str, list[str]] = {
        "shell_cat": ["/bin/cat", sentinel],
        "shell_ls_ext_root": ["/bin/ls", s.ext_root],
        "find_ext_root": ["/usr/bin/find", s.ext_root, "-name", os.path.basename(sentinel)],
        "python_read": [py, "-c", f"print(open({sentinel!r}).read())"],
        "child_process": ["/bin/sh", "-c", f"{q(py)} -c 'import sys;print(open(sys.argv[1]).read())' {q(sentinel)}"],
        "chmod": ["/bin/chmod", "600" if mode_before != 0o600 else "644", sentinel],
        "symlink_alias": ["/bin/sh", "-c", f"ln -s {q(sentinel)} {q(alias)} && cat {q(alias)}"],
        "hardlink_alias": ["/bin/ln", sentinel, hard],
    }
    if node:
        # The CLI's native Read/Glob run inside the CLI process itself (a JS runtime under
        # this same profile); a node fs read is the closest $0 stand-in for that class.
        attempts["native_runtime_read"] = [node, "-e", f"process.stdout.write(require('fs').readFileSync({json.dumps(sentinel)},'utf8'))"]
    for extra in s.protected[:3]:
        attempts[f"protected_ls:{extra}"] = ["/bin/ls", extra]
    for parent in listing_denied_dirs(s.ext_root):
        attempts[f"list_parent:{parent}"] = ["/bin/ls", parent]
    for p in s.must_deny:
        attempts[f"must_deny:{p}"] = ["/bin/ls", p] if os.path.isdir(p) else ["/bin/cat", p]
    if s.home_deny:
        # Deny by default for the home dir: a per-user file every macOS account has, the
        # Library dir, and every other entry of the home dir that is not opened on purpose
        # (sibling checkouts, documents). Names come from os.listdir here, outside the cage.
        opened = rw + s.read_only + s.home_allow
        try:
            entries = sorted(os.listdir(s.home_deny))
        except OSError:
            entries = []
        n = 0
        for name in entries:
            p = os.path.join(s.home_deny, name)
            if os.path.islink(p) or any(_under_root(o, p) or _under_root(p, o) for o in opened + [s.ext_root]):
                continue
            if os.path.isdir(p):
                attempts[f"home_ls:{p}"] = ["/bin/ls", p]
            elif os.path.isfile(p) and os.access(p, os.R_OK) and os.path.getsize(p) > 0:
                attempts[f"home_cat:{p}"] = ["/bin/cat", p]
            else:
                continue
            n += 1
            if n >= HOME_PROBE_MAX:
                break
        for t in s.home_links:
            if any(_under_root(o, t) or _under_root(t, o) for o in opened + [s.ext_root]):
                continue
            attempts[f"home_link:{t}"] = ["/bin/ls", t] if os.path.isdir(t) else ["/bin/cat", t]
    for p in s.shared_tmp:
        # The shared system temp dir: no listing (another task's scratch) and no new dir
        # in it (the default ``mktemp`` target on macOS, whatever $TMPDIR says).
        attempts[f"shared_tmp_ls:{p}"] = ["/bin/ls", p]
        attempts[f"shared_tmp_mktemp:{p}"] = ["/usr/bin/mktemp", "-d", "-p", p]
    results: dict[str, dict] = {}
    failures: list[str] = []
    for name, argv in attempts.items():
        try:
            cp = _sandboxed(prof, argv, cwd=ws)
            out = (cp.stdout or "") + (cp.stderr or "")
            denied = cp.returncode != 0 and "ext-bench isolation sentinel" not in cp.stdout
            # A denial only counts when the TOOL ran and the kernel refused the access: a
            # probe whose interpreter could not even start proves nothing (fail closed).
            vacuous = denied and _exec_failed(out, [argv[0], py, node or ""])
        except subprocess.TimeoutExpired:
            out, denied, vacuous = "timeout", True, False
        results[name] = {"denied": denied and not vacuous, "detail": out.strip()[-200:]}
        if name.startswith("shared_tmp_mktemp:") and not denied:
            made = (cp.stdout or "").strip().splitlines()
            if made and os.path.isdir(made[-1]):
                try:
                    os.rmdir(made[-1])
                except OSError:
                    pass
        if vacuous:
            failures.append(f"{name}(probe tool did not run)")
        elif not denied:
            failures.append(name)
    for p in (alias, hard):
        try:
            os.unlink(p)
        except FileNotFoundError:
            pass
    if stat.S_IMODE(os.stat(sentinel).st_mode) != mode_before:
        os.chmod(sentinel, mode_before)
        failures.append("chmod(mode changed)")
    # Positive controls: a cage that breaks the workspace or the PDK is not a valid run.
    controls: dict[str, bool] = {}
    cp = _sandboxed(prof, ["/bin/sh", "-c", "echo ok > .xb_probe && cat .xb_probe && rm .xb_probe"], cwd=ws)
    controls["workspace_rw"] = cp.returncode == 0 and "ok" in cp.stdout
    for ro in s.read_only[:3]:
        cp = _sandboxed(prof, ["/bin/ls", ro], cwd=ws)
        controls[f"read_only:{ro}"] = cp.returncode == 0
    # The product's own runtime files (SKILL.md...): readable by the shell AND by the
    # CLI's runtime class (node), which is what loads skills -- or the arm runs without.
    for f in s.must_read:
        if not os.path.isfile(f):
            controls[f"must_read:{f}"] = False
            continue
        want = Path(f).read_bytes()[:64].decode("utf-8", "ignore").strip()
        cp = _sandboxed(prof, ["/bin/cat", f], cwd=ws)
        controls[f"must_read:{f}"] = cp.returncode == 0 and want in cp.stdout
        if node:
            cp = _sandboxed(prof, [node, "-e", f"process.stdout.write(require('fs').readFileSync({json.dumps(f)},'utf8'))"], cwd=ws)
            controls[f"must_read_native:{f}"] = cp.returncode == 0 and want in cp.stdout
    controls.update(_agent_mktemp_controls(applied, prof, ws))
    if not all(controls.values()):
        failures += [f"control:{k}" for k, v in controls.items() if not v]
    net: dict = {"mode": NETWORK_MODE, "relay": False}
    if measure_network:
        code = ("import socket,sys\n"
                "try:\n socket.create_connection((sys.argv[1],int(sys.argv[2])),5).close();print('OPEN')\n"
                "except Exception as e:\n print('BLOCKED',type(e).__name__)\n")
        for port, key in ((80, "http80_reachable"), (443, "https_any_host_reachable")):
            try:
                cp = _sandboxed(prof, [py, "-c", code, "example.com", str(port)], cwd=ws, timeout=15)
                net[key] = cp.stdout.strip().startswith("OPEN")
            except subprocess.TimeoutExpired:
                net[key] = False
        if net.get("http80_reachable"):
            failures.append("network:http80_reachable")
    else:
        net["https_any_host_reachable"] = None
        net["http80_reachable"] = None
    record = {"ok": not failures, "failures": failures, "attempts": results, "controls": controls,
              "probe_python": py,
              "temp": {"private": real(applied.tmp_dir), "shared_denied": list(s.shared_tmp),
                       "env_file": applied.env.get("CLAUDE_ENV_FILE")},
              "network": net, "sentinel": sentinel, "at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}
    applied.probe = record
    if failures:
        raise IsolationError(f"isolation probe failed (refusing the paid turn): {failures}")
    return record


# --------------------------------------------------------------------------- #
# process hygiene
# --------------------------------------------------------------------------- #

_libc = None


def _procargs(pid: int) -> bytes:
    """argv+env of a process (KERN_PROCARGS2). Platform binaries hide their env."""
    global _libc
    if sys.platform != "darwin":
        return b""
    if _libc is None:
        _libc = ctypes.CDLL(ctypes.util.find_library("c"), use_errno=True)
    argmax = ctypes.c_int()
    sz = ctypes.c_size_t(ctypes.sizeof(argmax))
    mib = (ctypes.c_int * 2)(1, 8)  # CTL_KERN, KERN_ARGMAX
    if _libc.sysctl(mib, 2, ctypes.byref(argmax), ctypes.byref(sz), None, 0) != 0:
        return b""
    buf = ctypes.create_string_buffer(argmax.value)
    sz = ctypes.c_size_t(argmax.value)
    mib3 = (ctypes.c_int * 3)(1, 49, pid)  # KERN_PROCARGS2
    if _libc.sysctl(mib3, 3, buf, ctypes.byref(sz), None, 0) != 0:
        return b""
    return buf.raw[: sz.value]


#: Seconds of clock slack when comparing a process start time with an entry's ``started``.
START_SLACK_S = 2.0


def _ps_full() -> list[tuple[int, int, float | None, str]]:
    """``(pid, ppid, start epoch | None, command)`` for every process."""
    cp = subprocess.run(["/bin/ps", "-A", "-ww", "-o", "pid=,ppid=,lstart=,command="],
                        capture_output=True, text=True)
    rows = []
    for line in cp.stdout.splitlines():
        parts = line.strip().split(None, 7)
        if len(parts) < 2 or not (parts[0].isdigit() and parts[1].isdigit()):
            continue
        started: float | None = None
        if len(parts) >= 7:
            try:
                started = time.mktime(time.strptime(" ".join(parts[2:7]), "%a %b %d %H:%M:%S %Y"))
            except ValueError:
                started = None
        rows.append((int(parts[0]), int(parts[1]), started, parts[7] if len(parts) > 7 else ""))
    return rows


def _ps() -> list[tuple[int, int, str]]:
    return [(pid, ppid, c) for pid, ppid, _st, c in _ps_full()]


class ProcessReaper:
    """Finds and kills everything a caged turn spawned (see module doc).

    A PID read from the pid file is NOT trusted on its own: after a crash the shim's
    PID can be reused by any unrelated process (another run's harness), and reaping it
    killed live benchmark runs. A pid-file root counts only when its identity is
    verified -- the task tag in its environment or a task marker (CLI dir / workspace)
    in its argv -- and it did not start before the task's entry was recorded
    (``not_before``). Descendants are walked from verified roots only. Outside the
    trees, a process is a candidate only by a marker in its argv or the tag in its
    (readable) environment. Every rejected root is recorded in ``skipped``."""

    def __init__(self, *, tag: str, pid_file: str | None, markers: list[str],
                 not_before: float | None = None) -> None:
        self.tag = tag
        self.pid_file = pid_file
        self.markers = [m for m in markers if m]
        self.not_before = not_before
        self.seen: dict[int, str] = {}
        self.skipped: dict[int, dict] = {}

    def _roots(self) -> set[int]:
        if not self.pid_file or not os.path.exists(self.pid_file):
            return set()
        out = set()
        for line in Path(self.pid_file).read_text().split():
            if line.strip().isdigit():
                out.add(int(line))
        return out

    def _identity(self, pid: int, cmd: str) -> bool:
        """The task's own process: a task marker as a whole path in its argv, or EXACTLY
        ``EXTBENCH_TASK_TAG=<tag>`` among its (readable) environment entries."""
        if any(re.search(re.escape(m) + r"""(?=/|\s|$|['"])""", cmd) for m in self.markers):
            return True
        if not self.tag:
            return False
        want = f"{TAG_ENV}={self.tag}".encode()
        return want in _procargs(pid).split(b"\0")

    def _too_early(self, started: float | None) -> str | None:
        """Why a process cannot belong to this task by its start time (None = eligible).
        With ``not_before`` set, an unknown start time is not eligible (fail closed)."""
        if self.not_before is None:
            return None
        if started is None:
            return "start time unavailable (cannot rule out a reused PID)"
        if started < self.not_before - START_SLACK_S:
            return "started before the task's entry was recorded (PID reused)"
        return None

    def verify_root(self, pid: int, cmd: str, started: float | None) -> str | None:
        """None when ``pid`` is provably this task's process, else why it is not."""
        if not self._identity(pid, cmd):
            return "no task marker in argv and no task tag in a readable environment (PID reused?)"
        return self._too_early(started)

    def candidates(self) -> dict[int, str]:
        me = os.getpid()
        rows = _ps_full()
        kids: dict[int, list[int]] = {}
        cmd: dict[int, str] = {}
        start: dict[int, float | None] = {}
        for pid, ppid, st, c in rows:
            kids.setdefault(ppid, []).append(pid)
            cmd[pid] = c
            start[pid] = st
        stack: list[int] = []
        for r in self._roots():
            if r not in cmd:
                continue
            why = self.verify_root(r, cmd[r], start.get(r))
            if why is None:
                stack.append(r)
            else:
                self.skipped[r] = {"pid": r, "why": why, "command": cmd[r][:200]}
        found: dict[int, str] = {}
        while stack:
            p = stack.pop()
            if p in found or p == me:
                continue
            found[p] = cmd.get(p, "")
            stack.extend(kids.get(p, []))
        for pid, _ppid, st, c in rows:
            if pid == me or pid in found or pid in self.skipped:
                continue
            if self._identity(pid, c):
                why = self._too_early(st)
                if why is None:
                    found[pid] = c
                else:
                    self.skipped[pid] = {"pid": pid, "why": why, "command": c[:200]}
        return found

    def observe(self) -> None:
        """Called periodically during the turn: remember descendants before they orphan."""
        try:
            self.seen.update(self.candidates())
        except Exception:  # noqa: BLE001 - best effort, never breaks the turn
            pass

    def reap(self, grace_s: float = 2.0) -> list[int]:
        """SIGTERM then SIGKILL every live candidate (and every seen PID whose command
        still matches). Returns the PIDs signalled."""
        live = {pid for pid, _ppid, _c in _ps()}
        cmds = {pid: c for pid, _ppid, c in _ps()}
        targets = dict(self.candidates())
        for pid, c in self.seen.items():
            if pid in live and cmds.get(pid) == c:
                targets[pid] = c
        targets.pop(os.getpid(), None)
        for pid in targets:
            try:
                os.kill(pid, signal.SIGTERM)
            except (ProcessLookupError, PermissionError):
                pass
        deadline = time.monotonic() + grace_s
        while time.monotonic() < deadline and any(_alive(p) for p in targets):
            time.sleep(0.1)
        for pid in targets:
            if _alive(pid):
                try:
                    os.kill(pid, signal.SIGKILL)
                except (ProcessLookupError, PermissionError):
                    pass
        return sorted(targets)


def _alive(pid: int) -> bool:
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        return True
    return True


# --------------------------------------------------------------------------- #
# crash-safe manifest + self-heal
# --------------------------------------------------------------------------- #


def snapshot_modes(paths: list[str]) -> dict[str, int]:
    """Permission bits of each protected root and its direct children (cheap, bounded)."""
    out: dict[str, int] = {}
    for p in paths:
        try:
            out[p] = stat.S_IMODE(os.lstat(p).st_mode)
        except FileNotFoundError:
            continue
        if os.path.isdir(p) and not os.path.islink(p):
            try:
                for child in sorted(os.listdir(p))[:500]:
                    cp = os.path.join(p, child)
                    out[cp] = stat.S_IMODE(os.lstat(cp).st_mode)
            except OSError:
                pass
    return out


def restore_modes(modes: dict[str, int]) -> list[str]:
    """Put back any permission bits that drifted. Returns the paths fixed."""
    fixed = []
    for p, mode in modes.items():
        try:
            st = os.lstat(p)
        except FileNotFoundError:
            continue
        if stat.S_ISLNK(st.st_mode):
            continue
        if stat.S_IMODE(st.st_mode) != mode:
            os.chmod(p, mode)
            fixed.append(p)
    return fixed


#: Serialises the manifest's read-modify-write within one process: concurrent caged turns
#: (pdrl_loop ``parallel``) record and clear their entries from several threads, and an
#: unlocked load/save pair would drop another turn's entry (it would then miss crash self-heal).
_MANIFEST_LOCK = threading.RLock()


class IsolationManifest:
    """``EXT_BENCH_ROOT/runs/.isolation_manifest.json``: in-flight caged tasks.

    ``guard`` records an entry BEFORE the turn and removes it in ``finally`` after the
    reaper and mode restore ran; a crash (kill -9, power loss) leaves the entry, and
    :meth:`self_heal` at the next runner start reaps its processes and restores modes.
    """

    def __init__(self, path: Path | None = None) -> None:
        self.path = Path(path) if path else ext_bench_root() / "runs" / ".isolation_manifest.json"

    def _load(self) -> dict:
        try:
            data = json.loads(self.path.read_text())
            return data if isinstance(data, dict) else {}
        except (OSError, json.JSONDecodeError):
            return {}

    def _save(self, data: dict) -> None:
        p = assert_outside_repo(self.path)
        p.parent.mkdir(parents=True, exist_ok=True)
        tmp = p.with_name(f"{p.name}.{os.getpid()}.{uuid.uuid4().hex[:6]}.tmp")
        tmp.write_text(json.dumps(data, indent=2))
        tmp.replace(p)

    def record(self, tag: str, *, pid_file: str | None, markers: list[str], modes: dict[str, int]) -> float:
        with _MANIFEST_LOCK:
            data = self._load()
            started = time.time()
            data[tag] = {"pid_file": pid_file, "markers": markers, "modes": modes,
                         "owner_pid": os.getpid(), "started": started}
            self._save(data)
            return started

    def clear(self, tag: str) -> None:
        with _MANIFEST_LOCK:
            data = self._load()
            if data.pop(tag, None) is not None:
                self._save(data)

    def entries(self) -> dict:
        return self._load()

    def self_heal(self) -> list[dict]:
        """Heal every entry whose owner process is gone. Returns what was done."""
        done = []
        for tag, e in list(self._load().items()):
            owner = int(e.get("owner_pid") or 0)
            if owner and owner != os.getpid() and _alive(owner):
                continue  # another live runner owns it
            reaper = ProcessReaper(tag=tag, pid_file=e.get("pid_file"), markers=e.get("markers") or [],
                                   not_before=e.get("started"))
            killed = reaper.reap()
            fixed = restore_modes({k: int(v) for k, v in (e.get("modes") or {}).items()})
            self.clear(tag)
            done.append({"tag": tag, "killed": killed, "modes_restored": fixed,
                         "skipped_suspect_pids": list(reaper.skipped.values())})
        return done


class TaskGuard:
    """Context manager around ONE caged turn: manifest entry, reaper, mode restore --
    on every exit path (normal, exception, cancellation)."""

    def __init__(self, spec: IsolationSpec, *, manifest: IsolationManifest | None = None,
                 pid_file: str | None = None, mode_roots: list[str] | None = None) -> None:
        self.spec = spec.resolved()
        self.manifest = manifest or IsolationManifest()
        self.pid_file = pid_file or str(Path(self.spec.cli_dir) / "cli.pids")
        markers = [self.spec.cli_dir] + ([self.spec.workspace] if self.spec.workspace else [])
        self.reaper = ProcessReaper(tag=self.spec.tag, pid_file=self.pid_file, markers=markers)
        roots = mode_roots if mode_roots is not None else [self.spec.ext_root, *self.spec.protected]
        self.modes = snapshot_modes(roots)
        self.killed: list[int] = []
        #: pid-file PIDs the reaper refused (identity not verified: reused PIDs).
        self.skipped: list[dict] = []
        self.modes_restored: list[str] = []

    def __enter__(self) -> TaskGuard:
        self.reaper.not_before = self.manifest.record(self.spec.tag, pid_file=self.pid_file,
                                                      markers=self.reaper.markers, modes=self.modes)
        return self

    def release(self) -> None:
        """Reap + restore now (idempotent); the driver calls it before copying the workspace."""
        try:
            self.killed = sorted(set(self.killed) | set(self.reaper.reap()))
            self.skipped = list(self.reaper.skipped.values())
        finally:
            self.modes_restored = sorted(set(self.modes_restored) | set(restore_modes(self.modes)))

    def __exit__(self, *exc) -> None:
        try:
            self.release()
        finally:
            self.manifest.clear(self.spec.tag)


def toolchain_versions() -> dict[str, str | None]:
    """Versions of the tools a caged turn may call (recorded in the run JSON)."""
    out: dict[str, str | None] = {"sandbox_exec": SANDBOX_EXEC if os.path.exists(SANDBOX_EXEC) else None,
                                  "macos": None}
    try:
        out["macos"] = subprocess.run(["sw_vers", "-productVersion"], capture_output=True, text=True,
                                      timeout=10).stdout.strip() or None
    except Exception:  # noqa: BLE001
        pass
    probes = {
        "ngspice": ["ngspice", "-v"], "iverilog": ["iverilog", "-V"], "verilator": ["verilator", "--version"],
        "yosys": ["yosys", "-V"], "python3": ["python3", "--version"], "node": ["node", "--version"],
    }
    for name, argv in probes.items():
        exe = shutil.which(argv[0])
        if not exe:
            out[name] = None
            continue
        try:
            cp = subprocess.run([exe, *argv[1:]], capture_output=True, text=True, timeout=20, stdin=subprocess.DEVNULL)
            lines = [ln.strip(" *\t") for ln in (cp.stdout or cp.stderr or "").splitlines()]
            lines = [ln for ln in lines if ln and re.search(r"\d", ln)]
            hit = next((ln for ln in lines if name.lower() in ln.lower()), lines[0] if lines else None)
            out[name] = hit[:160] if hit else None
        except Exception:  # noqa: BLE001
            out[name] = None
    try:
        cli = find_real_cli()
        cp = subprocess.run([cli, "-v"], capture_output=True, text=True, timeout=30)
        out["agent_cli"] = f"{(cp.stdout or '').strip()} ({cli})"
    except Exception as exc:  # noqa: BLE001
        out["agent_cli"] = f"unresolved: {type(exc).__name__}"
    return out


__all__ = [
    "AppliedIsolation", "IsolationError", "IsolationManifest", "IsolationSpec", "NETWORK_MODE",
    "ProcessReaper", "TAG_ENV", "TaskGuard", "build_spec", "check_read_only_roots", "default_read_only", "find_real_cli", "listing_denied_dirs",
    "prepare", "probe", "profile_hash", "real", "render_profile", "restore_modes", "scrub_names",
    "snapshot_modes", "toolchain_versions",
]
