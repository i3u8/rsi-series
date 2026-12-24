"""Small shared helpers (stdlib only)."""

from __future__ import annotations

import hashlib
import json
import os
import re
import tempfile
import threading
import time
from pathlib import Path


def now() -> str:
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())


def canonical(obj) -> str:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), default=str)


def sha256_obj(obj) -> str:
    return hashlib.sha256(canonical(obj).encode()).hexdigest()


def sha256_text(s: str) -> str:
    return hashlib.sha256(s.encode()).hexdigest()


def hash01(*parts) -> float:
    """Deterministic uniform [0,1) from the parts (fake mode)."""
    h = hashlib.sha256("|".join(str(p) for p in parts).encode()).hexdigest()
    return int(h[:12], 16) / float(16**12)


def write_json(path: Path, obj) -> Path:
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp = tempfile.mkstemp(dir=str(path.parent), prefix=".tmp-", suffix=".json")
    with os.fdopen(fd, "w") as f:
        json.dump(obj, f, indent=2, sort_keys=False, default=str)
        f.write("\n")
    os.replace(tmp, path)
    return path


#: One process-wide lock for every JSONL append: with parallel tries (Loop ``parallel``) the
#: ledger, runs, calls, events and halts files are appended from several threads, and one
#: buffered ``write`` of a long line is not one atomic syscall.
_APPEND_LOCK = threading.Lock()


def append_jsonl(path: Path, obj) -> None:
    path = Path(path)
    line = json.dumps(obj, default=str) + "\n"
    with _APPEND_LOCK:
        path.parent.mkdir(parents=True, exist_ok=True)
        with open(path, "a") as f:
            f.write(line)


def read_jsonl(path: Path) -> list[dict]:
    p = Path(path)
    if not p.is_file():
        return []
    return [json.loads(ln) for ln in p.read_text().splitlines() if ln.strip()]


def safe(s: str) -> str:
    return re.sub(r"[^A-Za-z0-9._-]+", "_", s).strip("._")[:120] or "x"


# Secrets are never sent to a judge or written to disk: mask anything key-shaped.
_SECRET_RES = [
    re.compile(r"sk-[A-Za-z0-9_\-]{16,}"),
    re.compile(r"sk-ant-[A-Za-z0-9_\-]{16,}"),
    re.compile(r"sk-or-[A-Za-z0-9_\-]{16,}"),
    re.compile(r"AKIA[0-9A-Z]{16}"),
    re.compile(r"gh[pousr]_[A-Za-z0-9]{20,}"),
    re.compile(r"(?i)(api[_-]?key|auth[_-]?token|authorization)\s*[:=]\s*\S{12,}"),
]


def mask_secrets(text: str) -> str:
    for pat in _SECRET_RES:
        text = pat.sub("[REDACTED-SECRET]", text)
    for name in (
        "ANTHROPIC_API_KEY",
        "OPENROUTER_API_KEY",
        "OPEN_AI_API",
        "OPENAI_API_KEY",
        "KIMI_API",
        "ANTHROPIC_AUTH_TOKEN",
    ):
        v = os.environ.get(name)
        if v and len(v) >= 12:
            text = text.replace(v, "[REDACTED-SECRET]")
    return text
