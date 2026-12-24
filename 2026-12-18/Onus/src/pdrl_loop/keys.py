"""Load API keys into THIS process env from a key-provider command.

``$PDRL_KEYS_CMD`` names a command (split with shlex, run without a shell) that prints
``export NAME=value`` lines on stdout, e.g. a wrapper around your secret manager. Its
output is parsed in memory; values are never printed, logged or written; only the NAMES
loaded are returned. Without ``$PDRL_KEYS_CMD`` pass ``--keys-from-env`` and provision the
env out of band (the fleet VMs do: ``fleet/push_keys.sh``).
"""

from __future__ import annotations

import os
import shlex
import subprocess
from pathlib import Path

NAMES = ("ANTHROPIC_API_KEY", "OPENROUTER_API_KEY", "OPEN_AI_API", "KIMI_API")
KEYS_CMD_ENV = "PDRL_KEYS_CMD"


def load_eval_keys(repo: Path | None = None) -> list[str]:
    """Run ``$PDRL_KEYS_CMD`` (cwd: ``repo`` when given) and load its ``export`` lines."""
    cmd = os.environ.get(KEYS_CMD_ENV, "").strip()
    if not cmd:
        raise RuntimeError(
            f"no key provider: set ${KEYS_CMD_ENV} (a command printing `export NAME=value` "
            "lines) or pass --keys-from-env with the keys already in the environment"
        )
    r = subprocess.run(
        shlex.split(cmd),
        capture_output=True,
        text=True,
        timeout=120,
        stdin=subprocess.DEVNULL,
        cwd=str(repo) if repo and Path(repo).is_dir() else None,
    )
    if r.returncode != 0:
        # stderr should carry names and guidance only (never values); keep it short anyway.
        raise RuntimeError(
            f"{KEYS_CMD_ENV} failed (rc={r.returncode}): {r.stderr.strip()[-300:]}"
        )
    loaded = []
    for ln in r.stdout.splitlines():
        ln = ln.strip()
        if not ln.startswith("export "):
            continue
        try:
            parts = shlex.split(ln[len("export ") :])
        except ValueError:
            continue
        for p in parts:
            if "=" in p:
                k, v = p.split("=", 1)
                if k and v:
                    os.environ[k] = v
                    loaded.append(k)
    if os.environ.get("OPEN_AI_API") and not os.environ.get("OPENAI_API_KEY"):
        os.environ["OPENAI_API_KEY"] = os.environ["OPEN_AI_API"]
    return sorted(set(loaded))


def present() -> list[str]:
    return [n for n in NAMES if os.environ.get(n)]
