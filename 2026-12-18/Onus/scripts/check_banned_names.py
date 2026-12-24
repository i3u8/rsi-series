"""Kit-name / customer-name guard.

The banned pattern list is NOT in this repository. CI passes it from the GitHub Actions secret
``PDRL_BANNED_NAMES_REGEX`` (one Python regex, matched case-insensitively). Every tracked file
(path and text) is scanned; a hit prints ``file:line`` only, never the matched text, so the list
does not leak into public logs. Without the variable (forks, local runs) the check is skipped
with a notice and exits 0.

Usage: python scripts/check_banned_names.py [--root DIR]
"""

from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
from pathlib import Path

ENV = "PDRL_BANNED_NAMES_REGEX"


def tracked_files(root: Path) -> list[str]:
    out = subprocess.run(
        ["git", "ls-files", "-z"], cwd=root, capture_output=True, check=True
    ).stdout
    return [p for p in out.decode().split("\0") if p]


def scan(root: Path, pattern: re.Pattern, files: list[str]) -> list[str]:
    """``file`` (path hit) or ``file:line`` (text hit) for every match; binary files are
    checked by path only."""
    hits: list[str] = []
    for rel in files:
        if pattern.search(rel):
            hits.append(f"{rel} (path)")
        p = root / rel
        if not p.is_file():
            continue
        data = p.read_bytes()
        if b"\0" in data[:8192]:
            continue
        for n, line in enumerate(data.decode("utf-8", errors="replace").splitlines(), 1):
            if pattern.search(line):
                hits.append(f"{rel}:{n}")
    return hits


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--root", default=".", help="repository root (default: .)")
    a = ap.parse_args(argv)
    raw = os.environ.get(ENV, "").strip()
    if not raw:
        print(
            f"::notice::{ENV} is not set (fork or local run): kit/customer-name guard skipped"
        )
        return 0
    try:
        pattern = re.compile(raw, re.IGNORECASE)
    except re.error as exc:
        print(f"::error::{ENV} is not a valid regex ({exc.msg} at position {exc.pos})")
        return 2
    root = Path(a.root).resolve()
    hits = scan(root, pattern, tracked_files(root))
    if hits:
        for h in hits:
            print(f"::error::banned kit/customer name in {h}")
        print(f"{len(hits)} banned-name hit(s); the matched text is not printed", file=sys.stderr)
        return 1
    print("kit/customer-name guard: no banned names in tracked files")
    return 0


if __name__ == "__main__":
    sys.exit(main())
