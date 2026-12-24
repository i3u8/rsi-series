"""In-flight spend meter for one caged turn (the per-task ceiling, v2 protocol).

The product does not stream usage to the caller mid-turn: ``send_message_streaming``
yields text/tool frames and prices the turn only at its end (``done`` + the persisted
``chat_messages.cost_usd``). The CLI, however, appends every API response with its
``usage`` to its JSONL transcript as the turn runs, and in a caged turn that transcript
lives in the task's private ``CLAUDE_CONFIG_DIR``. :class:`TranscriptMeter` tails those
files (main thread + subagent sidechains), keeps the LAST usage per API message id
(the CLI writes one response as several entries), and prices the tokens with an
injected pricer (cache writes at the 5-minute rate).

It is an ESTIMATE: it lags by up to one poll plus one API call, and prices every cache
write at the 5m rate. The driver uses it to (a) cancel a turn whose estimated spend
crosses its ceiling and (b) charge a timed-out / cancelled turn that has no persisted
cost row at least what it measurably spent. The persisted cost row, when present,
remains the number of record.

Standalone: stdlib only.
"""
from __future__ import annotations

import json
import os
from collections.abc import Callable
from dataclasses import dataclass, field
from pathlib import Path

#: pricer(model, uncached_input, cache_write, cache_read, output) -> USD | None (unpriced)
Pricer = Callable[[str, int, int, int, int], "float | None"]


def product_pricer() -> Pricer | None:
    """No built-in price catalog in this repository: callers pass their own pricer
    (pdrl_loop prices from ``prices.json``). Returns None, so a driver built with
    ``pricer="product"`` reads every turn as unpriced and cancels it (fail closed)."""
    return None


@dataclass
class MeterReading:
    usd: float | None
    uncached_input: int = 0
    cache_write: int = 0
    cache_read: int = 0
    output: int = 0
    n_messages: int = 0
    unpriced_models: list[str] = field(default_factory=list)

    def to_dict(self) -> dict:
        return {"usd": None if self.usd is None else round(self.usd, 6),
                "uncached_input_tokens": self.uncached_input, "cache_write_tokens": self.cache_write,
                "cache_read_tokens": self.cache_read, "output_tokens": self.output,
                "n_api_messages": self.n_messages, "unpriced_models": self.unpriced_models}


class TranscriptMeter:
    """Incremental reader of the CLI transcripts under ``<config_dir>/projects``."""

    def __init__(self, config_dir: str | os.PathLike, pricer: Pricer | None,
                 baseline: dict[str, int] | None = None) -> None:
        self.root = Path(config_dir) / "projects"
        self.pricer = pricer
        # Start past what earlier attempts in a reused config dir wrote (this attempt only).
        self._offsets: dict[Path, int] = {Path(k): int(v) for k, v in (baseline or {}).items()}
        self._partial: dict[Path, bytes] = {}
        # (file, message id) -> (model, usage dict); last write wins
        self._usage: dict[tuple[str, str], tuple[str, dict]] = {}

    def _scan(self) -> None:
        if not self.root.is_dir():
            return
        for f in self.root.rglob("*.jsonl"):
            off = self._offsets.get(f, 0)
            try:
                size = f.stat().st_size
                if size <= off:
                    continue
                with open(f, "rb") as fh:
                    fh.seek(off)
                    chunk = fh.read(size - off)
            except OSError:
                continue
            self._offsets[f] = off + len(chunk)
            data = self._partial.pop(f, b"") + chunk
            lines = data.split(b"\n")
            if not data.endswith(b"\n"):
                self._partial[f] = lines.pop()
            for line in lines:
                if not line.strip():
                    continue
                try:
                    d = json.loads(line)
                except (json.JSONDecodeError, UnicodeDecodeError):
                    continue
                msg = d.get("message") if isinstance(d, dict) else None
                if d.get("type") != "assistant" or not isinstance(msg, dict):
                    continue
                usage = msg.get("usage")
                if not isinstance(usage, dict):
                    continue
                mid = str(msg.get("id") or d.get("uuid") or len(self._usage))
                self._usage[(str(f), mid)] = (str(msg.get("model") or ""), usage)

    def reading(self) -> MeterReading:
        self._scan()
        r = MeterReading(usd=0.0)
        by_model: dict[str, list[int]] = {}
        for model, u in self._usage.values():
            vals = [int(u.get("input_tokens") or 0), int(u.get("cache_creation_input_tokens") or 0),
                    int(u.get("cache_read_input_tokens") or 0), int(u.get("output_tokens") or 0)]
            acc = by_model.setdefault(model, [0, 0, 0, 0])
            for i, v in enumerate(vals):
                acc[i] += v
            r.n_messages += 1
        for model, (unc, cw, cr, out) in by_model.items():
            r.uncached_input += unc
            r.cache_write += cw
            r.cache_read += cr
            r.output += out
            if model in ("<synthetic>", "") and not (unc or cw or cr or out):
                continue
            usd = self.pricer(model, unc, cw, cr, out) if self.pricer is not None else None
            if usd is None:
                r.unpriced_models.append(model or "?")
            elif r.usd is not None:
                r.usd += float(usd)
        if r.unpriced_models:
            r.usd = None if r.usd == 0.0 else r.usd
        return r


__all__ = ["MeterReading", "Pricer", "TranscriptMeter", "product_pricer"]
