"""AnalogCoder external-benchmark adapter (see README.md)."""
from __future__ import annotations

from pdrl_bench.analogcoder.adapter import AnalogCoderAdapter


def make_adapter(**kw) -> AnalogCoderAdapter:
    return AnalogCoderAdapter(**kw)


__all__ = ["AnalogCoderAdapter", "make_adapter"]
