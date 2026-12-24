"""Smoke v2 self-checks as pytest ($0, offline): results stage, cross-run summary, earlier-H0
preferences, smoke_v2 config, Terminal-Bench pin, leak_check / ab events, calls.jsonl
is_total, cage placeholder. Each group is one ``selftest_v3`` group (also run by
``python -m pdrl_loop selftest``)."""

from __future__ import annotations

import pytest

from pdrl_loop.tests import selftest_v3 as v3

GROUPS = {
    "stats": v3.stats_tests,
    "calls": v3.calls_tests,
    "results": v3.results_tests,
    "summary": v3.summary_tests,
    "prior": v3.prior_tests,
    "config": v3.config_tests,
    "placeholder": v3.placeholder_tests,
}


@pytest.mark.parametrize("group", list(GROUPS))
def test_selftest_v3_group(group, tmp_path, monkeypatch):
    for k in ("PDRL_REPO_SHA", "PDRL_REPO_DIRTY", "PDRL_VM_NAME", "PDRL_TB_PIN_STATUS"):
        monkeypatch.delenv(k, raising=False)
    res: list[tuple[str, bool]] = []
    GROUPS[group](res, tmp_path)
    assert res, f"{group}: no checks ran"
    bad = [n for n, ok in res if not ok]
    assert not bad, f"{group}: {len(bad)}/{len(res)} checks failed: {bad}"
