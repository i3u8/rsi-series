# Provenance of `pdrl_bench`

`pdrl_bench` is vendored from the AIDAChip monorepo (`AIDAChip-Inc/Technical_Architecture`),
commit `9349e8dcd23db9cdd51286ef5b5396f992c66499` (origin/main, 2026-11-11):

| Here | Monorepo source | Changes |
|------|-----------------|---------|
| `contracts.py` | `aida-evaluation/core/contracts.py` | docstring only |
| `ext_common/adapter.py`, `env.py`, `isolation.py`, `bare_driver.py` | `aida-evaluation/benchmarks/ext_common/` | import root renamed; `env.REPO_ROOT` can be set with `PDRL_REPO_ROOT`; the default `EXT_BENCH_ROOT` is `~/pdrl-ext-bench`; the product-only DB guard is removed; site-specific secret files the cage denies come from `PDRL_EXTRA_HOME_DENIES` |
| `ext_common/meter.py` | same | the product price catalog is removed (callers pass a pricer; `pdrl_loop` prices from `prices.json`) |
| `ext_common/workspace_driver.py` | same | slimmed to what the bare driver uses (turn limits, run record, seed / copy, in-flight watcher). The product chat-path driver and every backend import are cut |
| `analogcoder/` | `aida-evaluation/benchmarks/analogcoder/` | import root renamed; the tests that need the ext-bench gate CLI are not carried; README: monorepo paths replaced |
| `ext_common/tests/test_ext_reaper.py` | same | none |

Not carried: the ext-bench gate and runner (`gate.py`, `runner.py`, `audit.py`, `report.py`,
`ecosystem.py`, `smoke_adapter.py`), which drive the product agents. The benchmark README still
describes how the monorepo ran this adapter for its product agents (named there); in this
repository the adapter is graded through `pdrl_loop.adapters.ext` only. Adapters for other
benchmarks used in earlier internal runs are not part of this repository (the paper uses
AnalogCoder only).

## Upstream benchmarks and licences

No upstream benchmark data is committed. The adapter clones its upstream repository at the pinned commit
into `$EXT_BENCH_ROOT/src/<name>` and re-checks the
licence at preflight (`ExtBenchmarkAdapter.preflight`); only commercially usable licences pass.
Where this code reproduces upstream code or text, the upstream notice below applies to that part.

| Adapter | Upstream | Pin | Licence (as read at the pin) | Reproduced here |
|---------|----------|-----|------------------------------|-----------------|
| `analogcoder` | https://github.com/laiyao1/AnalogCoder | `591a865427bc1e271c8b1f3c88d8be13c350df4f` | MIT, "Copyright (c) 2026 Yao Lai" | grader helpers are executed from the clone at runtime (`upstream_grade.py`), not copied; the pass@k estimator follows the paper |

The full licence text, copied verbatim from the upstream repository at the pin, is in
[`LICENSES/`](../../LICENSES/README.md): AnalogCoder (MIT).
