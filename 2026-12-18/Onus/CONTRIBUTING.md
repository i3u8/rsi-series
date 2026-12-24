# Contributing

This project is licensed under Apache 2.0 ([`LICENSE`](LICENSE)). Unless you state otherwise,
any contribution you submit is licensed under the same terms (Apache 2.0, section 5).

- Branch from `main` and open a PR.
- Set up: install [`uv`](https://docs.astral.sh/uv/), then `uv sync --group dev` in the clone.
- Before a PR: `uv run ruff check .`, `uv run pytest -q` and `bash scripts/reproduce.sh check`
  (all three run in CI, $0, offline).
- A new directory under `results/` needs a regeneration check in `scripts/reproduce.py`
  (`RECORD_CHECKS`) and a line in the README table; a new config needs a plan entry
  (`PLAN_MATRIX`). `reproduce.sh check` and the tests fail until both exist.
- No model calls, VMs or paid runs in tests or CI. Paid runs go through the cost guard with an
  explicit `--cap-usd`, and only with an approved budget.
- Never commit run data (run dirs, transcripts, `index.jsonl`), keys, `.env` files, fleet state
  or benchmark data. Benchmark data is fetched at setup from pinned upstream commits.
- Never change a pre-registered document under `prereg/`: its sha256 is pinned in a config.
  Register a new document instead.
- No PDK/kit names or customer names. CI's "Kit and customer name guard" step
  (`scripts/check_banned_names.py`) scans every tracked file against the regex in the repo
  secret `PDRL_BANNED_NAMES_REGEX`; the list is never committed, and a hit prints only
  `file:line`. Without the secret (forks, local runs) the step skips with a notice; to run it
  locally, export the variable from your secret manager first.
- New AnalogCoder pre-registrations use the neutral harness note (the default); the branded
  wording exists only to reproduce the 2026-11-10 paper run.
- Keep paths configurable (an env var with a documented default); no user-home paths, hostnames
  or site-specific cloud names in code.
