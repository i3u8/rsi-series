#!/bin/bash
# Reproduce the published PD-RL results at $0: no model call, no VM, no key.
#
#   bash scripts/reproduce.sh check [--only NAME ...]   regenerate every published number from
#                                 its saved records and compare; verify the pinned
#                                 pre-registration hashes; dry-run every config's plan (an
#                                 oracle check that needs the EDA VM is a SKIP with its command).
#                                 Exit 1 on a mismatch.
#   bash scripts/reproduce.sh list [--json]             every experiment: config, pre-registration
#                                 hash, expected spend and cap, $0 or paid, its command
#
# Paid runs are never started from here: `list` prints their commands (scripts/run_experiment.sh
# with --cap and --yes-spend). Python: $PDRL_PY, else the repo's .venv (uv sync --group dev),
# else `uv run`, else python3.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
if [[ -n "${PDRL_PY:-}" ]]; then
  PY=("$PDRL_PY")
elif [[ -x "$ROOT/.venv/bin/python" ]]; then
  PY=("$ROOT/.venv/bin/python")
elif command -v uv >/dev/null 2>&1; then
  PY=(uv run --project "$ROOT" python)
else
  PY=(python3)
fi
[[ $# -ge 1 ]] || { sed -n '2,14p' "${BASH_SOURCE[0]}" | sed 's/^# \{0,1\}//'; exit 2; }
exec "${PY[@]}" "$ROOT/scripts/reproduce.py" "$@"
