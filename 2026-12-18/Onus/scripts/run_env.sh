#!/bin/bash
# Local launcher: python -m pdrl_loop with the EDA env. Keys are NOT loaded here (a paid run
# loads them in-process via $PDRL_KEYS_CMD, or pass --keys-from-env; --fake-model needs none).
#   bash scripts/run_env.sh run --adapter ext:analogcoder --cap-usd 0 --fake-model
# Every path derives from this file's location or an env var (defaults in brackets):
#   PDRL_REPO       repo root                         [the parent of this dir]
#   PDRL_STORE      run store root                    [$HOME/pdrl-runs]
#   PDRL_RUNS_ROOT  where run dirs are written        [$PDRL_STORE]
#   EXT_BENCH_ROOT  ext-bench root (clones, venvs)    [$PDRL_STORE/_ext_bench_root]
#   PDRL_PY         driver python                     [$PDRL_REPO/.venv/bin/python if present,
#                                                      else python3]
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export PDRL_REPO="${PDRL_REPO:-$(cd "$HERE/.." && pwd)}"
PDRL_STORE="${PDRL_STORE:-$HOME/pdrl-runs}"
R="${EXT_BENCH_ROOT:-$PDRL_STORE/_ext_bench_root}"
export EXT_BENCH_ROOT="$R" EXT_BENCH_PYTHON="${EXT_BENCH_PYTHON:-$R/venv/bin/python}" PDK_ROOT="${PDK_ROOT:-$R/pdk}"
export PYTHONPATH="$PDRL_REPO/src${PYTHONPATH:+:$PYTHONPATH}"
export PDRL_RUNS_ROOT="${PDRL_RUNS_ROOT:-$PDRL_STORE}"
if [[ -z "${PDRL_PY:-}" ]]; then
  PDRL_PY="$PDRL_REPO/.venv/bin/python"
  [[ -x "$PDRL_PY" ]] || PDRL_PY="$(command -v python3)"
fi
exec "$PDRL_PY" -m pdrl_loop "$@"
