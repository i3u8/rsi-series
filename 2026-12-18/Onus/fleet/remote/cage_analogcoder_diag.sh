#!/bin/bash
# (VM, $0, no model call, no cage) Root-cause data for AnalogCoder tasks that fail with the
# REFERENCE solution on Linux (p19, p23, p24; p24 passed on the Mac). Per task and variant it
# re-runs the grader on the gold design and captures the full simulator stdout/stderr, the
# grade stage/detail, and the toolchain versions (ngspice, libngspice, PySpice, numpy, CPU).
#   bash cage_analogcoder_diag.sh OUT_DIR [p19 p23 p24 p6]
# Output: OUT_DIR/analogcoder_diag.json + OUT_DIR/<task>/<variant>/ (work dirs, logs).
set -euo pipefail
OUT="${1:?out dir}"; shift || true
source ~/pdrl/box_env.sh
cd ~/pdrl/loop
"$PDRL_PY" -m pdrl_loop.adapters.analogcoder_diag --repo "$PDRL_REPO" --out "$OUT" "$@"
