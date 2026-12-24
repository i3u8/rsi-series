#!/bin/bash
# (VM) $0 stage-0 analog cage tool probe through the REAL bare driver preflight: inside a
# throwaway task cage, ngspice simulates a sky130 netlist via /foss/pdks and the agent's
# python imports PySpice and solves a divider (pdrl_loop/sandbox/analog_tools.py). Keys are
# loaded only so the cage's free GET /v1/models proves the key injection; no model call.
#   bash cage_tools_probe.sh ext:analogcoder OUT_DIR
# Exit 0 = every check passed; 5 = a check failed (record: OUT_DIR/cage_tools_probe.json).
set -euo pipefail
ADAPTER="${1:?adapter (ext:analogcoder)}"; OUT="${2:?out dir}"
source ~/pdrl/box_env.sh
# Keys are optional here: verify runs before push_keys.sh, so a fresh VM has none. Sourcing a
# missing file under set -e killed this script with rc=1 before the probe ran. Without keys the
# key-dependent check (the cage's GET /v1/models returning 200) is relaxed to "reachable"
# (200/401/403); every isolation check still runs.
if [[ -f "${PDRL_KEYS_FILE:-}" ]]; then
  set -a; . "$PDRL_KEYS_FILE"; set +a
else
  echo "no model keys on this VM (${PDRL_KEYS_FILE:-PDRL_KEYS_FILE unset}): skipping the key-injection check (api reachability only); push_keys.sh adds them before a paid run" >&2
fi
cd ~/pdrl/loop
"$PDRL_PY" -m pdrl_loop.sandbox.analog_tools probe --adapter "$ADAPTER" --repo "$PDRL_REPO" --out "$OUT"
