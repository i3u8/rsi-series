#!/bin/bash
# (VM) $0 Linux cage preflight for one EDA adapter through the real bare driver. Keys are
# loaded so the cage's free GET /v1/models proves the key injection; no model call is made.
#   bash cage_check.sh ADAPTER OUT_DIR
set -euo pipefail
ADAPTER="${1:?adapter}"; OUT="${2:?out}"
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
"$PDRL_PY" -m pdrl_loop cage-check --adapter "$ADAPTER" --repo "$PDRL_REPO" --out "$OUT"
