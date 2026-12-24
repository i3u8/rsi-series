#!/bin/bash
# (VM) One loop run, detached by the caller (setsid nohup ... </dev/null &). Keys are loaded
# from the mode-600 file into THIS process env only (never echoed); the agent CLI only ever
# sees a placeholder (Linux cage inject mode). Output: $PDRL_RUNS_ROOT/<run_id>/console.log.
#   bash run_detached.sh RUN_ID ADAPTER [pdrl_loop run args...]
set -uo pipefail
RUN_ID="${1:?run id}"; ADAPTER="${2:?adapter}"; shift 2
source ~/pdrl/box_env.sh
# the launch's run store (launch_run.sh passes it; default the box's PDRL_RUNS_ROOT)
export PDRL_RUNS_ROOT="${PDRL_RUN_STORE:-$PDRL_RUNS_ROOT}"
# the launch's own code dir (launch_run.sh: ~/pdrl/code/<hash>-.../, never rewritten after the
# launch). The run imports, and records the repo sha of, THAT dir only, never the shared
# ~/pdrl/{loop,fleet} that provision/verify re-sync. Unset (an older launcher): the shared layout.
CODE="${PDRL_CODE_DIR:-$HOME/pdrl}"
if [ -n "${PDRL_CODE_DIR:-}" ]; then
  [ -d "$CODE/loop" ] || { echo "PDRL_CODE_DIR has no loop/: $CODE" >&2; exit 3; }
  export PDRL_REPO="$CODE" PYTHONPATH="$CODE/loop"
  if [ -f "$CODE/repo_env.sh" ]; then . "$CODE/repo_env.sh"; fi
fi
set -a; . "$PDRL_KEYS_FILE"; set +a
[ -n "${OPEN_AI_API:-}" ] && [ -z "${OPENAI_API_KEY:-}" ] && export OPENAI_API_KEY="$OPEN_AI_API"
mkdir -p "$PDRL_RUNS_ROOT/$RUN_ID"
cd "$CODE/loop" || exit 3
echo "launch $(date -u +%FT%TZ) $RUN_ID $ADAPTER code=$CODE $*"
"$PDRL_PY" -m pdrl_loop run --run-id "$RUN_ID" --adapter "$ADAPTER" --runs-root "$PDRL_RUNS_ROOT" \
  --repo "$PDRL_REPO" --keys-from-env --no-index "$@"
rc=$?
echo "exit $rc $(date -u +%FT%TZ)"
# a crash before the tracker existed still leaves an end marker for the Mac follower
grep -q '^PDRL_RUN_END' "$PDRL_RUNS_ROOT/$RUN_ID/stage_markers.log" 2>/dev/null \
  || echo "PDRL_RUN_END crashed-before-tracker rc=$rc $(date -u +%FT%TZ)" >> "$PDRL_RUNS_ROOT/$RUN_ID/stage_markers.log"
exit $rc
