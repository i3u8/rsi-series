#!/bin/bash
# Follow a VM run and pull its run dir to the Mac after EVERY stage (event driven: it reads
# the run's stage_markers.log through one ssh `tail -F`; no polling). On PDRL_RUN_END it does
# the final pull, appends the run to $PDRL_STORE/index.jsonl, and exits 0.
# If the stream drops first (network blip, ssh keepalive timeout), it RE-FOLLOWS on its own:
# a new `tail -F` that starts after the last marker line already seen (no stage is synced twice),
# after a backoff that doubles from PDRL_FOLLOW_BACKOFF_S (15 s) up to PDRL_FOLLOW_BACKOFF_MAX_S
# (300 s). It gives up after PDRL_FOLLOW_MAX_TRIES (8) drops in a row with no new marker, or once
# PDRL_FOLLOW_MAX_WALL_S (6 h, longer than the VM's 4 h deadman) have passed; then it makes the
# final pull and exits 2 (VM gone or unreachable: check it, then run this again).
# Every exit path ends with one sync_run.sh pull.
# With PDRL_TRACKER_OUT=<file.json> it also refreshes that live tracker after every pull
# (`pdrl_loop tracker`, $0, read-only on the run dir; PDRL_TRACKER_LABEL names the entry,
# default the run id). A tracker failure is a warning, never a follower failure.
#   bash follow_run.sh NAME RUN_ID
set -euo pipefail
source "$(dirname "$0")/common.sh"
NAME="${1:?name}"; RUN_ID="${2:?run id}"
HERE="$(dirname "$0")"
MAX_TRIES="${PDRL_FOLLOW_MAX_TRIES:-8}"
MAX_WALL="${PDRL_FOLLOW_MAX_WALL_S:-21600}"
BACKOFF="${PDRL_FOLLOW_BACKOFF_S:-15}"
BACKOFF_MAX="${PDRL_FOLLOW_BACKOFF_MAX_S:-300}"
BACKOFF0="$BACKOFF"
START=$SECONDS
track() {  # refresh the live tracker (only with PDRL_TRACKER_OUT)
  [[ -n "${PDRL_TRACKER_OUT:-}" ]] || return 0
  bash "$PDRL_ROOT/scripts/run_env.sh" tracker --run "${PDRL_TRACKER_LABEL:-$RUN_ID}=$PDRL_STORE/$RUN_ID" \
    --out "$PDRL_TRACKER_OUT" >/dev/null || echo "WARN: tracker refresh failed ($PDRL_TRACKER_OUT)" >&2
}
SEEN=0        # marker lines already handled (a re-follow starts at line SEEN+1)
END=""
DROPS=0       # stream drops in a row without a new marker line
while :; do
  GOT=0
  exec 3< <(vssh "$NAME" "tail -n +$((SEEN + 1)) -F $PDRL_REMOTE_RUNS/$RUN_ID/stage_markers.log 2>/dev/null")
  TAIL_PID="${!:-}"   # (bash < 4.4 does not set $! for a process substitution)
  while IFS= read -r line <&3; do
    SEEN=$((SEEN + 1)); GOT=1
    echo "$(date -u +%FT%TZ) $line"
    case "$line" in
      PDRL_STAGE_DONE*) bash "$HERE/sync_run.sh" "$NAME" "$RUN_ID" "$line" || echo "WARN: pull failed after: $line"; track ;;
      PDRL_RUN_END*) END="$line"; break ;;
    esac
  done
  if [[ -n "$TAIL_PID" ]]; then kill "$TAIL_PID" 2>/dev/null || true; fi
  exec 3<&-
  [[ -n "$END" ]] && break
  if [[ $GOT -eq 1 ]]; then DROPS=0; BACKOFF="$BACKOFF0"; fi
  DROPS=$((DROPS + 1))
  ELAPSED=$((SECONDS - START))
  if (( DROPS >= MAX_TRIES )) || (( ELAPSED + BACKOFF >= MAX_WALL )); then
    echo "$(date -u +%FT%TZ) follow: giving up after $DROPS drop(s) in a row, ${ELAPSED}s elapsed" >&2
    break
  fi
  echo "$(date -u +%FT%TZ) follow: stream lost after $SEEN marker line(s) (drop $DROPS/$MAX_TRIES); re-following in ${BACKOFF}s" >&2
  bash "$HERE/sync_run.sh" "$NAME" "$RUN_ID" "stream lost, re-follow $DROPS" >/dev/null 2>&1 || true
  sleep "$BACKOFF"
  BACKOFF=$(( BACKOFF * 2 > BACKOFF_MAX ? BACKOFF_MAX : BACKOFF * 2 ))
done
bash "$HERE/sync_run.sh" "$NAME" "$RUN_ID" "${END:-stream lost}" || true
track
if [[ -n "$END" ]]; then
  bash "$PDRL_ROOT/scripts/run_env.sh" index-append --run-dir "$PDRL_STORE/$RUN_ID" --index "$PDRL_STORE/index.jsonl"
  exit 0
fi
echo "follower lost the stream before PDRL_RUN_END; re-run: bash $0 $NAME $RUN_ID" >&2
exit 2
