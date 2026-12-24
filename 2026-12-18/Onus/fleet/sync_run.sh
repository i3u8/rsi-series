#!/bin/bash
# One-off pull of a VM run dir into the Mac run store (safe to repeat; never deletes on the Mac).
#   bash sync_run.sh NAME RUN_ID [reason]
set -euo pipefail
source "$(dirname "$0")/common.sh"
NAME="${1:?name}"; RUN_ID="${2:?run id}"; WHY="${3:-manual}"
mkdir -p "$PDRL_STORE/$RUN_ID"
set +e
rsync -a -e "$RSYNC_E" "$(remote "$NAME"):$PDRL_REMOTE_RUNS/$RUN_ID/" "$PDRL_STORE/$RUN_ID/"
rc=$?
set -e
echo "{\"t\":\"$(date -u +%FT%TZ)\",\"vm\":\"$NAME\",\"rc\":$rc,\"after\":\"$WHY\"}" >> "$PDRL_STORE/$RUN_ID/mac_sync.jsonl"
exit $rc
