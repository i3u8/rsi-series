#!/bin/bash
# $0 Linux cage preflight on a VM for one EDA adapter; the record lands in
# $PDRL_STORE/_cage_checks/<vm>/<adapter>-<utc>/cage_check.json.
#   bash cage_check.sh NAME ext:analogcoder
set -euo pipefail
source "$(dirname "$0")/common.sh"
NAME="${1:?name}"; ADAPTER="${2:?adapter}"
TAG="$(echo "$ADAPTER" | tr ':/' '__')-$(date -u +%Y%m%dT%H%M%SZ)"
RDIR="$PDRL_REMOTE_RUNS/_cage_checks/$TAG"
set +e
vssh "$NAME" "bash ~/pdrl/fleet/remote/cage_check.sh $ADAPTER $RDIR"
rc=$?
set -e
mkdir -p "$PDRL_STORE/_cage_checks/$NAME/$TAG"
rsync -a -e "$RSYNC_E" --exclude ws --exclude 'task/agent_cli/tmp' "$(remote "$NAME"):$RDIR/" "$PDRL_STORE/_cage_checks/$NAME/$TAG/" || true
echo "record: $PDRL_STORE/_cage_checks/$NAME/$TAG/cage_check.json (rc=$rc)"
exit $rc
