#!/bin/bash
set -euo pipefail
source "$(dirname "$0")/common.sh"
NAME="${1:?name}"; T="$(date -u +%Y%m%dT%H%M%SZ)"
rsync "${RSYNC_CODE[@]}" -e "$RSYNC_E" "$PDRL_FLEET/remote/" "$(remote "$NAME"):pdrl/fleet/remote/"
set +e
vssh "$NAME" "source ~/pdrl/box_env.sh; set -a; . \$PDRL_KEYS_FILE; set +a; cd ~; \$PDRL_PY ~/pdrl/fleet/remote/api_preflight.py /srv/pdrl-runs/_preflight/$T"
rc=$?  # non-zero when any transport failed; the record is still pulled
set -e
mkdir -p "$PDRL_STORE/_preflight/$NAME"
rsync -a -e "$RSYNC_E" "$(remote "$NAME"):/srv/pdrl-runs/_preflight/$T" "$PDRL_STORE/_preflight/$NAME/"
echo "preflight record: $PDRL_STORE/_preflight/$NAME/$T/preflight.json (rc=$rc)"
exit $rc
