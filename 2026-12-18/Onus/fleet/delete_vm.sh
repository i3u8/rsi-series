#!/bin/bash
# Tear down ONE VM: shred the key file on it first (one explicit "KEYS <vm> result=..." line),
# then delete the instance (boot disk auto-deletes) until it is ABSENT on a re-list (one retry;
# the delete's exit code alone is not trusted), then list anything still labelled project=pdrl-eval.
# Full output: $PDRL_FLEET_STORE/teardown/<utc stamp>/delete_vm_<NAME>.log. Exit 1 when the VM
# answered but its key file was not shredded (the VM is still deleted) or it is still listed.
#   bash delete_vm.sh NAME
set -euo pipefail
source "$(dirname "$0")/common.sh"
NAME="${1:?name}"; ZONE="$(vm_zone "$NAME")"
OUT="$PDRL_FLEET_STORE/teardown/$(date -u +%Y%m%dT%H%M%SZ)"; mkdir -p "$OUT"
LOG="$OUT/delete_vm_$NAME.log"

main() {
  set +e
  local FAILED=0
  echo "delete_vm $NAME (zone $ZONE) $(date -u +%FT%TZ)"
  shred_keys "$NAME" || FAILED=1
  # absence = the exact name in its zone, WITHOUT the project label (a VM that lost its label
  # is still a VM); the label filter is for discovery only
  _list_inst() { G compute instances list --zones="$ZONE" --filter="name=$NAME" --format="value(name)"; }
  _del_inst() { G compute instances delete "$NAME" --zone "$ZONE" --delete-disks=all; }
  if delete_until_absent "instance $NAME" _list_inst _del_inst </dev/null; then
    jq '. + {deleted_utc: (now|todate)}' "$PDRL_VMS/$NAME.json" > "$PDRL_VMS/$NAME.json.tmp" \
      && mv "$PDRL_VMS/$NAME.json.tmp" "$PDRL_VMS/$NAME.json"
  else
    FAILED=1
  fi
  bash "$(dirname "$0")/list.sh"
  return $FAILED
}

set +e
main 2>&1 | tee "$LOG"
RC=${PIPESTATUS[0]}
[[ $RC -eq 0 ]] || echo "delete_vm: FAILED (see FAIL / KEYS lines in $LOG)" >&2
exit "$RC"
