#!/bin/bash
# Teardown: shred the model-key env files on each VM, delete the project=pdrl-eval instances
# (all zones, disks auto-delete), leftover labelled disks, the fleet firewall rule(s), subnet and VPC.
#   bash teardown_all.sh            every live project=pdrl-eval VM, then the shared network
#   bash teardown_all.sh NAME ...   ONLY those VMs (and their leftover disks); the shared firewall,
#                                   subnet and VPC go only when no project=pdrl-eval VM is left
#                                   (another session's VM keeps its network and SSH rule)
# The full output goes to $PDRL_FLEET_STORE/teardown/<utc stamp>/teardown_all.log as well.
# Per VM the key file is shredded FIRST, with one explicit "KEYS <vm> result=..." line; a VM
# that answers but whose key file is not shredded makes the script fail (exit 1; it is still
# deleted, so its disk goes). A resource counts as deleted only when it is ABSENT on a re-list
# (one retry of the delete), never on the delete's exit code: on 2026-11-11 gcloud reported an
# error for a delete that had succeeded. Exit 0 only when every key line and every re-list is OK.
set -euo pipefail
source "$(dirname "$0")/common.sh"
OUT="$PDRL_FLEET_STORE/teardown/$(date -u +%Y%m%dT%H%M%SZ)"; mkdir -p "$OUT"
LOG="$OUT/teardown_all.log"

main() {
  set +e
  local VMS=("$@") NAMED=$# FAILED=0 n z fw LEFT INST
  echo "teardown_all $(date -u +%FT%TZ) args: ${*:-<every live project=pdrl-eval VM>}"
  # the instances to delete are listed FIRST, so every VM that is deleted (one without a local
  # .ip record included) gets its key-shred attempt and KEYS line before its delete
  INST="$(G compute instances list --filter="labels.project=pdrl-eval" --format="value(name,zone.basename())")" \
    || { echo "FAIL: cannot list instances"; return 1; }
  if [[ $NAMED -eq 0 ]]; then
    while read -r n z; do [[ -n "$n" ]] && VMS+=("$n"); done <<< "$INST"
  fi
  named() { local x; for x in ${VMS[@]+"${VMS[@]}"}; do [[ "$x" == "$1" ]] && return 0; done; return 1; }
  for n in ${VMS[@]+"${VMS[@]}"}; do
    echo "== keys on $n"
    shred_keys "$n" || FAILED=1
    [[ -f "$PDRL_VMS/$n.ip" ]] && vssh "$n" 'pkill -u pdrl -f cage_fwd.py; true' >/dev/null 2>&1 </dev/null
  done
  echo "== delete instances"
  while read -r n z <&4; do
    [[ -z "$n" ]] && continue
    if [[ $NAMED -gt 0 ]] && ! named "$n"; then echo "keep $n (not named)"; continue; fi
    # absence = the exact name in the deletion zone, WITHOUT the project label (a survivor that
    # lost its label still counts; a same-named VM in another zone does not); labels discover only
    _list_inst() { G compute instances list --zones="$z" --filter="name=$n" --format="value(name)"; }
    _del_inst() { G compute instances delete "$n" --zone "$z" --delete-disks=all; }
    if delete_until_absent "instance $n" _list_inst _del_inst; then
      [[ -f "$PDRL_VMS/$n.json" ]] && jq '. + {deleted_utc: (now|todate)}' "$PDRL_VMS/$n.json" > "$PDRL_VMS/$n.json.tmp" \
        && mv "$PDRL_VMS/$n.json.tmp" "$PDRL_VMS/$n.json"
    else
      FAILED=1
    fi
  done 4<<< "$INST"
  echo "== delete leftover disks"
  local DISKS
  DISKS="$(G compute disks list --filter="labels.project=pdrl-eval" --format="value(name,zone.basename())")" \
    || { echo "FAIL: cannot list disks"; return 1; }
  while read -r n z <&4; do
    [[ -z "$n" ]] && continue
    if [[ $NAMED -gt 0 ]] && ! named "$n"; then echo "keep disk $n (not named)"; continue; fi
    _list_disk() {  # zonal disk: its zone; a regional disk (no zone) stays visible everywhere
      if [[ -n "$z" ]]; then G compute disks list --zones="$z" --filter="name=$n" --format="value(name)"
      else G compute disks list --filter="name=$n" --format="value(name)"; fi
    }
    _del_disk() { G compute disks delete "$n" --zone "$z"; }
    delete_until_absent "disk $n" _list_disk _del_disk || FAILED=1
  done 4<<< "$DISKS"
  LEFT="$(G compute instances list --filter="labels.project=pdrl-eval" --format="value(name)")" \
    || { echo "FAIL: cannot re-list instances"; return 1; }
  LEFT="$(printf '%s\n' "$LEFT" | grep -c .)"
  if [[ $NAMED -gt 0 && "$LEFT" -gt 0 ]]; then
    echo "== keep firewall rules + network: $LEFT other project=pdrl-eval VM(s) still use them"
    return $FAILED
  fi
  echo "== delete firewall rules + network"
  local FWS
  FWS="$(G compute firewall-rules list --filter="network~pdrl-eval-net OR description~project=pdrl-eval OR name~^pdrl-eval" --format="value(name)")" \
    || { echo "FAIL: cannot list firewall rules"; return 1; }
  for fw in $FWS; do
    _list_fw() { G compute firewall-rules list --filter="name=$fw" --format="value(name)"; }
    _del_fw() { G compute firewall-rules delete "$fw"; }
    delete_until_absent "firewall $fw" _list_fw _del_fw || FAILED=1
  done
  _list_subnet() { G compute networks subnets list --regions="$PDRL_REGION" --filter="name=$PDRL_SUBNET" --format="value(name)"; }
  _del_subnet() { G compute networks subnets delete "$PDRL_SUBNET" --region "$PDRL_REGION"; }
  delete_until_absent "subnet $PDRL_SUBNET" _list_subnet _del_subnet || FAILED=1
  _list_net() { G compute networks list --filter="name=$PDRL_NET" --format="value(name)"; }
  _del_net() { G compute networks delete "$PDRL_NET"; }
  delete_until_absent "network $PDRL_NET" _list_net _del_net || FAILED=1
  return $FAILED
}

set +e
main "$@" 2>&1 | tee "$LOG"
RC=${PIPESTATUS[0]}
if [[ $RC -ne 0 ]]; then
  echo "teardown_all: FAILED (see FAIL / KEYS lines in $LOG)" >&2
else
  echo "teardown_all: ok (log $LOG)"
fi
exit "$RC"
