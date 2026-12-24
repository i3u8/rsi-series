#!/bin/bash
# Write $PDRL_STORE/_fleet/fleet.json from the per-VM records + a live (read-only) describe.
set -euo pipefail
source "$(dirname "$0")/common.sh"
OUT="$PDRL_FLEET_STORE/fleet.json"; TMP="$(mktemp)"; echo '[]' > "$TMP"
for ipf in "$PDRL_VMS"/*.ip; do
  j="${ipf%.ip}.json"; [ -f "$j" ] || continue
  n="$(jq -r .name "$j")"; z="$(jq -r .zone "$j")"
  live="$(G compute instances describe "$n" --zone "$z" --format=json 2>/dev/null \
    | jq -c '{status, labels, tags:.tags.items, provisioning:.scheduling.provisioningModel,
              max_run_duration:.scheduling.maxRunDuration, termination_action:.scheduling.instanceTerminationAction,
              nat_ip:.networkInterfaces[0].accessConfigs[0].natIP, network:(.networkInterfaces[0].network|split("/")|last),
              service_accounts:(.serviceAccounts // [])}' || echo '{"status":"NOT_FOUND"}')"
  extra="{}"; [ -f "$PDRL_VMS/$n.verify.json" ] && extra="$(jq -c '{verify:.}' "$PDRL_VMS/$n.verify.json")"
  jq --slurpfile r "$j" --argjson live "$live" --argjson extra "$extra" '. + [$r[0] + {live:$live} + $extra]' "$TMP" > "$TMP.2" && mv "$TMP.2" "$TMP"
done
FW="$(G compute firewall-rules describe "$PDRL_FW_SSH" --format=json 2>/dev/null | jq -c '{name, network:(.network|split("/")|last), sourceRanges, allowed, targetTags, description}' || echo null)"
jq -n --slurpfile vms "$TMP" --argjson fw "$FW" --arg t "$(date -u +%FT%TZ)" --arg acct "$PDRL_ACCOUNT" \
  --arg proj "$PDRL_PROJECT" --arg region "$PDRL_REGION" --arg labels "$PDRL_LABELS" \
  --arg cmdlog "$CMDLOG" --arg net "$PDRL_NET/$PDRL_SUBNET" \
  '{updated_utc:$t, account:$acct, project:$proj, region:$region, labels:$labels, network:$net,
    ssh_firewall:$fw, gcloud_command_log:$cmdlog, vms:$vms[0]}' > "$OUT"
rm -f "$TMP"; echo "$OUT"
