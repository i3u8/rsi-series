#!/bin/bash
# Create ONE on-demand Ubuntu 24.04 VM for the PD-RL smoke (spot quota is 0).
#   bash create_vm.sh NAME eda [MACHINE_TYPE] [ZONE] [DISK_GB]
#   MACHINE_TYPE defaults to $PDRL_MACHINE_TYPE, else n2-standard-8; runs with parallel tries
#   (pdrl_loop --parallel N) want more cores, e.g. n2-standard-32 for 16 tries
# - the configured fleet service account only ($PDRL_ACCOUNT, G wrapper); labels project=pdrl-eval,purpose=smoke,kind=<kind>
# - the VM gets NO service account and NO scopes (it holds no cloud credential)
# - SSH: a dedicated fleet key in instance metadata for user pdrl; project-wide keys blocked
# - dead-man switches: startup script `shutdown -h +240` on every boot, plus GCE
#   --max-run-duration=4h --instance-termination-action=DELETE (set PDRL_MAX_RUN_DURATION= to skip)
set -euo pipefail
source "$(dirname "$0")/common.sh"
NAME="${1:?name}"; KIND="${2:?eda}"
case "$KIND" in eda) ;; *) echo "kind must be eda" >&2; exit 2;; esac
MT="${3:-${PDRL_MACHINE_TYPE:-n2-standard-8}}"; ZONE="${4:-$PDRL_ZONE}"; DISK="${5:-100}"; DISK_TYPE="${PDRL_DISK_TYPE:-pd-ssd}"
ensure_key
PUB="$(cat "$KEY.pub")"
SU="$(mktemp)"; SK="$(mktemp)"; CREATED=0
# A VM this attempt created but could not finish (labels, describe, record) is deleted again, so a
# retry in another zone (create_fleet.sh) never leaves an unrecorded VM behind. Only this VM.
cleanup() {
  local rc=$?
  rm -f "$SU" "$SK"
  if [[ $rc -ne 0 && $CREATED -eq 1 ]]; then
    echo "create_vm: $NAME was created in $ZONE but setup failed (rc=$rc); deleting it" >&2
    G compute instances delete "$NAME" --zone "$ZONE" --delete-disks=all || true
  fi
  exit $rc
}
trap cleanup EXIT
echo "$PDRL_RUN_USER:$PUB" > "$SK"
cat > "$SU" <<SU
#!/bin/bash
# pdrl dead-man switch: power off ${PDRL_DEADMAN_MIN} min after every boot.
shutdown -h +${PDRL_DEADMAN_MIN} "pdrl dead-man switch" || true
SU
EXTRA=()
if [[ -n "$PDRL_MAX_RUN_DURATION" ]]; then
  EXTRA+=(--max-run-duration="$PDRL_MAX_RUN_DURATION" --instance-termination-action=DELETE)
fi
G compute instances create "$NAME" --zone "$ZONE" --machine-type "$MT" \
  --provisioning-model=STANDARD --maintenance-policy=MIGRATE ${EXTRA[@]+"${EXTRA[@]}"} \
  --image-family=ubuntu-2404-lts-amd64 --image-project=ubuntu-os-cloud \
  --boot-disk-size="${DISK}GB" --boot-disk-type="$DISK_TYPE" \
  --network="$PDRL_NET" --subnet="$PDRL_SUBNET" --tags="$PDRL_NET_TAG" \
  --no-service-account --no-scopes \
  --labels="$PDRL_LABELS,kind=$KIND" \
  --metadata=block-project-ssh-keys=TRUE \
  --metadata-from-file=startup-script="$SU",ssh-keys="$SK"
CREATED=1
G compute disks add-labels "$NAME" --zone "$ZONE" --labels="$PDRL_LABELS,kind=$KIND"
IP="$(G compute instances describe "$NAME" --zone "$ZONE" --format='value(networkInterfaces[0].accessConfigs[0].natIP)')"
IMG="$(G compute disks describe "$NAME" --zone "$ZONE" --format='value(sourceImage.basename())')"
echo "$IP" > "$PDRL_VMS/$NAME.ip"
# GCE reuses ephemeral IPs: a key pinned for an earlier (deleted) VM on this IP would fail strict
# checking. The VM was created just above, so drop any old pin and let accept-new learn the new key.
[[ -f "$KNOWN" ]] && ssh-keygen -R "$IP" -f "$KNOWN" >/dev/null 2>&1 || true
jq -n --arg name "$NAME" --arg zone "$ZONE" --arg mt "$MT" --arg kind "$KIND" --arg ip "$IP" --arg img "$IMG" \
  --arg disk "$DISK" --arg dtype "$DISK_TYPE" --arg net "$PDRL_NET/$PDRL_SUBNET" --arg labels "$PDRL_LABELS,kind=$KIND" --arg t "$(date -u +%FT%TZ)" \
  --arg deadman "shutdown -h +$PDRL_DEADMAN_MIN on boot; max-run-duration=${PDRL_MAX_RUN_DURATION:-off} (DELETE)" \
  '{name:$name, zone:$zone, machine_type:$mt, kind:$kind, ip:$ip, image:$img, disk_gb:($disk|tonumber), disk_type:$dtype, network:$net, ssh_firewall:"'"$PDRL_FW_SSH"'",
    labels:$labels, provisioning:"STANDARD (on-demand)", created_utc:$t, dead_man:$deadman,
    service_account:"none (no scopes)", ssh_user:"pdrl"}' > "$PDRL_VMS/$NAME.json"
cat "$PDRL_VMS/$NAME.json"
