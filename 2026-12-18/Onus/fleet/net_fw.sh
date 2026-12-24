#!/bin/bash
# Dedicated VPC + SSH firewall for the PD-RL fleet (idempotent). The project's `default`
# network allows SSH from 0.0.0.0/0, so the fleet does NOT use it: VMs sit on pdrl-eval-net,
# whose only ingress rule is tcp:22 from this Mac's public IP (/32), on target tag pdrl-eval.
# Networks/firewalls take no labels: the label set is put in their description.
#   bash net_fw.sh [MAC_IP]
set -euo pipefail
source "$(dirname "$0")/common.sh"
IP="${1:-$(curl -fsS https://api.ipify.org)}"
[[ "$IP" =~ ^[0-9]+\.[0-9]+\.[0-9]+\.[0-9]+$ ]] || { echo "bad ip: $IP" >&2; exit 2; }
DESC="labels: $PDRL_LABELS"
G compute networks describe "$PDRL_NET" --format='value(name)' >/dev/null 2>&1 \
  || G compute networks create "$PDRL_NET" --subnet-mode=custom --description="$DESC"
G compute networks subnets describe "$PDRL_SUBNET" --region "$PDRL_REGION" --format='value(name)' >/dev/null 2>&1 \
  || G compute networks subnets create "$PDRL_SUBNET" --network "$PDRL_NET" --region "$PDRL_REGION" \
       --range "$PDRL_SUBNET_RANGE" --description="$DESC"
if G compute firewall-rules describe "$PDRL_FW_SSH" --format='value(name)' >/dev/null 2>&1; then
  G compute firewall-rules update "$PDRL_FW_SSH" --source-ranges="$IP/32" --description="$DESC; ssh from mac $IP"
else
  G compute firewall-rules create "$PDRL_FW_SSH" --network "$PDRL_NET" --direction INGRESS --action ALLOW \
    --rules tcp:22 --source-ranges="$IP/32" --target-tags="$PDRL_NET_TAG" --priority 1000 \
    --description="$DESC; ssh from mac $IP"
fi
G compute firewall-rules list --filter="network~$PDRL_NET" \
  --format="table(name,direction,sourceRanges.list(),allowed[].map().firewall_rule().list(),targetTags.list())"
echo "$IP" > "$PDRL_FLEET_STORE/mac_ip.txt"
