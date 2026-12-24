#!/bin/bash
# Remove the fleet firewall rule, subnet and VPC (run after delete_vm.sh for every VM).
set -euo pipefail
source "$(dirname "$0")/common.sh"
G compute firewall-rules delete "$PDRL_FW_SSH" || true
G compute networks subnets delete "$PDRL_SUBNET" --region "$PDRL_REGION" || true
G compute networks delete "$PDRL_NET" || true
G compute firewall-rules list --filter="network~$PDRL_NET" --format="value(name)"
