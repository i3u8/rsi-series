#!/bin/bash
# Everything labelled project=pdrl-eval in the project (instances + disks), read-only.
set -euo pipefail
source "$(dirname "$0")/common.sh"
echo "== instances (labels.project=pdrl-eval)"
G compute instances list --filter="labels.project=pdrl-eval" \
  --format="table(name,zone.basename(),status,machineType.basename(),scheduling.provisioningModel,labels)"
echo "== disks (labels.project=pdrl-eval or name ~ pdrl)"
G compute disks list --filter="labels.project=pdrl-eval OR name~pdrl" --format="table(name,zone.basename(),sizeGb,users.basename())"
