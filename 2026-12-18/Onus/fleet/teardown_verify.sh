#!/bin/bash
set -euo pipefail
source "$(dirname "$0")/common.sh"
set +e
echo '$ gcloud compute instances list --filter="labels.project=pdrl-eval"'
G compute instances list --filter="labels.project=pdrl-eval" --format="table(name,zone.basename(),status,labels)" 2>&1; echo "rc=$?"
echo '$ gcloud compute disks list --filter="labels.project=pdrl-eval OR name~pdrl"'
G compute disks list --filter="labels.project=pdrl-eval OR name~pdrl" --format="table(name,zone.basename(),labels)" 2>&1; echo "rc=$?"
echo '$ gcloud compute firewall-rules list --filter="name~pdrl OR network~pdrl-eval-net OR description~project=pdrl-eval"'
G compute firewall-rules list --filter="name~pdrl OR network~pdrl-eval-net OR description~project=pdrl-eval" --format="table(name,network.basename(),description)" 2>&1; echo "rc=$?"
echo '$ gcloud compute networks list --filter="name~pdrl"'
G compute networks list --filter="name~pdrl" --format="table(name)" 2>&1; echo "rc=$?"
echo '$ gcloud compute networks subnets list --filter="name~pdrl OR network~pdrl-eval-net"'
G compute networks subnets list --filter="name~pdrl OR network~pdrl-eval-net" --format="table(name,region.basename(),ipCidrRange)" 2>&1; echo "rc=$?"
echo '$ gcloud compute addresses/snapshots/images list --filter="labels.project=pdrl-eval OR name~pdrl"'
G compute addresses list --filter="labels.project=pdrl-eval OR name~pdrl" --format="value(name)" 2>&1; echo "addresses rc=$?"
G compute snapshots list --filter="labels.project=pdrl-eval OR name~pdrl" --format="value(name)" 2>&1; echo "snapshots rc=$?"
G compute images list --no-standard-images --filter="labels.project=pdrl-eval OR name~pdrl" --format="value(name)" 2>&1; echo "images rc=$?"
