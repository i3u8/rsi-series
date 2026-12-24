#!/bin/bash
# Create the fleet: pdrl-eda (n2-standard-16), 100 GB pd-ssd,
# on-demand, trying us-west1 zones in order until one has capacity.
set -uo pipefail
F="$(dirname "$0")"
mk() {  # name kind type
  for z in us-west1-b us-west1-a us-west1-c; do
    if bash "$F/create_vm.sh" "$1" "$2" "$3" "$z" 100; then echo "CREATED $1 in $z"; return 0; fi
    echo "create $1 failed in $z; trying next zone"
  done
  return 1
}
mk pdrl-eda eda n2-standard-16 || exit 1
