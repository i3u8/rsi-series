#!/bin/bash
# (Mac) $0 --fake-model dry run of the full loop with the smoke_v2 config on a VM, through the
# real launch_run / follow_run path, into a SEPARATE dry-run store so fake runs never mix with
# paid ones: Mac $PDRL_STORE/_dryrun_vm/<run_id>, VM /srv/pdrl-runs/_dryrun_vm/<run_id>.
# Fleet state (keys, VM records) stays in the paid store's _fleet_state.
#   bash dryrun_vm.sh eda
#   PDRL_ORACLE_DIR=<VM dir with oracle_<bench>.json from remote/oracle_all.py>  (optional, eda)
# AnalogCoder p23/p24 are excluded by default (src/pdrl_loop/adapters/exclusions.json).
set -uo pipefail
F="$(cd "$(dirname "$0")" && pwd)"
PAID_STORE="${PDRL_STORE:-$HOME/pdrl-runs}"
export PDRL_STATE="${PDRL_STATE:-$PAID_STORE/_fleet_state}"
export PDRL_FLEET_STORE="$PAID_STORE/_fleet" PDRL_EXT_SRC="${PDRL_EXT_SRC:-$PAID_STORE/_ext_bench_root}"
export PDRL_STORE="$PAID_STORE/_dryrun_vm"
export PDRL_REMOTE_RUNS="/srv/pdrl-runs/_dryrun_vm"
LOG="$PDRL_STORE/_logs"; mkdir -p "$LOG"
one() {  # vm adapter [run args...]
  local vm="$1" ad="$2"; shift 2
  local tag rid frc try
  tag="$(echo "$ad" | tr ':/' '__')"
  rid="$(bash "$F/launch_run.sh" "$vm" "$ad" --cap-usd 0 --fake-model --config smoke_v2 "$@" 2>>"$LOG/$tag.launch.err" | tail -1)"
  echo "$(date -u +%FT%TZ) launched $ad on $vm -> $rid"
  # follow_run exits 2 when the ssh stream drops before PDRL_RUN_END (it says: run it again);
  # re-follow a bounded number of times. Capture rc BEFORE any $(...) in the echo resets $?.
  for try in 1 2 3; do
    bash "$F/follow_run.sh" "$vm" "$rid" >> "$LOG/$rid.follow.log" 2>&1 && frc=0 || frc=$?
    [[ $frc -eq 2 ]] || break
    echo "$(date -u +%FT%TZ) follow stream lost for $rid (attempt $try/3); re-following"
  done
  echo "$(date -u +%FT%TZ) follow rc=$frc $rid status=$(jq -r .status "$PDRL_STORE/$rid/manifest.json" 2>/dev/null) stages=$(jq -c .stages_done "$PDRL_STORE/$rid/manifest.json" 2>/dev/null)"
}
case "${1:-}" in
  eda) for b in analogcoder; do
         one pdrl-eda "ext:$b" ${PDRL_ORACLE_DIR:+--oracle-run "$PDRL_ORACLE_DIR/oracle_$b.json"}
       done ;;
  *)   echo "usage: bash dryrun_vm.sh eda" >&2; exit 2 ;;
esac
