#!/bin/bash
# (Mac) $0 verification of pdrl-eda: versions, the cage isolation probe per EDA adapter, the analog
# cage tool probe (analogcoder), the reference oracle on every candidate task per
# dataset (remote/oracle_all.py) and the AnalogCoder gold diagnosis. No model call.
# Records: $PDRL_FLEET_STORE/verify/pdrl-eda-<utc>/ (VM copies under /srv/pdrl-runs/_oracle_all etc.).
#   bash verify_eda.sh [NAME]     (default pdrl-eda; run after provision_vm.sh)
# Exit 0 only when every step passed; otherwise 1, after a closing "verify_eda: FAILED ..." line
# naming each failed step (a grade-parallel pass whose verdicts differ from the serial pass counts;
# a failed record sync counts; the per-adapter cage_check.sh record sync stays best effort).
# A failed ship_code exits 3 before any step.
# Model keys are not needed (verify runs before push_keys.sh; the cage probes skip the key check).
set -uo pipefail
source "$(dirname "$0")/common.sh"
set +e
N="${1:-pdrl-eda}"; T=$(date -u +%Y%m%dT%H%M%SZ); OUTD="$PDRL_FLEET_STORE/verify/$N-$T"; mkdir -p "$OUTD"
F="$PDRL_FLEET"
FAILED=()
# step NAME RC: record a failed step (non-zero RC) for the closing summary
step() { [[ "$2" -eq 0 ]] || FAILED+=("$1 rc=$2"); }
ship_code "$N" || { echo "verify_eda: ship_code failed (rc=$?); not verifying stale code on $N" >&2; exit 3; }   # the loop + adapters (src/) and remote scripts (incl. oracle_all.py) from this checkout
vssh "$N" 'bash ~/pdrl/fleet/remote/versions.sh' > "$OUTD/versions.json"; rc=$?; echo "versions rc=$rc"; step versions $rc
for a in analogcoder; do
  bash "$F/cage_check.sh" "$N" "ext:$a" > "$OUTD/cage_check_$a.log" 2>&1; rc=$?; echo "cage_check $a rc=$rc"; step "cage_check $a" $rc
done
for a in analogcoder; do
  R="$PDRL_REMOTE_RUNS/_cage_tools/$a-$T"
  vssh "$N" "bash ~/pdrl/fleet/remote/cage_tools_probe.sh ext:$a $R" > "$OUTD/cage_tools_$a.log" 2>&1; rc=$?; echo "cage_tools $a rc=$rc"; step "cage_tools $a" $rc
  mkdir -p "$OUTD/cage_tools_$a"; rsync -a -e "$RSYNC_E" --exclude ws --exclude task "$(remote "$N"):$R/" "$OUTD/cage_tools_$a/"; step "sync cage_tools $a" $?
done
# analogcoder grades one at a time whatever --workers says (GRADE_CONCURRENCY; the
# serial reference); the grade-parallel pass below re-checks them with nproc slots
R="$PDRL_REMOTE_RUNS/_oracle_all/$T"
for a in analogcoder; do
  vssh "$N" "source ~/pdrl/box_env.sh && cd ~/pdrl/loop && \$PDRL_PY ~/pdrl/fleet/remote/oracle_all.py ext:$a $R --workers 12" > "$OUTD/oracle_$a.log" 2>&1
  rc=$?; step "oracle $a" $rc
  echo "oracle $a rc=$rc $(tail -1 "$OUTD/oracle_$a.log" | cut -c1-400)"
done
# Grade-parallel re-check (runs with --parallel grade analogcoder through nproc host-wide
# slots, one OpenMP thread per grader): the same oracle again with --grade-slots = the VM's nproc,
# compared task by task with the serial pass above. A paid parallel run needs
# "verdicts_identical=true" for its benchmark (run_experiment.sh refuses to launch otherwise).
for a in analogcoder; do
  vssh "$N" "source ~/pdrl/box_env.sh && cd ~/pdrl/loop && \$PDRL_PY ~/pdrl/fleet/remote/oracle_all.py ext:$a $R/grade_parallel --grade-slots \$(nproc) --compare-to $R/oracle_$a.json" > "$OUTD/oracle_grade_parallel_$a.log" 2>&1
  rc=$?
  ident="$(tail -1 "$OUTD/oracle_grade_parallel_$a.log" | grep -o '"verdicts_identical": [a-z]*' | sed 's/.*: //')"
  step "grade_parallel $a" $rc
  [[ $rc -ne 0 || "$ident" == true ]] || FAILED+=("grade_parallel $a verdicts_identical=${ident:-unknown}")
  echo "grade_parallel $a rc=$rc verdicts_identical=${ident:-unknown} $(tail -1 "$OUTD/oracle_grade_parallel_$a.log" | cut -c1-400)"
done
mkdir -p "$OUTD/oracle"; rsync -a -e "$RSYNC_E" --exclude 'work_*' "$(remote "$N"):$R/" "$OUTD/oracle/"; step "sync oracle" $?
ORACLE_DIR="$R"   # R is reused below; keep the oracle dir for the closing hint
R="$PDRL_REMOTE_RUNS/_ac_diag/$T"
vssh "$N" "bash ~/pdrl/fleet/remote/cage_analogcoder_diag.sh $R p19 p23 p24 p6" > "$OUTD/ac_diag.log" 2>&1; rc=$?; echo "ac_diag rc=$rc"; step ac_diag $rc
mkdir -p "$OUTD/ac_diag"; rsync -a -e "$RSYNC_E" "$(remote "$N"):$R/" "$OUTD/ac_diag/"; step "sync ac_diag" $?
echo "OUTD=$OUTD"
echo "oracle files for dryrun_vm.sh / --oracle-run: PDRL_ORACLE_DIR=$ORACLE_DIR"
if [[ ${#FAILED[@]} -gt 0 ]]; then
  echo "verify_eda: FAILED ${#FAILED[@]} step(s): $(IFS=';'; echo "${FAILED[*]}") (logs: $OUTD)"
  exit 1
fi
echo "verify_eda: all steps passed"
