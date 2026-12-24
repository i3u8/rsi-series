#!/bin/bash
# Final pull of every VM run-store entry into the Mac store + per-dir file-count verification.
# Where each /srv/pdrl-runs/<D> goes on the Mac (common.sh store_dest):
#   _dryrun_vm (fake-run store of dryrun_vm.sh)   -> $PDRL_STORE/_dryrun_vm/            (run dirs merged)
#   any other _* (cage checks, oracles, probes...) -> $PDRL_STORE/<D>/<vm name>/
#   a run dir whose manifest says fake_model true  -> $PDRL_STORE/_dryrun_vm/<D>
#   a paid run dir                                  -> $PDRL_STORE/<D>
#   bash teardown_sync.sh [NAME ...]               (default: every live project=pdrl-eval VM)
set -euo pipefail
source "$(dirname "$0")/common.sh"
OUT="$PDRL_FLEET_STORE/teardown/$(date -u +%Y%m%dT%H%M%SZ)"; mkdir -p "$OUT"   # one dir per teardown (no clobbering)
set +e
VMS=("$@")
if [[ ${#VMS[@]} -eq 0 ]]; then
  # the live instances themselves, NOT live_vms (which skips a VM with no local .ip record):
  # teardown_all.sh deletes every labelled instance, so a skipped VM would lose its data
  listing="$(G compute instances list --filter="labels.project=pdrl-eval" --format="value(name)")" \
    || { echo "teardown_sync: cannot list the live VMs (gcloud rc=$?); do not delete any VM yet" >&2; exit 1; }
  for n in $listing; do VMS+=("$n"); done
fi
[[ ${#VMS[@]} -gt 0 ]] || { echo "no live VMs to sync"; exit 0; }
for NAME in "${VMS[@]}"; do
  [[ -f "$PDRL_VMS/$NAME.ip" ]] || { echo "$NAME NOT_SYNCED: no $PDRL_VMS/$NAME.ip record"; continue; }
  dirs="$(vssh "$NAME" "ls $PDRL_REMOTE_RUNS")" || { echo "$NAME NOT_SYNCED: cannot list $PDRL_REMOTE_RUNS"; continue; }
  for D in $dirs; do
    LDST="$(store_dest "$NAME" "$D")"
    mkdir -p "$LDST"
    rsync -a -e "$RSYNC_E" "$(remote "$NAME"):$PDRL_REMOTE_RUNS/$D/" "$LDST/"; rc=$?
    case "$D" in _*) ;; *) echo "{\"t\":\"$(date -u +%FT%TZ)\",\"vm\":\"$NAME\",\"rc\":$rc,\"after\":\"teardown-final\",\"dest\":\"$LDST\"}" >> "$LDST/mac_sync.jsonl" ;; esac
    # the remote list must succeed (find's own status, not sort's): an ssh drop here would leave
    # an empty list and report missing_locally=0
    vssh "$NAME" "cd $PDRL_REMOTE_RUNS/$D && L=\$(find . -type f) || exit 1; [ -z \"\$L\" ] || printf '%s\n' \"\$L\" | LC_ALL=C sort" \
      > "$OUT/$NAME.$D.remote.txt" || { echo "$NAME $D NOT_SYNCED: remote file list failed"; continue; }
    # compare only what came from this VM dir (a merged destination may hold more files)
    (cd "$LDST" && find . -type f ! -name mac_sync.jsonl | LC_ALL=C sort) > "$OUT/$NAME.$D.local.txt"
    rc_n=$(LC_ALL=C comm -23 "$OUT/$NAME.$D.remote.txt" "$OUT/$NAME.$D.local.txt" | wc -l | tr -d ' ')
    pend=$(rsync -an --itemize-changes -e "$RSYNC_E" "$(remote "$NAME"):$PDRL_REMOTE_RUNS/$D/" "$LDST/" | grep -c '^>f')
    printf '%s %-26s -> %s rsync_rc=%s remote_files=%s local_files=%s missing_locally=%s pending_after_dryrun=%s\n' \
      "$NAME" "$D" "${LDST#"$PDRL_STORE"/}" "$rc" "$(wc -l < "$OUT/$NAME.$D.remote.txt" | tr -d ' ')" \
      "$(wc -l < "$OUT/$NAME.$D.local.txt" | tr -d ' ')" "$rc_n" "$pend"
  done
done | tee "$OUT/sync_verify.txt"
# The last pull before deletion: an unreachable VM, an rsync error or a file left behind fails
# the script, so teardown_all.sh is not run on a VM that still holds the only copy.
if grep -Eq 'NOT_SYNCED|rsync_rc=[1-9]|missing_locally=[1-9]|pending_after_dryrun=[1-9]' "$OUT/sync_verify.txt"; then
  echo "teardown_sync: NOT fully synced (see $OUT/sync_verify.txt); do not delete these VMs yet" >&2
  exit 1
fi
