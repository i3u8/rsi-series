#!/bin/bash
# Start one loop run DETACHED on a VM. The run id is computed HERE from the Mac run store
# (<dataset>-<attempt>-<code hash>); the VM refuses it if its code hash differs.
#   bash launch_run.sh NAME ADAPTER [pdrl_loop run args...]      -> prints RUN_ID
# Then: bash follow_run.sh NAME RUN_ID   (pulls the run dir after every stage, appends the index)
# Code: every launch gets its OWN code dir ~/pdrl/code/<loop hash>-<stamp>-.../ (common.sh
# ship_run_code), never rewritten afterwards, so a second launch on the same VM cannot change
# the code under a run that is still going. ~/pdrl/code/current points at the newest launch.
set -euo pipefail
source "$(dirname "$0")/common.sh"
NAME="${1:?name}"; ADAPTER="${2:?adapter}"; shift 2
# A pre-registered config is launched only while its document (here, in the local checkout;
# the VM gets only the loop) has the sha256 the config pins.
# Both argparse spellings (--config NAME, --config=NAME) are read; an abbreviation of
# --config (--co, --con, --conf=NAME, ...: argparse accepts any unambiguous prefix, and
# --config is the only run option starting --co) is refused, since it would skip this gate.
CFG=""; PREV=""
for A in "$@"; do
  if [[ "$PREV" == "--config" ]]; then CFG="$A"
  elif [[ "$A" == --config=* ]]; then CFG="${A#--config=}"
  elif [[ "$A" == --co* && "$A" != "--config" ]]; then
    echo "refused: $A: spell the option --config (an abbreviation would skip the pre-registration check)" >&2
    exit 3
  fi
  PREV="$A"
done
if [[ -n "$CFG" ]]; then
  bash "$PDRL_ROOT/scripts/run_env.sh" prereg-check --config "$CFG" --repo "$PDRL_REPO_LOCAL" >&2 \
    || { echo "refused: pre-registration check failed for --config $CFG" >&2; exit 3; }
fi
RUN_ID="$(bash "$PDRL_ROOT/scripts/run_env.sh" run-id --adapter "$ADAPTER" --runs-root "$PDRL_STORE")"
LOCAL_HASH="${RUN_ID##*-}"
ship_run_code "$NAME" "$LOCAL_HASH"   # -> CODE_DIR; src/ (as loop/) + remote scripts; repo sha/dirty
CODE_ENV="PYTHONPATH=$CODE_DIR/loop PDRL_REPO=$CODE_DIR"
VM_HASH="$(vssh "$NAME" "source ~/pdrl/box_env.sh && cd $CODE_DIR/loop && $CODE_ENV \$PDRL_PY -m pdrl_loop code-hash")"
[[ "$VM_HASH" == "$LOCAL_HASH" ]] || { echo "code hash mismatch: mac $LOCAL_HASH vm $VM_HASH ($CODE_DIR)" >&2; exit 3; }
mkdir -p "$PDRL_STORE/$RUN_ID"
ARGS_Q="$(printf ' %q' "$@")"
jq -n --arg sha "$REPO_SHA" --arg dirty "$REPO_DIRTY" --arg run "$RUN_ID" --arg vm "$NAME" --arg adapter "$ADAPTER" --arg args "$ARGS_Q" --arg t "$(date -u +%FT%TZ)" \
  --arg rdir "$PDRL_REMOTE_RUNS/$RUN_ID" --arg code "$CODE_DIR" --slurpfile vmj "$PDRL_VMS/$NAME.json" \
  '{run_id:$run, adapter:$adapter, repo:{git_sha:$sha, dirty:($dirty=="1"), shipped_from:("working tree of "+$sha+" (src/)")}, args:$args, launched_utc:$t, vm:$vmj[0], remote_dir:$rdir, code_dir:$code}' \
  > "$PDRL_STORE/$RUN_ID/launch.json"
# NB: `mkdir ... ; setsid ... &` (not `&&`): with `&&` the `&` backgrounds the whole list in a
# subshell that keeps ssh's stdout open, so ssh (and this script) blocked until the run ENDED.
# PDRL_RUN_STORE: the VM run store of this launch ($PDRL_REMOTE_RUNS; dryrun_vm.sh points it at
# a separate _dryrun_vm store so fake runs never sit beside paid ones).
# PDRL_CODE_DIR: this launch's code dir; run_detached.sh (shipped inside it) runs from it only.
# `current` is swapped atomically (symlink to a temp name, then rename over the old link).
vssh "$NAME" "mkdir -p $PDRL_REMOTE_RUNS/$RUN_ID || exit 3; ln -sfn $CODE_DIR ~/pdrl/code/.current.$$ && mv -Tf ~/pdrl/code/.current.$$ ~/pdrl/code/current; PDRL_CODE_DIR=$CODE_DIR PDRL_RUN_STORE=$PDRL_REMOTE_RUNS setsid nohup bash $CODE_DIR/fleet/remote/run_detached.sh $RUN_ID $ADAPTER$ARGS_Q > $PDRL_REMOTE_RUNS/$RUN_ID/console.log 2>&1 < /dev/null & echo launched pid \$!"
echo "$RUN_ID"
