#!/bin/bash
# Shared settings for the PD-RL GCE fleet. Source it; never run it. Every gcloud call goes
# through G (the configured service account ONLY, project pinned, logged).
# Safe to source from an interactive zsh too (strict mode is set only under bash, where the
# fleet scripts run; zsh gets the same variables and functions without `set -e`).
if [ -n "${BASH_VERSION:-}" ]; then
  set -euo pipefail
  _PDRL_COMMON_SRC="${BASH_SOURCE[0]}"
elif [ -n "${ZSH_VERSION:-}" ]; then
  eval '_PDRL_COMMON_SRC="${(%):-%x}"'
else
  _PDRL_COMMON_SRC="${PDRL_FLEET:?source common.sh from bash or zsh, or set PDRL_FLEET}/common.sh"
fi
# Site config (never committed): $PDRL_FLEET_ENV, default fleet/fleet.env (see fleet.env.example).
#   PDRL_PROJECT  GCP project id the fleet runs in              (required for any gcloud call)
#   PDRL_ACCOUNT  the fleet service account gcloud acts as       (required for any gcloud call)
#   PDRL_REGION / PDRL_ZONE                                      default us-west1 / us-west1-b
_PDRL_FLEET_DIR="$(cd "$(dirname "$_PDRL_COMMON_SRC")" && pwd)"
if [ -f "${PDRL_FLEET_ENV:-$_PDRL_FLEET_DIR/fleet.env}" ]; then
  . "${PDRL_FLEET_ENV:-$_PDRL_FLEET_DIR/fleet.env}"
fi
export PDRL_ACCOUNT="${PDRL_ACCOUNT:-}"
export PDRL_PROJECT="${PDRL_PROJECT:-}"
export PDRL_REGION="${PDRL_REGION:-us-west1}"
export PDRL_ZONE="${PDRL_ZONE:-us-west1-b}"
export PDRL_LABELS="project=pdrl-eval,purpose=${PDRL_PURPOSE:-smoke}"
export PDRL_RUN_USER="pdrl"
# Paths. Code comes from THIS checkout (the script location); data and secrets live outside the repo.
#   PDRL_STORE  run store (data, never committed)           default $HOME/pdrl-runs
#   PDRL_STATE  fleet secrets/state: ssh key, known_hosts,  default $PDRL_STORE/_fleet_state
#               vms/<name>.ip|json|provision.log (never committed)
#   PDRL_EXT_SRC pinned benchmark clones pushed to EDA VMs   default $PDRL_STORE/_ext_bench_root
PDRL_FLEET="$_PDRL_FLEET_DIR"                                   # <checkout>/fleet
export PDRL_FLEET
export PDRL_ROOT="$(cd "$PDRL_FLEET/.." && pwd)"                # the checkout
export PDRL_LOOP="$PDRL_ROOT/src"                               # shipped to VMs as ~/pdrl/loop
export PDRL_REPO_LOCAL="${PDRL_REPO_LOCAL:-$PDRL_ROOT}"         # repo root (git sha source)
export PDRL_STORE="${PDRL_STORE:-$HOME/pdrl-runs}"
export PDRL_STATE="${PDRL_STATE:-$PDRL_STORE/_fleet_state}"
export PDRL_VMS="$PDRL_STATE/vms"
export PDRL_EXT_SRC="${PDRL_EXT_SRC:-$PDRL_STORE/_ext_bench_root}"
export PDRL_REMOTE_RUNS="${PDRL_REMOTE_RUNS:-/srv/pdrl-runs}"  # VM run store (hidden from the agent cage)
export PDRL_DRYRUN_DIR="_dryrun_vm"   # fake-model runs: $PDRL_STORE/_dryrun_vm (Mac), /srv/pdrl-runs/_dryrun_vm (VM)
export PDRL_CLAUDE_CLI_VERSION="${PDRL_CLAUDE_CLI_VERSION:-2.1.280}"
export PDRL_DEADMAN_MIN="${PDRL_DEADMAN_MIN:-240}" # in-VM: shutdown -h +240 on every boot
export PDRL_MAX_RUN_DURATION="${PDRL_MAX_RUN_DURATION-4h}"  # GCE-side: delete the VM after 4h ("" = off)
KEY="$PDRL_STATE/keys/pdrl_ed25519"
KNOWN="$PDRL_STATE/keys/known_hosts"
export PDRL_FLEET_STORE="${PDRL_FLEET_STORE:-$PDRL_STORE/_fleet}"   # fleet records (no secrets): gcloud command log + fleet.json
CMDLOG="$PDRL_FLEET_STORE/gcloud_commands.log"
export PDRL_NET="pdrl-eval-net" PDRL_SUBNET="pdrl-eval-usw1" PDRL_SUBNET_RANGE="10.77.0.0/24"
export PDRL_FW_SSH="pdrl-eval-ssh-from-mac" PDRL_NET_TAG="pdrl-eval"
export PDRL_NODE_VERSION="${PDRL_NODE_VERSION:-v22.23.4}"   # kimi-code 2.3.3 needs node >= 22.19
export PDRL_CODEX_VERSION="${PDRL_CODEX_VERSION:-0.166.0}" PDRL_KIMI_VERSION="${PDRL_KIMI_VERSION:-2.3.3}"
mkdir -p "$PDRL_STATE/keys" "$PDRL_VMS" "$PDRL_FLEET_STORE"
chmod 700 "$PDRL_STATE" "$PDRL_STATE/keys"

G() {  # gcloud with the eval service account, project pinned; the command line is logged (no secrets)
  if [[ -z "$PDRL_PROJECT" || -z "$PDRL_ACCOUNT" ]]; then
    echo "G: set PDRL_PROJECT and PDRL_ACCOUNT (fleet/fleet.env, see fleet.env.example)" >&2
    return 2
  fi
  printf '%s gcloud' "$(date -u +%FT%TZ)" >> "$CMDLOG"; printf ' %q' "$@" >> "$CMDLOG"; echo >> "$CMDLOG"
  local rc=0
  gcloud --account "$PDRL_ACCOUNT" --project "$PDRL_PROJECT" --quiet "$@" || rc=$?
  echo "  -> rc=$rc" >> "$CMDLOG"
  return $rc
}

ensure_key() {  # a dedicated fleet SSH key (no project-wide metadata, no OS Login change)
  if [[ ! -f "$KEY" ]]; then
    ssh-keygen -q -t ed25519 -N "" -C "pdrl-fleet" -f "$KEY"
  fi
  chmod 600 "$KEY"
}

vm_zone() { jq -r .zone "$PDRL_VMS/$1.json"; }
vm_ip() {
  G compute instances describe "$1" --zone "$(vm_zone "$1")" \
    --format='value(networkInterfaces[0].accessConfigs[0].natIP)'
}
SSH_OPTS=(-i "$KEY" -o "UserKnownHostsFile=$KNOWN" -o StrictHostKeyChecking=accept-new -o BatchMode=yes
          -o ConnectTimeout=10 -o ServerAliveInterval=30 -o ServerAliveCountMax=6)
vssh() {  # vssh NAME cmd...
  local name="$1"; shift
  local ip; ip="$(cat "$PDRL_VMS/$name.ip")"
  ssh "${SSH_OPTS[@]}" "$PDRL_RUN_USER@$ip" "$@"
}
RSYNC_E="ssh ${SSH_OPTS[*]}"   # rsync -e "$RSYNC_E" src "$(remote NAME):dst"
live_vms() {  # names of the live project=pdrl-eval instances that have a local .ip record (teardown defaults)
  local n
  for n in $(G compute instances list --filter="labels.project=pdrl-eval" --format="value(name)"); do
    if [[ -f "$PDRL_VMS/$n.ip" ]]; then echo "$n"; else echo "WARN: live VM $n has no $PDRL_VMS/$n.ip record; skipped" >&2; fi
  done
}
remote() { echo "$PDRL_RUN_USER@$(cat "$PDRL_VMS/$1.ip")"; }

# Teardown helpers (teardown_all.sh, delete_vm.sh).
# shred_keys NAME: shred the model-key file on the VM FIRST and print one explicit line
#   "KEYS NAME result=shredded|no-keys-file|unreachable|FAILED ...". Returns 1 only when the VM
#   answered and the key file is still there (or shred failed); an unreachable VM returns 0
#   (its disk is deleted with it, the line says so).
_KEYS_REMOTE='echo pdrl-reachable; f=$HOME/.pdrl/model_keys.env; if [ -e "$f" ]; then echo had-keys-file; shred -u "$f" || echo shred-failed; fi; if [ -e "$f" ]; then echo keys-file-present; else echo keys-file-absent; fi'
shred_keys() {
  local name="$1" out rc=0
  if [[ ! -f "$PDRL_VMS/$name.ip" ]]; then
    echo "KEYS $name result=unreachable (no $PDRL_VMS/$name.ip record; key file not shredded, it is deleted with the VM disk)"
    return 0
  fi
  out="$(vssh "$name" "$_KEYS_REMOTE" 2>&1 </dev/null)" || rc=$?
  if ! printf '%s\n' "$out" | grep -qx 'pdrl-reachable'; then
    echo "KEYS $name result=unreachable ssh_rc=$rc (key file not shredded; it is deleted with the VM disk)"
    return 0
  fi
  if printf '%s\n' "$out" | grep -qx 'keys-file-absent' && ! printf '%s\n' "$out" | grep -qx 'shred-failed'; then
    if printf '%s\n' "$out" | grep -qx 'had-keys-file'; then echo "KEYS $name result=shredded"
    else echo "KEYS $name result=no-keys-file"; fi
    return 0
  fi
  echo "KEYS $name result=FAILED (VM reachable, key file not shredded) ssh_rc=$rc: $(printf '%s' "$out" | tr '\n' ' ')"
  return 1
}
# delete_until_absent LABEL LISTFN DELFN: success is the resource ABSENT on a re-list, not the
#   delete's exit code (a gcloud client error after the server deleted it is fine; a 0 exit with
#   the resource still listed is not). Deletes, re-lists, retries the delete once if still listed.
#   LISTFN prints the resource when it exists (nothing when gone) and fails when it cannot list.
delete_until_absent() {
  local label="$1" listfn="$2" delfn="$3" left try
  "$delfn"; echo "delete $label rc=$?"
  for try in 1 2; do
    left="$("$listfn")" || { echo "FAIL $label: re-list failed (state unknown)"; return 1; }
    if [[ -z "$left" ]]; then echo "OK $label absent on re-list"; return 0; fi
    [[ $try -eq 2 ]] && break
    echo "RETRY $label still listed after delete: $(printf '%s' "$left" | tr '\n' ' ')"
    "$delfn"; echo "delete $label (retry) rc=$?"
  done
  echo "FAIL $label still listed after one retry: $(printf '%s' "$left" | tr '\n' ' ')"
  return 1
}

# Ship the code from this checkout to a VM: src/ (the loop + the vendored benchmark adapters,
# as ~/pdrl/loop) and fleet/remote/, then write repo_env.sh with what was shipped so the run
# manifest records it exactly. The loop's code hash is checked on the VM after the ship
# (launch_run.sh, provision_vm.sh). Benchmark data never ships from the repo: EDA VMs get the
# pinned upstream clones ($PDRL_EXT_SRC, provision_eda.sh).
RSYNC_CODE=(-a --delete --exclude __pycache__ --exclude '*.pyc' --exclude .pytest_cache)
# Uncommitted changes: under src/ (shipped as-is, archived with the run) vs anywhere.
_dirty_flags() {  # -> DIRTY_LOOP (src/: shipped as-is) DIRTY_REPO (anywhere)
  DIRTY_LOOP=0; DIRTY_REPO=0
  [[ -n "$(git -C "$PDRL_REPO_LOCAL" status --porcelain -- src 2>/dev/null | head -1)" ]] && DIRTY_LOOP=1
  [[ -n "$(git -C "$PDRL_REPO_LOCAL" status --porcelain 2>/dev/null | head -1)" ]] && DIRTY_REPO=1
  return 0
}
_repo_sha() {  # the checkout's HEAD; fails (3) off a git checkout: shipped code must be a recorded commit
  git -C "$PDRL_REPO_LOCAL" rev-parse HEAD 2>/dev/null || {
    echo "ship: $PDRL_REPO_LOCAL is not a git checkout; refusing (the shipped code must be a recorded commit)" >&2
    return 3; }
}
ship_code() {  # ship_code NAME  -> 0, or the failing step's code (1 loop rsync, 2 remote rsync,
  # 3 not a git checkout, 4 repo_env.sh write); every step is checked, so a caller's
  # `ship_code ... || exit` never verifies partially shipped code (REPO_SHA is set only on success)
  local name="$1" sha
  sha="$(_repo_sha)" || return 3
  rsync "${RSYNC_CODE[@]}" -e "$RSYNC_E" "$PDRL_LOOP/" "$(remote "$name"):pdrl/loop/" \
    || { echo "ship_code: loop rsync to $name failed" >&2; return 1; }
  rsync "${RSYNC_CODE[@]}" -e "$RSYNC_E" "$PDRL_FLEET/remote/" "$(remote "$name"):pdrl/fleet/remote/" \
    || { echo "ship_code: fleet/remote rsync to $name failed" >&2; return 2; }
  _dirty_flags
  printf 'export PDRL_REPO_SHA=%q PDRL_REPO_DIRTY=%q PDRL_REPO_DIRTY_REPO=%q PDRL_SHIPPED_FROM=%q\n' \
    "$sha" "$DIRTY_LOOP" "$DIRTY_REPO" "working tree of $sha (src/)" \
    | vssh "$name" 'cat > ~/pdrl/repo_env.sh' \
    || { echo "ship_code: writing ~/pdrl/repo_env.sh on $name failed" >&2; return 4; }
  REPO_SHA="$sha"; REPO_DIRTY="$DIRTY_LOOP"
}

# Ship the code for ONE launch into its own dir ~/pdrl/code/<loop hash>-<utc stamp>-<pid>-<rand>/
# (loop/, fleet/remote/, repo_env.sh) that nothing writes to again: the remote `mkdir` has no
# -p, so an existing dir (one a running job may use) is refused, never re-synced. ship_code
# above rsyncs --delete into the SHARED ~/pdrl/{loop,fleet}, which would change code under a
# job already running there; launches therefore use this instead. Unchanged files are
# hard-linked from ~/pdrl/code/current (rsync --link-dest writes a changed file as a NEW inode,
# so the previous dir is not touched). launch_run.sh repoints `current` once the VM-side code
# hash matches.
#   ship_run_code NAME LOOP_HASH   -> sets CODE_DIR (absolute VM path), REPO_SHA, REPO_DIRTY
ship_run_code() {
  local name="$1" id out rhome prev sha dirty
  sha="$(_repo_sha)" || return 3
  id="${2:?loop hash}-$(date -u +%Y%m%dT%H%M%SZ)-$$-${RANDOM:-0}"
  out="$(vssh "$name" "set -e; mkdir -p ~/pdrl/code; mkdir ~/pdrl/code/$id; echo \$HOME; if [ -d ~/pdrl/code/current ]; then readlink -f ~/pdrl/code/current; fi")" || {
    echo "ship_run_code: cannot create a fresh ~/pdrl/code/$id on $name" >&2; return 3; }
  rhome="$(printf '%s\n' "$out" | sed -n 1p)"; prev="$(printf '%s\n' "$out" | sed -n 2p)"
  [[ -n "$rhome" ]] || { echo "ship_run_code: no remote HOME from $name" >&2; return 3; }
  _ship_one() {  # _ship_one SRC/ REL  (REL under the code dir; link-dest from the previous code dir)
    if [[ -n "$prev" ]]; then
      rsync "${RSYNC_CODE[@]}" -e "$RSYNC_E" --link-dest="$prev/$2/" "${@:3}" "$1" "$(remote "$name"):pdrl/code/$id/$2/"
    else
      rsync "${RSYNC_CODE[@]}" -e "$RSYNC_E" "${@:3}" "$1" "$(remote "$name"):pdrl/code/$id/$2/"
    fi
  }
  vssh "$name" "mkdir -p ~/pdrl/code/$id/fleet"
  _ship_one "$PDRL_LOOP/" loop
  _ship_one "$PDRL_FLEET/remote/" fleet/remote
  # dirty = uncommitted changes under src/ (shipped from the working tree, so their diff +
  # status ship too and the run dir archives them, tracking.repo_info); dirty_repo = anywhere.
  _dirty_flags
  dirty="$DIRTY_LOOP"
  if [[ "$dirty" == 1 ]]; then
    git -C "$PDRL_REPO_LOCAL" diff HEAD -- src | vssh "$name" "cat > ~/pdrl/code/$id/repo_diff.patch"
    git -C "$PDRL_REPO_LOCAL" status --porcelain -- src | vssh "$name" "cat > ~/pdrl/code/$id/repo_status.txt"
  fi
  printf 'export PDRL_REPO_SHA=%q PDRL_REPO_DIRTY=%q PDRL_REPO_DIRTY_REPO=%q PDRL_REPO_DIFF=%q PDRL_REPO_STATUS=%q PDRL_SHIPPED_FROM=%q\n' \
    "$sha" "$dirty" "$DIRTY_REPO" "$rhome/pdrl/code/$id/repo_diff.patch" "$rhome/pdrl/code/$id/repo_status.txt" \
    "working tree of $sha (src/)" \
    | vssh "$name" "cat > ~/pdrl/code/$id/repo_env.sh"
  CODE_DIR="$rhome/pdrl/code/$id"; REPO_SHA="$sha"; REPO_DIRTY="$dirty"
}

# Where a VM run-store entry /srv/pdrl-runs/<D> belongs in the Mac store (teardown_sync.sh):
#   _dryrun_vm -> $PDRL_STORE/_dryrun_vm ; other _* -> $PDRL_STORE/<D>/<vm> ;
#   fake-model run dir -> $PDRL_STORE/_dryrun_vm/<D> ; paid run dir -> $PDRL_STORE/<D>
store_dest() {  # store_dest NAME D
  local name="$1" d="$2" fake
  case "$d" in
    "$PDRL_DRYRUN_DIR") echo "$PDRL_STORE/$PDRL_DRYRUN_DIR"; return 0 ;;
    _*) echo "$PDRL_STORE/$d/$name"; return 0 ;;
  esac
  fake="$(vssh "$name" "jq -r '.fake_model // false' $PDRL_REMOTE_RUNS/$d/manifest.json 2>/dev/null || echo false")"
  if [[ "$fake" == true ]]; then echo "$PDRL_STORE/$PDRL_DRYRUN_DIR/$d"; else echo "$PDRL_STORE/$d"; fi
}
