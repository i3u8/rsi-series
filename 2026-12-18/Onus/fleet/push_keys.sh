#!/bin/bash
# Put the model keys on a VM as ~/.pdrl/model_keys.env (mode 600, run user only). The keys come
# from $PDRL_KEYS_CMD (a command printing `export NAME=value` lines, e.g. a secret-manager
# wrapper), written to a 0600 temp file here. Values are never printed or logged; the local
# temp file is removed on exit. delete_vm.sh removes the VM copy.
#   bash push_keys.sh NAME
set -euo pipefail
source "$(dirname "$0")/common.sh"
NAME="${1:?name}"
[[ -n "${PDRL_KEYS_CMD:-}" ]] || { echo "set PDRL_KEYS_CMD (a command printing export NAME=value lines)" >&2; exit 3; }
TMPF="$(umask 077; mktemp "${TMPDIR:-/tmp}/pdrl_keys.XXXXXX")"
trap 'rm -P -f "$TMPF" 2>/dev/null || rm -f "$TMPF"' EXIT
# shellcheck disable=SC2086  # PDRL_KEYS_CMD is a command line, split on purpose
$PDRL_KEYS_CMD > "$TMPF" || { echo "PDRL_KEYS_CMD failed" >&2; exit 3; }
chmod 600 "$TMPF"
NAMES="$(sed -n 's/^\(export \)\{0,1\}\([A-Z_][A-Z0-9_]*\)=.*/\2/p' "$TMPF" | tr '\n' ' ')"
vssh "$NAME" 'umask 077; mkdir -p ~/.pdrl; cat > ~/.pdrl/model_keys.env; chmod 600 ~/.pdrl/model_keys.env; stat -c "%a %U %n" ~/.pdrl/model_keys.env' < "$TMPF"
echo "pushed key names (values never shown): $NAMES"
