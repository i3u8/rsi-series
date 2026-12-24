#!/bin/bash
# (root) Common VM setup: base packages, the run store, Node (official tarball, sha256
# checked against nodejs.org SHASUMS256), the pinned Claude Code CLI.
#   sudo bash provision_common.sh <run-user> <remote-runs-root> <claude-cli-version> <node-version>
set -euxo pipefail
U="${1:?user}"; RUNS="${2:?runs root}"; V="${3:?cli version}"; NODE_V="${4:?node version}"
export DEBIAN_FRONTEND=noninteractive
apt-get update -q
apt-get install -yq build-essential git rsync jq unzip curl xz-utils ca-certificates python3-venv python3-dev python3-pip
install -d -m 750 -o "$U" -g "$U" "$RUNS"
# Node (Ubuntu 24.04 apt ships 18; kimi-code needs >= 22.19)
if [ "$(/opt/node/bin/node --version 2>/dev/null)" != "$NODE_V" ]; then
  D=$(mktemp -d); cd "$D"
  F="node-$NODE_V-linux-x64.tar.xz"
  curl -fsSLO "https://nodejs.org/dist/$NODE_V/$F"
  curl -fsSLO "https://nodejs.org/dist/$NODE_V/SHASUMS256.txt"
  grep " $F\$" SHASUMS256.txt | sha256sum -c -
  rm -rf /opt/node && mkdir -p /opt/node && tar -xJf "$F" -C /opt/node --strip-components=1
  cd / && rm -rf "$D"
fi
for b in node npm npx; do ln -sf /opt/node/bin/$b /usr/local/bin/$b; done
export PATH=/opt/node/bin:$PATH
node --version; npm --version
npm install -g --no-fund --no-audit "@anthropic-ai/claude-code@$V"
ln -sf /opt/node/bin/claude /usr/local/bin/claude
/usr/local/bin/claude --version
case "$(readlink -f /usr/local/bin/claude)" in /usr/*|/opt/*) ;; *) echo "CLI not under /usr or /opt" >&2; exit 1;; esac
sudo -u "$U" -H python3 -m venv "/home/$U/pdrl/venv_driver"
sudo -u "$U" -H "/home/$U/pdrl/venv_driver/bin/pip" install -q pyyaml==6.0.3 volare
echo COMMON_PROVISION_DONE
