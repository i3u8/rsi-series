#!/bin/bash
# Linux cage prerequisites on Ubuntu 24.04 (noble). Run as root (sudo) ONCE per VM.
#   sudo bash provision_ubuntu2404.sh <run-user>
#
# Ubuntu 24.04 sets kernel.apparmor_restrict_unprivileged_userns=1, so an unprivileged
# bubblewrap cannot create the user namespace it needs. We do NOT relax the sysctl
# globally; we load the standard per-binary AppArmor profile that grants `userns` to
# /usr/bin/bwrap only (the same profile shape Ubuntu ships for other sandboxing tools).
# Then we verify, as the run user, that the namespaces the cage uses can be created.
set -euo pipefail
RUN_USER="${1:?run user required}"
export DEBIAN_FRONTEND=noninteractive
apt-get update -q
apt-get install -yq bubblewrap apparmor apparmor-utils python3 curl ca-certificates

cat > /etc/apparmor.d/bwrap <<'AA'
# pdrl: allow unprivileged user namespaces for bubblewrap only (Ubuntu 24.04).
abi <abi/4.0>,
include <tunables/global>

profile bwrap /usr/bin/bwrap flags=(unconfined) {
  userns,

  # Site-specific additions and overrides. See local/README for details.
  include if exists <local/bwrap>
}
AA
apparmor_parser -r /etc/apparmor.d/bwrap

echo "sysctl kernel.apparmor_restrict_unprivileged_userns=$(sysctl -n kernel.apparmor_restrict_unprivileged_userns 2>/dev/null || echo n/a) (kept)"
bwrap --version
# Host egress socket dir for cage_exec (outside every cage: the cage's /tmp is private).
install -d -m 700 -o "$RUN_USER" -g "$RUN_USER" "/tmp/pdrl-egress-$(id -u "$RUN_USER")"
# Empty, root-owned mountpoint for the analog cage: the sky130A PDK is bound READ-ONLY here
# inside the cage (the IIC-OSIC-TOOLS path the SGAnalog decks use; analog_tools.py). The cage's
# / is read-only, so bwrap cannot create it; on the host it stays an empty dir.
install -d -m 755 -o root -g root /foss /foss/pdks
# Functional check as the run user: every namespace the cage uses, plus a private netns.
sudo -u "$RUN_USER" -H bwrap --die-with-parent --new-session --unshare-user --unshare-pid --unshare-ipc \
  --unshare-uts --unshare-net --unshare-cgroup-try --cap-drop ALL --ro-bind / / --dev /dev --proc /proc \
  --tmpfs /home --tmpfs /tmp --chmod 0111 /home -- /bin/sh -c 'echo bwrap-userns-ok; ls /home 2>&1 | head -1'
echo CAGE_PROVISION_DONE
