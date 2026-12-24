#!/bin/bash
# (run user, uses sudo for apt) EDA toolchain + ext_bench_root, as in the 2026-11-06 smoke
# boxes: apt iverilog 12 / verilator / yosys, ngspice-46 built from the upstream source
# tarball (sha256-pinned), sky130A via volare (pinned) at a pinned open_pdks commit, pinned
# grader / tools venvs, and the analog AGENT toolchain the cage exposes read-only
# (venv_tools_analog with PySpice, /foss/pdks mountpoint; see loop/pdrl_loop/sandbox/analog_tools.py).
# Licences (none research-only), recorded in $R/TOOL_LICENSES.json: ngspice BSD-3-Clause,
# PySpice GPL-3.0 (eval-VM tool only), volare Apache-2.0, open_pdks / sky130 Apache-2.0.
#   bash provision_eda.sh          (env overrides: PDRL_OPEN_PDKS_COMMIT, PDRL_PDK_ALLOW_FALLBACK=1)
set -euxo pipefail
export DEBIAN_FRONTEND=noninteractive
source ~/pdrl/box_env.sh
sudo -E apt-get install -yq iverilog verilator yosys bison flex libreadline-dev libxaw7-dev libtool autoconf \
  automake libfftw3-dev libgomp1 libxmu-dev libxext-dev libx11-dev
R=$HOME/ext_bench_root
mkdir -p $R/tools/iverilog12/bin $R/pdk $R/workspaces $R/runs
ln -sf /usr/bin/iverilog $R/tools/iverilog12/bin/iverilog; ln -sf /usr/bin/vvp $R/tools/iverilog12/bin/vvp

# ---- pins -----------------------------------------------------------------------------
VOLARE_VERSION=0.20.6                                       # Apache-2.0
# registry pin (src/pdrl_bench READMEs; resolved by volare on the v1 GCP smoke box)
OPEN_PDKS_COMMIT="${PDRL_OPEN_PDKS_COMMIT:-c6d73a35f524070e85faff4a6a9eef49553ebc2b}"
FALLBACK_COMMIT=bdc9412b3e468c102d01b7cf6337be06ec6e9c9a    # Mac preflight PDK (opt-in only)
NGSPICE_SHA256=a0d1699af1940b06649276dcd6ff5a566c8c0cad01b2f7b5e99dedbb4d64c19b  # ngspice-46.tar.gz (v1 box)
# grader venv == analog agent venv package pins (PySpice 1.5 stack)
ANALOG_PINS="certifi==2026.10.23 cffi==2.1.1 matplotlib==3.11.2 networkx==3.7 numpy==2.5.4 pandas==3.1.1 \
  pillow==13.0.0 ply==3.11 pyspice==1.5 pyyaml==6.0.3 requests==2.34.2 scipy==1.18.1"
TOOLS_PINS="matplotlib==3.11.2 numpy==2.5.4 pandas==3.1.1 scipy==1.18.1"

# ---- grader venv -----------------------------------------------------------------------
[ -x $R/venv/bin/python ] || python3 -m venv $R/venv
$R/venv/bin/pip install -q $ANALOG_PINS

# ---- agent tools venvs (pip-FREE: bare_driver refuses a venv carrying pip) -------------
# created --without-pip and filled by the driver venv's pip (--python targets another env).
mk_tools_venv() {  # dir, pins...
  local V="$1"; shift
  if [ -x "$V/bin/pip" ] || [ ! -x "$V/bin/python" ]; then rm -rf "$V"; python3 -m venv --without-pip "$V"; fi
  $HOME/pdrl/venv_driver/bin/pip --python "$V/bin/python" install -q "$@"
  if ls "$V/bin/" | grep '^pip' >/dev/null; then echo "$V carries pip" >&2; exit 1; fi
}
mk_tools_venv $R/venv_tools $TOOLS_PINS
# AnalogCoder agent: same neutral packages + the grader's PySpice stack, and the grader's
# ngspice-46 "Note:" compat as sitecustomize (so the agent's own checks agree with the grade).
mk_tools_venv $R/venv_tools_analog $ANALOG_PINS
SP="$($R/venv_tools_analog/bin/python -c 'import sysconfig;print(sysconfig.get_paths()["purelib"])')"
(cd ~/pdrl/loop && $PDRL_PY -m pdrl_loop.sandbox.analog_tools write-compat "$SP")

# ---- ngspice-46 (shared lib for PySpice + CLI), sha256-pinned source -------------------
if ! (ngspice -v 2>/dev/null || true) | grep "ngspice-46" >/dev/null; then   # no grep -q: SIGPIPE + pipefail
  mkdir -p ~/build && cd ~/build
  # 46 moved to old-releases/ when 47 shipped (the plain 46/ URL now 404s)
  [ -f ngspice-46.tar.gz ] || curl -fsSL -o ngspice-46.tar.gz \
    "https://downloads.sourceforge.net/project/ngspice/ng-spice-rework/old-releases/46/ngspice-46.tar.gz" \
    || curl -fsSL -o ngspice-46.tar.gz "https://downloads.sourceforge.net/project/ngspice/ng-spice-rework/46/ngspice-46.tar.gz"
  echo "$NGSPICE_SHA256  ngspice-46.tar.gz" | sha256sum -c -
  rm -rf ngspice-46 && tar xzf ngspice-46.tar.gz && cd ngspice-46
  mkdir -p rel shared
  (cd shared && ../configure --with-ngshared --enable-cider --disable-debug --enable-openmp -q && make -j"$(nproc)" -s && sudo make install -s)
  (cd rel && ../configure --without-x --enable-cider --disable-debug --enable-openmp --with-readline=yes -q && make -j"$(nproc)" -s && sudo make install -s)
  sudo ldconfig
  cd ~
fi

# ---- sky130A via volare, pinned version + pinned open_pdks commit ------------------------
$HOME/pdrl/venv_driver/bin/pip install -q "volare==$VOLARE_VERSION"
VOL=$HOME/pdrl/venv_driver/bin/volare
# default library set + sky130_fd_sc_hs (the pinned PDK set); recorded either way
LIBS_NOTE="default set + sky130_fd_sc_hs"
enable_pdk() {  # commit
  $VOL enable --pdk sky130 --pdk-root $R/pdk -l sky130_fd_pr -l sky130_fd_sc_hd -l sky130_fd_sc_hvl \
    -l sky130_fd_io -l sky130_fd_sc_hs -l sky130_ml_xx_hd -l sky130_sram_macros "$1" \
  || { LIBS_NOTE="default set (sky130_fd_sc_hs not obtainable)"; $VOL enable --pdk sky130 --pdk-root $R/pdk "$1"; }
}
if enable_pdk "$OPEN_PDKS_COMMIT"; then
  PIN="$OPEN_PDKS_COMMIT"; NOTE="pinned open_pdks $OPEN_PDKS_COMMIT"
elif [ "${PDRL_PDK_ALLOW_FALLBACK:-0}" = 1 ]; then
  enable_pdk $FALLBACK_COMMIT
  PIN="$FALLBACK_COMMIT"; NOTE="GAP: pin $OPEN_PDKS_COMMIT not obtainable; PDRL_PDK_ALLOW_FALLBACK=1 used $FALLBACK_COMMIT"
else
  echo "open_pdks $OPEN_PDKS_COMMIT not obtainable via volare $VOLARE_VERSION (set PDRL_PDK_ALLOW_FALLBACK=1 to use $FALLBACK_COMMIT)" >&2
  exit 4
fi
jq -n --arg pin "$PIN" --arg note "$NOTE" --arg vol "$VOLARE_VERSION" --arg libs "$LIBS_NOTE" \
  --arg combined "$([ -f $R/pdk/sky130A/libs.tech/combined/sky130.lib.spice ] && echo yes || echo no)" \
  --arg sc_hs "$([ -d $R/pdk/sky130A/libs.ref/sky130_fd_sc_hs ] && echo yes || echo no)" \
  '{pdk:"sky130A", open_pdks_enabled:$pin, volare:$vol, libraries:$libs, combined_lib:$combined,
    sky130_fd_sc_hs:$sc_hs, note:$note}' \
  > $R/pdk/PDK_PIN.json
cat $R/pdk/PDK_PIN.json
test -f $R/pdk/sky130A/libs.tech/ngspice/sky130.lib.spice

# ---- the cage's container-PDK mountpoint (empty on the host; normally made by
#      provision_ubuntu2404.sh, idempotent here for boxes provisioned before it) ----------
sudo install -d -m 755 -o root -g root /foss /foss/pdks

# ---- licences + versions record -------------------------------------------------------
(cd ~/pdrl/loop && $PDRL_PY -m pdrl_loop.sandbox.analog_tools licenses) > $R/TOOL_LICENSES.json
$R/venv_tools_analog/bin/python -I -c 'import importlib.metadata as m;print("PySpice", m.version("PySpice"), m.metadata("PySpice")["License"])'
command -v ngspice; (ngspice -v || true) | sed -n 1,2p; ls /usr/local/lib/libngspice* ; (iverilog -V 2>&1 || true) | sed -n 1p
echo EDA_PROVISION_DONE
