#!/bin/bash
# (VM) Toolchain versions as one JSON object (no secrets).
source ~/pdrl/box_env.sh
v() { "$@" 2>&1 | head -1 | tr -d '\r' ; }
R=$HOME/ext_bench_root
jq -n \
 --arg os "$(. /etc/os-release; echo "$PRETTY_NAME")" --arg kernel "$(uname -r)" \
 --arg node "$(v node --version)" --arg claude "$(v /usr/local/bin/claude --version)" \
 --arg codex "$(command -v codex >/dev/null && v codex --version)" --arg kimi "$(command -v kimi >/dev/null && v kimi --version)" \
 --arg bwrap "$(command -v bwrap >/dev/null && v bwrap --version)" \
 --arg aa_bwrap "$(sudo aa-status 2>/dev/null | grep -c '^ *bwrap$')" \
 --arg userns_restrict "$(sysctl -n kernel.apparmor_restrict_unprivileged_userns 2>/dev/null)" \
 --arg iverilog "$(command -v iverilog >/dev/null && v iverilog -V)" --arg verilator "$(command -v verilator >/dev/null && v verilator --version)" \
 --arg yosys "$(command -v yosys >/dev/null && v yosys -V)" --arg ngspice "$(command -v ngspice >/dev/null && ngspice -v 2>&1 | grep -o 'ngspice-[0-9.]*' | head -1)" \
 --arg libngspice "$(ls /usr/local/lib/libngspice.so* 2>/dev/null | head -1)" \
 --arg pdk "$(cat $R/pdk/PDK_PIN.json 2>/dev/null | jq -c . 2>/dev/null)" \
 --arg ext_py "$( [ -x $R/venv/bin/python ] && $R/venv/bin/python -c 'import sys,PySpice,numpy,scipy;print(sys.version.split()[0],"PySpice",PySpice.__version__,"numpy",numpy.__version__)' 2>&1 | tail -1)" \
 --arg driver_py "$($PDRL_PY --version 2>&1)" \
 --arg loop_hash "$(cd ~/pdrl/loop && $PDRL_PY -m pdrl_loop code-hash 2>&1)" \
 --arg datasets "$(ls $R/src 2>/dev/null | tr '\n' ' ')" \
 --arg nproc "$(nproc)" --arg mem "$(free -g | awk '/Mem:/{print $2"G"}')" --arg disk "$(df -h / | awk 'NR==2{print $2" total, "$4" free"}')" \
 '{os:$os,kernel:$kernel,nproc:$nproc,mem:$mem,disk:$disk,node:$node,claude_cli:$claude,codex:$codex,kimi:$kimi,
   bwrap:$bwrap,apparmor_bwrap_profile_loaded:($aa_bwrap!="0" and $aa_bwrap!=""),userns_restrict_sysctl:$userns_restrict,
   iverilog:$iverilog,verilator:$verilator,yosys:$yosys,ngspice:$ngspice,libngspice:$libngspice,pdk:$pdk,
   ext_bench_venv:$ext_py,driver_python:$driver_py,
   loop_code_hash:$loop_hash,datasets_src:$datasets}'
