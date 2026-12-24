#!/bin/bash
# Regenerates every field-study number of the paper from surviving inputs only. $0: no model call, no network, no VM.
# Inputs are internal run data and are never committed (CONTRIBUTING.md). Set:
#   FS_DATA          folder with: extractions/ (ext/*.json, prs/*.json), rebuilt_folders/ (4 run folders rebuilt from
#                    verbatim change-review reports), verification_inputs/, stage0_headroom.md, summary_original.md
#   FS_RUN_ROOT      folder holding the surviving local run folders (agent_ab_*, ab_6046/run) and pdrl-runs/
#   FS_ORIG_REPO     product repo checkout whose history dates the registration files
#   FS_PRODUCT_REPO  product repo checkout whose origin/main holds docs/eval/dataset/gate_notice/*.md
#   FS_PAPER_MACROS  the paper's previous macro file (old values, for the comparison table only)
#   FS_OUT           output folder (default: ./out next to this script)
#   bash field_study/reproduce.sh   (~6 min)
set -euo pipefail
R="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
: "${FS_DATA:?set FS_DATA}" "${FS_RUN_ROOT:?set FS_RUN_ROOT}" "${FS_ORIG_REPO:?set FS_ORIG_REPO}" "${FS_PRODUCT_REPO:?set FS_PRODUCT_REPO}" "${FS_PAPER_MACROS:?set FS_PAPER_MACROS}"
X=$FS_DATA/extractions; VER=$FS_DATA/verification_inputs; STAGE0=$FS_DATA/stage0_headroom.md; SUMMARY_ORIG=$FS_DATA/summary_original.md
ORIG_REPO=$FS_ORIG_REPO; PRODUCT_REPO=$FS_PRODUCT_REPO; MACROS_TEX=$FS_PAPER_MACROS; PDRL="$(cd "$R/.." && pwd)"
O=${FS_OUT:-$R/out}; mkdir -p "$O"
# input tree the builder reads: surviving folders + the rebuilt ones
HOME_TREE=$O/home_tree; rm -rf "$HOME_TREE"; mkdir -p "$HOME_TREE/ab_6046" "$HOME_TREE/agent_ab_8269" "$HOME_TREE/agent_ab_8270"
ln -s "$FS_RUN_ROOT/pdrl-runs" "$HOME_TREE/pdrl-runs"; ln -s "$FS_RUN_ROOT/ab_6046/run" "$HOME_TREE/ab_6046/run"; ln -s "$FS_RUN_ROOT/agent_ab_7402" "$HOME_TREE/agent_ab_7402"
for d in RUN2 RUN3 smoke smoke2; do ln -s "$FS_RUN_ROOT/agent_ab_8269/$d" "$HOME_TREE/agent_ab_8269/$d"; done
for d in run run2; do ln -s "$FS_RUN_ROOT/agent_ab_8270/$d" "$HOME_TREE/agent_ab_8270/$d"; done
for d in "$FS_DATA"/rebuilt_folders/*; do ln -s "$d" "$HOME_TREE/$(basename "$d")"; done
RUN=$O/run; T=$R/tools
rm -rf "$RUN"; mkdir -p "$RUN"; cp "$R"/pipeline/*.py "$RUN"/
cp -r "$R"/pipeline/INTERNAL_release_build "$RUN"/
cd "$RUN"
echo "1/9 dataset (lost local folders dropped and listed in lost_dirs.json)"
FS_DROP_LOST=1 FS_HOME="$HOME_TREE" FS_REPO="$ORIG_REPO" python3 INTERNAL_build_dataset.py "$X" | tee build.log
echo "2/9 re-key the verification inputs to stable keys"
mkdir -p INTERNAL_pre_verification; cp ab_dataset.jsonl pairs.csv INTERNAL_pre_verification/
python3 "$T/rekey.py" "$RUN" "$VER" "$X" | tee rekey.log
echo "3/9 apply the verification pass"
FS_VER="$VER" python3 INTERNAL_apply_verification.py | tee apply.log
echo "4/9 analysis (false-win, RRSI, best-of-k, power, suites, cost)"
python3 analysis.py > analysis.log 2>&1
echo "5/9 threat counts, rule variants, rule hybrid"
python3 threat_counts.py > threat.log 2>&1
python3 rule_variants.py > rv.log 2>&1
python3 rule_hybrid.py > rh.log 2>&1
echo "6/9 side inputs: verification tally, change-level suites, agent models, headroom, worked example, public AnalogCoder"
python3 "$T/verification_report.py" "$VER" apply_verification_report.json verification_report.json
python3 "$T/cluster_by_change.py" summary_numbers.json cluster_by_change.json > /dev/null
python3 "$T/agent_models.py" "$RUN" "$HOME_TREE" agent_models.json
python3 "$T/headroom.py" "$STAGE0" stage0_headroom.json > /dev/null
python3 "$T/worked_example.py" "$RUN" "$PRODUCT_REPO" worked_example.json > /dev/null
rm -rf "$O/work/PD-RL"; mkdir -p "$O/work"; rsync -a --exclude .git --exclude field_study/out "$PDRL/" "$O/work/PD-RL/"
python3 "$T/pubac.py" "$O/work/PD-RL" pdrl_analogcoder_check.json
echo "7/9 macros (the paper's build_numbers field-study code + the overleaf-step macros)"
rm -rf "$O/stage"; mkdir -p "$O/stage/field_study"
for f in summary_numbers.json threat_numbers.json rule_variants.json rule_hybrid.json verification_report.json; do cp "$f" "$O/stage/field_study/"; done
cp "$T/build_numbers_fs.py" "$O/stage/"; (cd "$O/stage" && python3 "$T/run_stmtwise.py" build_numbers_fs.py)
python3 "$T/make_macros.py" "$RUN" "$O/stage" "$MACROS_TEX" "$O"
echo "8/9 figures"
python3 "$T/redraw_figures.py" "$RUN" "$O/figures" > /dev/null
python3 "$T/paper_blocks.py" "$RUN" "$O/stage" "$O/figures/paper_blocks" > /dev/null
echo "9/9 per-experiment positive control vs the original table"
mkdir -p "$O/controls"; python3 "$T/control_per_experiment.py" "$RUN" "$SUMMARY_ORIG" "$O/controls/per_experiment_vs_original.json"
echo "done: $O/macros_new.tex, $O/macros_paper.tex, $O/macro_table.md, $O/figures/paper_blocks/"
