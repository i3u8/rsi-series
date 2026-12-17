#!/bin/bash
# Held-out PFSP VFR300_20 (10 instances), first manifest seed, full 360 s budget, 7 parallel.
cd /workspace/rsi-series/2026-12-04/run/Agentic-AAD
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
python3 - > /workspace/rsi-series/2026-12-04/run/pfsp_jobs.txt <<'PY'
import json
m=json.load(open('problems/pfsp/test/manifest.json'))
sol=['BASE','pfsp/frameworks/reevo-deepseek','pfsp/frameworks/openevolve-deepseek','pfsp/improve/deepseek','pfsp/improve/gpt','pfsp/improve/glm','pfsp/from_scratch/glm']
for e in m:
    if e['n']==300 and e['m']==20:
        for s in sol: print(s,e['instance'],e['seeds'][0],int(e['budget_seconds']))
PY
cat /workspace/rsi-series/2026-12-04/run/pfsp_jobs.txt | xargs -P 7 -L 1 bash -c '
s=$0; inst=$1; seed=$2; sec=$3; tag=$(echo $s|tr / _)
out=/workspace/rsi-series/2026-12-04/run/pfsp_runs/${tag}__${inst}
[ -f $out/verdict.json ] && exit 0
rm -rf $out
if [ $s = BASE ]; then a="--baseline pfsp"; else a="--solver $s"; fi
python3 tools/run_instance.py $a --split test --instance $inst --seconds $sec --seed $seed --out $out > /dev/null 2>&1
echo "$(date +%T) done $tag $inst $(cat $out/verdict.json 2>/dev/null | tr -d "\n ")"
'
echo ALLDONE
