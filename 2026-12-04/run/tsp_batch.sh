#!/bin/bash
# Wait for the PFSP batch, then run held-out TSP irx28268 (28,268 cities; paper Table 24: EAX300 2.1166, EAX100 0.0059) at the full 3,600 s budget, one seed.
R=/workspace/rsi-series/2026-12-04/run
until grep -q ALLDONE $R/pfsp_batch.log; do sleep 20; done
cd $R/Agentic-AAD
SEED=$(python3 -c "import json;m=json.load(open('problems/tsp/test/manifest.json'));e=[x for x in m if x['instance']=='irx28268'][0];print(e.get('seeds',[1111])[0])")
echo "seed $SEED start $(date +%T)"
run() { tag=$1; shift; out=$R/tsp_runs/$tag; rm -rf $out; python3 tools/run_instance.py "$@" --split test --instance irx28268 --seconds 3600 --seed $SEED --out $out > /dev/null 2>&1; echo "$(date +%T) $tag $(tr -d '\n ' < $out/verdict.json 2>/dev/null)"; }
ctrl() { out=$R/tsp_runs/eax_pop100; rm -rf $out; mkdir -p $out; inst=$R/Agentic-AAD/problems/tsp/test/data/irx28268.tsp; [ -f $inst ] || inst=$(ls $R/Agentic-AAD/problems/tsp/test/data/irx28268*); OMP_NUM_THREADS=1 python3 $R/tsp_pop100/run_eax.py --instance $inst --output $out/solution --time-limit 3600 --seed $SEED --max-restarts 10 --metadata $out/metadata.json > $out/solver.log 2>&1; python3 problems/tsp/checker/check_tour.py --instance $inst --tour $out/solution > $out/verdict.json 2>&1; echo "$(date +%T) eax_pop100 $(tr -d '\n ' < $out/verdict.json)"; }
mkdir -p $R/tsp_runs
run eax_pop300 --baseline tsp &
ctrl &
for a in kimi gpt deepseek glm; do run improve_$a --solver tsp/improve/$a & done
wait
echo ALLDONE
