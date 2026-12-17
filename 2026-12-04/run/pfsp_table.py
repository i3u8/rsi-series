import json,glob,os,statistics as st
R='/workspace/rsi-series/2026-12-04/run'
m={e['instance']:e for e in json.load(open(R+'/Agentic-AAD/problems/pfsp/test/manifest.json'))}
names={'BASE':'IG baseline (human)','pfsp_frameworks_reevo-deepseek':'ReEvo (DeepSeek)','pfsp_frameworks_openevolve-deepseek':'OpenEvolve (DeepSeek)',
'pfsp_improve_deepseek':'DeepSeek Harness improve','pfsp_improve_gpt':'Codex (GPT) improve','pfsp_improve_glm':'Zcode (GLM) improve','pfsp_from_scratch_glm':'Zcode (GLM) from scratch'}
rows={}
for d in glob.glob(R+'/pfsp_runs/*/verdict.json'):
    tag,inst=os.path.basename(os.path.dirname(d)).split('__')
    v=json.load(open(d))
    if not v.get('valid'): continue
    bkr=m[inst]['bkr'] if 'bkr' in m[inst] else m[inst]['upper_bound']
    rows.setdefault(tag,{})[inst]=100*(v['makespan']-bkr)/bkr
insts=sorted(set.intersection(*[set(r) for r in rows.values()]),key=lambda s:int(s.split('_')[-1]))
print(f"VFR300_20 held-out, {len(insts)} instances x 1 seed, 360 s each; gap % vs bkr in manifest")
paper={'BASE':1.644,'pfsp_frameworks_reevo-deepseek':1.717,'pfsp_frameworks_openevolve-deepseek':0.682,'pfsp_improve_deepseek':0.948,'pfsp_improve_gpt':0.518,'pfsp_improve_glm':0.396,'pfsp_from_scratch_glm':-0.084}
print(f"{'solver':<28}{'local gap':>10}{'wins vs IG':>12}{'paper (10-run mean)':>22}")
base=rows['BASE']
for t in names:
    if t not in rows: continue
    g=[rows[t][i] for i in insts]
    w=sum(rows[t][i]<base[i] for i in insts)
    print(f"{names[t]:<28}{st.mean(g):>9.3f}%{(str(w)+'/'+str(len(insts))) if t!='BASE' else '-':>12}{paper[t]:>21.3f}%")
json.dump({t:{i:rows[t][i] for i in insts} for t in rows},open(R+'/pfsp_gaps.json','w'),indent=1)
