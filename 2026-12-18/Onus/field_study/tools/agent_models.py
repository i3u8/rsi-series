#!/usr/bin/env python3
"""data/agent_models.json equivalent: model ID and effort of each included experiment whose record states a model,
read from its surviving run record (report.json meta.arms.base.model / effort|arm_effort, else merged.json
arms[0].model_id / arm_effort), exactly the fields the builder and add_models.py read.
  python3 agent_models.py <run_dir> <FS_HOME> <out.json>"""
import json, os, sys
RUN, HOME, OUT = sys.argv[1:4]
recs = [json.loads(l) for l in open(RUN + '/ab_dataset.jsonl') if l.strip()]


def jl(p):
    try:
        return json.load(open(p))
    except Exception:
        return None


am, missing = {}, []
for r in recs:
    if not (r['included'] and r.get('model')):
        continue
    rel = r['stable_key'].split('|dir:', 1)[1]
    d = os.path.join(HOME, rel)
    R, M = jl(d + '/report.json') or {}, jl(d + '/merged.json') or {}
    base = ((R.get('meta') or {}).get('arms') or {}).get('base') or {}
    model = base.get('model') or ((M.get('arms') or [{}])[0] or {}).get('model_id')
    effort = base.get('effort') or base.get('arm_effort') or M.get('arm_effort')
    if model and effort:
        am[r['experiment_id']] = {'model': model, 'effort': effort}
    else:
        missing.append(r['experiment_id'])
json.dump({'experiments': am, 'missing': missing}, open(OUT, 'w'), indent=1)
from collections import Counter
print(len(am), Counter((v['model'], v['effort']) for v in am.values()), 'missing', missing)
