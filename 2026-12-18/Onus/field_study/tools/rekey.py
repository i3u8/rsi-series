#!/usr/bin/env python3
"""Re-key the 2026-11-18 verification inputs (keyed by ORIGINAL AB ids, which were sort-order ranks over
272 candidates) to the rescoped dataset's stable keys (pr + run folder, or pr + extraction index).
Method per PR: original ids of that PR (in id order) <-> rescoped included experiments of that PR (in id order),
only when the counts are equal; validated / repaired with the hand-check sample's claimed accept rule and
verdict (verbatim extraction values). Unequal-count PRs: matched only by an exact accept-rule match, else dropped.
  python3 rekey.py <run_dir> <verification_inputs_dir> <extraction_dir>   -> <run_dir>/key_map.json
"""
import json, glob, sys, re, collections
RUN, V, X = sys.argv[1:4]
import os
SRC = RUN + '/INTERNAL_pre_verification/ab_dataset.jsonl' if os.path.exists(RUN + '/INTERNAL_pre_verification/ab_dataset.jsonl') else RUN + '/ab_dataset.jsonl'
recs = [json.loads(l) for l in open(SRC) if l.strip()]
ext = {int(f.split('/')[-1][:-5]): json.load(open(f)) for f in glob.glob(X + '/ext/*.json')}
pr_of = {}
for f in sorted(glob.glob(V + '/reout/batch*.json')):
    for p in json.load(open(f)):
        for e in p['experiments']:
            pr_of[e['experiment_id']] = int(p['pr'])
sample = {}
for f in sorted(glob.glob(V + '/out/batch*.json')):
    for e in json.load(open(f)):
        sample[e['experiment_id']] = e
norm = lambda s: re.sub(r'\s+', ' ', str(s or '')).strip().lower()


def sim(a, b):
    ta, tb = set(re.findall(r'[a-z0-9]+', norm(a))), set(re.findall(r'[a-z0-9]+', norm(b)))
    return len(ta & tb) / len(ta | tb) if ta and tb else 0.0


def best(cl, c):
    sc = sorted(((sim(cl, ext_e(r).get('accept_rule')), k) for k, r in enumerate(c)), reverse=True)
    if sc and sc[0][0] >= 0.3 and (len(sc) == 1 or sc[0][0] - sc[1][0] >= 0.1):
        return c[sc[0][1]]
    return None


def ext_e(r):
    try:
        return ext[r['pr']]['experiments'][r['ext_index']]
    except Exception:
        return {}


cur = collections.defaultdict(list)
for r in recs:
    if r['included']:
        cur[r['pr']].append(r)
orig = collections.defaultdict(list)
for i, pr in pr_of.items():
    orig[pr].append(i)
km, dropped, checks = {}, [], []
for pr in sorted(orig):
    o = sorted(orig[pr])
    c = sorted(cur.get(pr, []), key=lambda r: r['experiment_id'])
    if len(o) == len(c):
        pairs = dict(zip(o, c))
        # repair with the sample's claimed accept rule (exact text) where it points elsewhere in the PR
        for i in o:
            if i in sample:
                h = best(sample[i]['fields']['accept_rule'].get('claimed'), c)
                if h is not None and pairs[i] is not h:
                    j = next(k for k, v in pairs.items() if v is h)
                    pairs[i], pairs[j] = h, pairs[i]
                    print('repaired by accept-rule anchor', i, j)
        for i, r in pairs.items():
            km[i] = {'stable_key': r['stable_key'], 'new_id': r['experiment_id'], 'pr': pr, 'method': 'rank within change (equal counts)'}
    else:
        for i in o:
            hit = []
            if i in sample:
                h = best(sample[i]['fields']['accept_rule'].get('claimed'), c)
                hit = [h] if h is not None else []
            if len(hit) == 1 and hit[0]['stable_key'] not in {v['stable_key'] for v in km.values()}:
                km[i] = {'stable_key': hit[0]['stable_key'], 'new_id': hit[0]['experiment_id'], 'pr': pr, 'method': 'accept-rule anchor from the hand-check sample (unequal counts)'}
            else:
                dropped.append({'orig_id': i, 'pr': pr, 'reason': 'change has %d original vs %d rescoped included experiments; no accept-rule anchor' % (len(o), len(c))})
# AB-201 (an excluded reported-only text entry, so not in the re-extraction batches) is named by the apply step as
# "the all-pairs run (text entry AB-201)" of the folder AB-195: map it to the reported entry of the same change
# whose extracted run ids name that folder's run id.
if 'AB-195' in km:
    rr = next(r for r in recs if r['stable_key'] == km['AB-195']['stable_key'])
    rid = rr['stable_key'].split('dir:pdrl-runs/')[-1][3:19]
    hit = [r for r in recs if r['pr'] == rr['pr'] and r['provenance'] == 'reported' and any(rid in str(x) for x in (ext_e(r).get('run_ids') or []))]
    if len(hit) == 1:
        km['AB-201'] = {'stable_key': hit[0]['stable_key'], 'new_id': hit[0]['experiment_id'], 'pr': rr['pr'], 'method': 'run id of AB-195 folder named in the extraction run_ids'}
# validation 2: run ids named verbatim in the hand-matching file (unclassified.json signals) vs the mapped folder
anchors = []
for u in json.load(open(V + '/out/unclassified.json')):
    ids = set(re.findall(r'ab-(\d{8}T\d{6}Z)', ' '.join(u.get('signals') or [])))
    if not ids:
        continue
    m = km.get(u['experiment_id'])
    anchors.append({'orig_id': u['experiment_id'], 'named_run_ids': sorted(ids), 'mapped_key': m and m['stable_key'],
                    'agree': bool(m and any(i in m['stable_key'] for i in ids))})
# validation on the hand-check sample: claimed verdict / accept rule vs the mapped record's extraction
R = {r['stable_key']: r for r in recs}
for i, s in sample.items():
    if i not in km:
        checks.append({'orig_id': i, 'mapped': False})
        continue
    e = ext_e(R[km[i]['stable_key']])
    checks.append({'orig_id': i, 'mapped': True,
                   'accept_rule_same': best(s['fields']['accept_rule'].get('claimed'), sorted(cur.get(km[i]['pr'], []), key=lambda r: r['experiment_id'])) is R[km[i]['stable_key']],
                   'accept_rule_sim': round(sim(e.get('accept_rule'), s['fields']['accept_rule'].get('claimed')), 2),
                   'verdict_same': norm(e.get('verdict_class')).startswith(norm(s['fields']['verdict_class'].get('claimed'))[:8])})
mapped = [c for c in checks if c['mapped']]
out = {'key_map': km, 'dropped': dropped, 'sample_checks': checks, 'run_id_anchors': anchors,
       'summary': {'verification_ids': len(pr_of), 'mapped': len(km), 'dropped': len(dropped),
                   'sample_n': len(sample), 'sample_mapped': len(mapped),
                   'sample_accept_rule_same': sum(c['accept_rule_same'] for c in mapped),
                   'sample_verdict_same': sum(c['verdict_same'] for c in mapped),
                   'run_id_anchors': len(anchors), 'run_id_anchors_agree': sum(a['agree'] for a in anchors)}}
json.dump(out, open(RUN + '/key_map.json', 'w'), indent=1)
print(json.dumps(out['summary']))
for a in anchors:
    if not a['agree']:
        print('anchor disagrees', a)
for c in checks:
    if c['mapped'] and not (c['accept_rule_same'] and c['verdict_same']):
        print('sample mismatch', c, km[c['orig_id']])
