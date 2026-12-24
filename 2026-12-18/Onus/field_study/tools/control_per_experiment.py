#!/usr/bin/env python3
"""Positive control: for every raw experiment whose run folder survives, the rescoped pipeline's per-experiment numbers
vs the ORIGINAL per-experiment table (recovered verbatim original summary.md, 'Each A/B, per suite'). Original ids are
translated with key_map.json. Compared at the printed precision: cases, reps, base %, changed %, delta, CI, p, reading,
controls down / n, agent cost.  python3 control_per_experiment.py <run_dir> <original summary.md> <out.json>"""
import json, sys
RUN, SM, OUT = sys.argv[1:4]
S = json.load(open(RUN + '/summary_numbers.json'))
km = json.load(open(RUN + '/key_map.json'))['key_map']
new = {}
for s, x in S['suites'].items():
    for e in x['experiments']:
        new[e['experiment_id']] = (s, e)
t = open(SM).read().split('### Each A/B, per suite', 1)[1].split('\n## ', 1)[0].split('\n### ', 1)[0]
pc = lambda v: '{:.0f}%'.format(100 * v)
pt = lambda v: '{:+.0f}'.format(round(100 * v) + 0.0) if round(100 * v) != 0 else '+0'
res = []
for l in t.splitlines():
    c = [x.strip() for x in l.strip().strip('|').split('|')]
    if len(c) < 15 or not c[1].startswith('AB-'):
        continue
    oid = c[1]
    m = km.get(oid)
    if not m or m['new_id'] not in new:
        continue
    s, e = new[m['new_id']]
    g = e['gain']
    cost = '${:.0f}'.format(e['cost_usd']) if e.get('cost_usd') is not None else 'n/a'
    if not g:  # controls-only experiment: compare what the row prints
        mine = [s, str(e['n_cases']), str(e['reps']), 'controls only', '{} / {}'.format(e['controls_moved_down'], e['controls_n']), cost]
        orig = [c[0], c[4], c[5], c[11], c[13], c[14]]
        diff = {n: (o, x) for n, o, x in zip(['suite', 'cases', 'reps', 'reading', 'controls', 'cost'], orig, mine) if o != x}
        res.append({'orig_id': oid, 'new_id': m['new_id'], 'key': m['stable_key'], 'same': not diff, 'diff': diff})
        continue
    mine = [s, str(e['n_cases']), str(e['reps']), pc(g['base']), pc(g['branch']), pt(g['delta']),
            '[{}, {}]'.format(pt(g['ci95'][0]), pt(g['ci95'][1])), '{:.3f}'.format(g['p_gain']), g['reading'],
            '{} / {}'.format(e['controls_moved_down'], e['controls_n']), cost]
    orig = [c[0], c[4], c[5], c[6], c[7], c[8], c[9], c[10], c[11], c[13], c[14]]
    names = ['suite', 'cases', 'reps', 'base', 'changed', 'delta', 'ci', 'p', 'reading', 'controls', 'cost']
    diff = {n: (o, x) for n, o, x in zip(names, orig, mine) if o != x}
    res.append({'orig_id': oid, 'new_id': m['new_id'], 'key': m['stable_key'], 'same': not diff, 'diff': diff})
json.dump(res, open(OUT, 'w'), indent=1)
print('compared', len(res), 'identical', sum(r['same'] for r in res))
for r in res:
    if not r['same']:
        print(r['orig_id'], r['key'], r['diff'])
