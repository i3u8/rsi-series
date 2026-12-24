#!/usr/bin/env python3
"""stage0_headroom.json equivalent (FSHead*) from the surviving stage-0 report's per-case tables
(field_study/stage0_headroom.md, section 2; the json copy and the run folders are lost). Same totals the
paper's build_numbers.py reads: suites.<suite>.totals.<pool>.<arm> = {pass, n}.
  python3 headroom.py <stage0_headroom.md> <out.json>"""
import json, re, sys
md = open(sys.argv[1]).read()
sec = md.split('## 2. Per-case results', 1)[1].split('\n## 3.', 1)[0]
suites, cur = {}, None
for l in sec.splitlines():
    if l.startswith('**Physical design.**'):
        cur = 'physical design'
    elif l.startswith('**Layout.**'):
        cur = 'layout'
    c = [x.strip() for x in l.strip().strip('|').split('|')]
    if cur is None or len(c) < 4 or c[0] not in ('search', 'held-out'):
        continue
    pool = 'search' if c[0] == 'search' else 'heldout'
    T = suites.setdefault(cur, {'totals': {}})['totals'].setdefault(pool, {})
    cols = [('h0', c[2])] + ([('main', c[3])] if cur == 'physical design' else [])
    for arm, cell in cols:
        for p, k in re.findall(r'(\d+)/(\d+)', cell.replace('*', '')):
            t = T.setdefault(arm, {'pass': 0, 'n': 0})
            t['pass'] += int(p); t['n'] += int(k)
json.dump({'source': sys.argv[1] + ' section 2 (per-case tables)', 'suites': suites}, open(sys.argv[2], 'w'), indent=1)
rates = [t['pass'] / t['n'] for s in suites.values() for a in s['totals'].values() for arm, t in a.items() if arm == 'h0']
print(json.dumps(suites), 'runs', sum(t['n'] for s in suites.values() for a in s['totals'].values() for t in a.values()), 'h0 rates', rates)
