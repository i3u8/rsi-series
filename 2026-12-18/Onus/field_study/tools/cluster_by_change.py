#!/usr/bin/env python3
"""Change-level re-reading of the suite finding gains (FSSuitesProvenChange): one unit per change, its last-round
experiment's finding-case delta in points; 10,000-resample bootstrap + exact sign-flip over changes; a suite holds if
the lower bound > 0 and p < 0.025. Same method and seed as field_study/cluster_by_change_from_recovered_summary.py,
but read from summary_numbers.json (full precision) instead of the printed table.
  python3 cluster_by_change.py <summary_numbers.json> <out.json>"""
import json, random, itertools, sys
S = json.load(open(sys.argv[1]))
rng = random.Random(20261209)
out = {}
for s, x in sorted(S['suites'].items()):
    ds = [100 * e['gain']['delta'] for e in x['experiments'] if e.get('final_round') and e.get('gain') and e['gain'].get('delta') is not None]
    if not ds:
        out[s] = {'changes_last_round': 0, 'holds_at_0025': False}
        continue
    n = len(ds); m = sum(ds) / n
    boots = sorted(sum(rng.choice(ds) for _ in ds) / n for _ in range(10000))
    lo, hi = boots[249], boots[9749]
    flips = ([sum(a * b for a, b in zip(ds, sg)) / n for sg in itertools.product((1, -1), repeat=n)] if n <= 16
             else [sum(a * rng.choice((1, -1)) for a in ds) / n for _ in range(20000)])
    p = sum(1 for f in flips if f >= m - 1e-12) / len(flips)
    out[s] = dict(changes_last_round=n, mean_delta_points=round(m, 1), boot95=[round(lo, 1), round(hi, 1)],
                  signflip_p_gain=round(p, 4), holds_at_0025=(lo > 0 and p < 0.025))
out['_suites_holding'] = sum(1 for v in out.values() if isinstance(v, dict) and v.get('holds_at_0025'))
json.dump(out, open(sys.argv[2], 'w'), indent=1)
print(json.dumps(out))
