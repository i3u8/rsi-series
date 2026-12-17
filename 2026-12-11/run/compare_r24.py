"""Compare a from-scratch Linux rerun (r24) of sealed seed 919127 with the committed run (c24)."""
import json, sys
R = 'seed-rsi/'
c = json.load(open(R + 'seeds/c24/state.json')); r = json.load(open(R + 'seeds/r24/state.json'))
Lc, Lr = c['ledger'], r['ledger']
n = min(len(Lc), len(Lr)); first = None
for i in range(n):
    if json.dumps(Lc[i], sort_keys=True) != json.dumps(Lr[i], sort_keys=True):
        first = i; break
print(f"ledger records: committed c24 {len(Lc)}, rerun r24 {len(Lr)}")
if first is None:
    print(f"identical over the first {n} records")
else:
    e = Lc[first]
    print(f"identical for records 0-{first-1}; first difference at record {first} (area {e.get('area')}, op {e.get('op')})")
    by = {}
    for x in Lc[:first]: by[x.get('area')] = by.get(x.get('area'), 0) + 1
    print("  identical records by area before that:", by)
print(f"kept changes: c24 {len(c['kept'])}, r24 {len(r['kept'])}; language atoms: c24 {len(c['language'])}, r24 {len(r['language'])}")
print(f"procedure adopted: c24 {c['procedure']['character']==r['procedure']['character'] and 'same' or 'differs'}; r24 {r['procedure']}")
try:
    cc = json.load(open(R + 'analysis/seed-check-c24.json')); rc = json.load(open(R + 'analysis/seed-check-r24.json'))
    print(f"{'area':13s} {'c24 start->carried':>20s} {'r24 start->carried':>20s}")
    for a in cc['areas']:
        x, y = cc['areas'][a], rc['areas'].get(a)
        print(f"{a:13s} {x['start']['total']:>8d} -> {x['carried']['total']:<8d} {y['start']['total']:>8d} -> {y['carried']['total']:<8d}  {'same' if x==y else ''}")
except FileNotFoundError as ex:
    print("seed check not available yet:", ex)
