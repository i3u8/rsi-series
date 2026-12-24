"""Change-level (cluster) re-reading of the suite gains, from the per-experiment suite table printed in the
recovered original summary.md (section 8, 'Each A/B, per suite'). Approximation: uses each change's LAST-round
experiment delta over its finding (or non-control) cases, as printed (integer points). $0, local."""
import re, random, collections, itertools, json, sys
S = open(sys.argv[1] if len(sys.argv) > 1 else 'RECOVERED_OUTPUTS_FROM_TRANSCRIPTS/summary.md').read().split('### Each A/B, per suite')[1]
rows = collections.defaultdict(list); allexp = collections.defaultdict(list)
for l in S.splitlines():
    c = [x.strip() for x in l.strip('|').split('|')]
    if len(c) < 15 or not c[1].startswith('AB-'): continue
    suite, ab, ch, last, ncase = c[0], c[1], c[2], c[3], c[4]
    try: d = float(c[8].replace('+', ''))
    except ValueError: continue
    allexp[suite].append((ab, ch, int(ncase) if ncase.isdigit() else None))
    if last == 'yes': rows[suite].append((ab, ch, d))
rng = random.Random(20261209); out = {}
for s, r in sorted(rows.items()):
    ds = [d for _, _, d in r]; n = len(ds); m = sum(ds) / n
    boots = sorted(sum(rng.choice(ds) for _ in ds) / n for _ in range(10000))
    lo, hi = boots[249], boots[9749]
    if n <= 16:
        flips = [sum(x * s_ for x, s_ in zip(ds, sg)) / n for sg in itertools.product((1, -1), repeat=n)]
    else:
        flips = [sum(x * rng.choice((1, -1)) for x in ds) / n for _ in range(20000)]
    p = sum(1 for f in flips if f >= m - 1e-12) / len(flips)
    nexp = len(allexp[s]); nch = len({ch for _, ch, _ in allexp[s]})
    out[s] = dict(changes_last_round=n, experiments_all_rounds=nexp, changes_all=nch, experiments_per_change=round(nexp / max(nch, 1), 2),
                  mean_delta_points=round(m, 1), boot95=[round(lo, 1), round(hi, 1)], signflip_p_gain=round(p, 4),
                  holds_at_0025=(lo > 0 and p < 0.025))
print(json.dumps(out, indent=1))
