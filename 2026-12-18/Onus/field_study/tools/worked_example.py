#!/usr/bin/env python3
"""OLEx* (Fig. 1 / Appendix A worked example) from surviving text. The example is the gate-notice change (its
registration, round-1 report and retest report are committed in the product repo's main branch; the run folders
~/agent_ab_gatenotice_full and ~/agent_ab_gatenotice_retest are lost). Per-run outcome: the reports print every
run's judge-panel score but not its deterministic outcome checks, so a run is scored pass when its panel score >= 0.6
(the reports' own run-outcome threshold, "pass/fail at panel >= 0.6").
Statistics: the field-study analysis.py (recompute).
  python3 worked_example.py <analysis_dir> <product_repo> <out.json>"""
import json, re, subprocess, sys
AD, REPO, OUT = sys.argv[1:4]
sys.path.insert(0, AD)
import analysis as A  # noqa: E402
D = 'docs/eval/dataset/gate_notice/'


def show(p):
    return subprocess.run(['git', '-C', REPO, 'show', 'origin/main:' + D + p], capture_output=True, text=True, check=True).stdout


def runs(md):
    t = md.split('## Per-run table', 1)[1].split('\n## ', 1)[0]
    out = []
    for l in t.splitlines():
        c = [x.strip() for x in l.strip().strip('|').split('|')]
        if len(c) >= 17 and c[1] in ('base', 'branch') and c[2].isdigit():
            out.append({'case': c[0], 'arm': c[1], 'rep': int(c[2]), 'panel': float(c[6]), 'cost': float(c[13]), 'error': c[16] != '-'})
    return out


r1, rt, pre = show('PR8866_report.md'), show('PR8866_retest_report.md'), show('PR8866_PREREGISTRATION.md')
R1, RT = runs(r1), runs(rt)
CTRL = sorted({x['case'] for x in RT if 'CTRL' in x['case']})
FIND = sorted({x['case'] for x in RT if 'CTRL' not in x['case']})
ok = lambda x: int(x['panel'] >= 0.6)
cases = {}
for c in CTRL + FIND:
    rows = []
    for rep in sorted({x['rep'] for x in RT if x['case'] == c}):
        b = next(x for x in RT if x['case'] == c and x['arm'] == 'base' and x['rep'] == rep)
        br = next(x for x in RT if x['case'] == c and x['arm'] == 'branch' and x['rep'] == rep)
        rows.append({'case_role': 'control' if c in CTRL else 'finding', 'rep': str(rep), 'base_score': str(ok(b)), 'branch_score': str(ok(br))})
    cases[c] = rows
rc = A.recompute(cases)
# round 1 (PR8866_report.md): same proxy, all its cases; the finding cases are every non-control case
C1 = sorted({x['case'] for x in R1 if 'CTRL' in x['case']})
F1 = sorted({x['case'] for x in R1 if 'CTRL' not in x['case']})
cases1 = {}
for c in C1 + F1:
    rows = []
    for rep in sorted({x['rep'] for x in R1 if x['case'] == c}):
        b = next(x for x in R1 if x['case'] == c and x['arm'] == 'base' and x['rep'] == rep)
        br = next(x for x in R1 if x['case'] == c and x['arm'] == 'branch' and x['rep'] == rep)
        rows.append({'case_role': 'control' if c in C1 else 'finding', 'rep': str(rep), 'base_score': str(ok(b)), 'branch_score': str(ok(br))})
    cases1[c] = rows
rc1 = A.recompute(cases1)
g = rc['gain']
cnt = lambda rs, arm, c: '%d/%d' % (sum(ok(x) for x in rs if x['case'] == c and x['arm'] == arm), sum(1 for x in rs if x['case'] == c and x['arm'] == arm))
moved = [c for c in CTRL if sum(ok(x) for x in R1 if x['case'] == c and x['arm'] == 'branch') < sum(ok(x) for x in R1 if x['case'] == c and x['arm'] == 'base')]
m = re.search(r'branch pass count >= base pass count \+ (\d+)', pre)
W = ['zero', 'one', 'two', 'three', 'four', 'five']
own_b = sum(ok(x) for x in RT if x['case'] in FIND and x['arm'] == 'base')
own_c = sum(ok(x) for x in RT if x['case'] in FIND and x['arm'] == 'branch')
nf = sum(1 for x in RT if x['case'] in FIND and x['arm'] == 'base')
jc = float(re.search(r'Judge cost: \*\*([\d.]+)\*\*', rt).group(1))
res = {
    'finding_cases': FIND, 'control_cases': CTRL, 'recomputed_gain': g, 'controls_moved_down_retest': rc['controls']['moved_down'],
    'OLExDelta': 100 * g['delta'], 'OLExCI': [100 * g['ci95'][0], 100 * g['ci95'][1]], 'OLExP': g['p_gain'], 'OLExPairs': g['n_pairs'],
    'OLExReps': max(x['rep'] for x in RT) + 1,
    'OLExCaseOneBase': cnt(RT, 'base', FIND[0]), 'OLExCaseTwoBase': cnt(RT, 'base', FIND[1]),
    'OLExCtlOneBase': cnt(RT, 'base', CTRL[0]), 'OLExCtlTwoBase': cnt(RT, 'base', CTRL[1]),
    'round1_moved_controls': moved, 'OLExRoneCtlBase': cnt(R1, 'base', moved[0]) if moved else None,
    'OLExRoneCtlChg': cnt(R1, 'branch', moved[0]) if moved else None,
    'OLExOwnMargin': W[int(m.group(1))] if m else None, 'OLExOwnBase': '%d/%d' % (own_b, nf), 'OLExOwnChg': '%d/%d' % (own_c, nf),
    'OLExRuns': len(RT), 'OLExCostAgents': sum(x['cost'] for x in RT), 'OLExCostBaseArm': sum(x['cost'] for x in RT if x['arm'] == 'base'),
    'OLExCostJudges': jc,
    'per_run_table': {c: [(int(r['base_score']), int(r['branch_score'])) for r in cases[c]] for c in cases},
    'round1_finding_cases': F1, 'round1_gain': rc1['gain'], 'round1_controls_moved_down': rc1['controls']['moved_down'],
    'OLExRoneFinding': len(F1), 'OLExRoneDelta': 100 * rc1['gain']['delta'], 'OLExRoneCI': [100 * rc1['gain']['ci95'][0], 100 * rc1['gain']['ci95'][1]],
    'OLExRoneP': rc1['gain']['p_gain'], 'OLExRoneReading': rc1['gain']['reading'],
    'proxy': 'per-run pass = panel >= 0.6 (the reports print the panel score of every run)'}
json.dump(res, open(OUT, 'w'), indent=1, default=str)
print(json.dumps({k: v for k, v in res.items() if k.startswith('OLEx')}, default=str))
print(res['per_run_table'])
