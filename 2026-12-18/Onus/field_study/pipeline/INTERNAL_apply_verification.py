#!/usr/bin/env python3
"""INTERNAL - NOT FOR RELEASE. Applies the 2026-11-18 verification pass to the dataset.

Inputs (kept beside this file, never released):
  INTERNAL_pre_verification/ab_dataset.jsonl, pairs.csv   the dataset as first built (saved on first run)
  INTERNAL_verification/reout/batchNN.json                re-extraction of amendments, judge calibration and the
                                                          in-sample flag for all included experiments (from the
                                                          change-review text, with verbatim quotes)
  INTERNAL_verification/unclassified.json                 hand-matching of the raw runs that had no verdict
Output: ab_dataset.jsonl and pairs.csv rewritten in place. Always starts from the pre-verification copy,
so running it twice gives the same files. Then run analysis.py.

  python3 INTERNAL_apply_verification.py
"""
import ast, csv, glob, json, os, re, shutil, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import analysis as A  # noqa: E402

PRE = os.path.join(HERE, 'INTERNAL_pre_verification')
VER = os.environ.get('FS_VER', os.path.join(HERE, 'INTERNAL_verification'))
# rescope: the verification inputs are keyed by ORIGINAL AB ids; key_map.json (tools/rekey.py) maps them to stable keys
KM = json.load(open(os.path.join(HERE, 'key_map.json')))['key_map']
DROP = {}  # what could not be applied, by step


def drop(step, why, n=1):
    DROP.setdefault(step, {}).setdefault(why, 0)
    DROP[step][why] += n
os.makedirs(PRE, exist_ok=True)
for f in ('ab_dataset.jsonl', 'pairs.csv'):
    if not os.path.exists(os.path.join(PRE, f)):
        shutil.copy(os.path.join(HERE, f), os.path.join(PRE, f))

# the anonymisation patterns of the dataset builder (single source: read from its source text)
src = open(os.path.join(HERE, 'INTERNAL_build_dataset.py')).read()
SCRUB = None
for node in ast.parse(src).body:
    if isinstance(node, ast.Assign) and getattr(node.targets[0], 'id', '') == 'SCRUB':
        SCRUB = ast.literal_eval(node.value)
assert SCRUB


def scrub(s, n=240):
    if s is None:
        return None
    s = str(s)
    for pat, rep in SCRUB:
        s = re.sub(pat, rep, s)
    return re.sub(r'\s+', ' ', s).strip()[:n]


recs = [json.loads(l) for l in open(os.path.join(PRE, 'ab_dataset.jsonl')) if l.strip()]
RK = {r['stable_key']: r for r in recs}


class _R(dict):
    def __missing__(self, oid):
        raise KeyError(oid)


R = _R()
for oid, m in KM.items():
    R[oid] = RK[m['stable_key']]
NEWID = {oid: R[oid]['experiment_id'] for oid in R}
rd = csv.DictReader(open(os.path.join(PRE, 'pairs.csv')))
COLS = rd.fieldnames
pairs = list(rd)
_smp = os.path.join(VER, 'hand_checked_sample.json')
if os.path.exists(_smp):
    SAMPLE_ORIG = set(json.load(open(_smp)))
else:  # rescope: verify/sample.json was not recovered; the 34 sampled ids are the ids of out/batch*.json
    SAMPLE_ORIG = {e['experiment_id'] for f in glob.glob(os.path.join(VER, 'out', 'batch*.json')) for e in json.load(open(f))}
SAMPLE = {NEWID[i] for i in SAMPLE_ORIG if i in NEWID}
drop('hand-check sample', 'sampled id not matched to a rescoped experiment', len(SAMPLE_ORIG) - len(SAMPLE))
UNCL = 'unclassified (no reported verdict found)'


def note(r, what):
    r.setdefault('verification', {'hand_checked_sample': r['experiment_id'] in SAMPLE, 'reextracted_fields': [], 'corrections': []})
    r['verification']['corrections'].append(what)


for r in recs:
    r['verification'] = {'hand_checked_sample': r['experiment_id'] in SAMPLE, 'reextracted_fields': [], 'corrections': []}

# ---------------------------------------------------------------- 1. field re-extraction (all included)
# In-sample flag: fills of a missing value are applied; flips of an existing value are applied only when
# the text is unambiguous (none were), so the listed changes stay as they were and are reported as open.
INSAMPLE_SKIP = {'false->true', 'none->true:weak'}
INSAMPLE_WEAK = set()  # experiment ids whose null->true rests on "new case", not on an observed failure
n_am = n_cal = n_ins = 0
for f in sorted(glob.glob(os.path.join(VER, 'reout', 'batch*.json'))):
    for p in json.load(open(f)):
        for e in p['experiments']:
            if e['experiment_id'] not in R:
                drop('field re-extraction', 'original id not matched to a rescoped experiment')
                continue
            r = R[e['experiment_id']]
            if not r['included'] or not e.get('round_found'):
                continue
            am = [scrub(x) for x in (e.get('amendments') or [])]
            if am != r['amendments']['nature']:
                if len(am) != r['amendments']['count']:
                    n_am += 1
                r['amendments'] = {'count': len(am), 'nature': am}
            r['verification']['reextracted_fields'].append('amendments')
            jc = e.get('judge_calibration')
            if jc and jc != r['judge_calibration']:
                note(r, 'judge_calibration: %s -> %s' % (r['judge_calibration'], jc))
                r['judge_calibration'] = jc
                n_cal += 1
            if e.get('calibration_reference'):
                r['judge_calibration_reference'] = scrub(e['calibration_reference'], 60)
            r['verification']['reextracted_fields'].append('judge_calibration')
            new = p.get('cases_written_after_failure')
            old = r['cases_written_after_failure']
            if old is None and new is False:
                r['cases_written_after_failure'] = False
                note(r, 'cases_written_after_failure: None -> False')
                n_ins += 1
            elif old is None and new is True and p.get('insample_note') is None and 'no runnable' not in (p.get('insample_quote') or ''):
                r['cases_written_after_failure'] = True
                note(r, 'cases_written_after_failure: None -> True')
                n_ins += 1
            r['verification']['reextracted_fields'].append('cases_written_after_failure')

# ---------------------------------------------------------------- 2. verdict corrections
_u = os.path.join(VER, 'unclassified.json')
U = {u['experiment_id']: u for u in json.load(open(_u if os.path.exists(_u) else os.path.join(VER, 'out', 'unclassified.json')))}
UNCL_BEFORE = sum(1 for r in recs if r['included'] and r['verdict']['class'] == UNCL)
APPLIED = {'verdicts': 0, 'verdicts_corrected_classified': 0, 'reattached': 0, 'legs_merged': 0}
VERDICT = {
    # id: (class, basis)
    'AB-052': ('failed', 'a registered cost criterion is marked FAIL in the text; the change landed by owner decision (two independent readers)'),
    'AB-124': ('failed', 'a control missed in this round and the text gives no other verdict (class rule: a control moved = failed)'),
    'AB-116': ('not proven', 'run matched by start time, cases and per-case numbers to the re-measure round'),
    'AB-123': ('no change', 'control-only probe re-run matched by run folder and score; the control held'),
    'AB-199': ('failed', 'run id named in the text as the re-test of three control pairs; a control moved'),
    'AB-202': ('failed', 'one of three runs the text reports together as failed'),
    'AB-204': ('failed', 'one of three runs the text reports together as failed'),
    'AB-206': ('failed', 'one of three runs the text reports together as failed; its numbers are the ones quoted'),
    'AB-260': ('failed', 'round 1 matched by commit and run count; a control moved'),
}
for i, (cls, why) in VERDICT.items():
    if i not in R:
        drop('verdict corrections', 'original id not matched to a rescoped experiment')
        continue
    r = R[i]
    if r['provenance'] != 'raw':
        drop('verdict corrections', 'matched experiment is reported-only (the corrected raw run is lost)')
        continue
    APPLIED['verdicts'] += 1
    APPLIED['verdicts_corrected_classified'] += r['verdict']['class'] != UNCL
    note(r, 'verdict: %s -> %s (%s)' % (r['verdict']['class'], cls, why))
    words = scrub((U.get(i) or {}).get('verdict_words')) or r['verdict'].get('reported_words')
    r['verdict'] = {'class': cls, 'reported_words': words, 'source': 'change-review text (matched by hand in the verification pass)'}
    u = U.get(i)
    if u and u.get('accept_rule') and not r.get('accept_rule'):
        r['accept_rule'] = scrub(u['accept_rule'], 400)

# a run whose label had been attached to the wrong run folder: AB-195 holds the raw data of the all-pairs
# run (reported under AB-201), AB-199 holds the raw data of the re-test whose text fields sat on AB-195.
_ok = all(i in R and R[i]['provenance'] == 'raw' for i in ('AB-195', 'AB-199')) and 'AB-201' in R
if not _ok:
    drop('label re-attachment', 'AB-195/199/201 not all matched to rescoped raw experiments', 2)
else:
  APPLIED['reattached'] = 2
  old195 = {k: json.loads(json.dumps(R['AB-195'][k])) for k in ('accept_rule', 'reported', 'primary_metric')}
  for k in ('accept_rule', 'reported', 'primary_metric'):
      R['AB-199'][k] = old195[k]
      R['AB-195'][k] = json.loads(json.dumps(R['AB-201'][k]))
  R['AB-195']['verdict'] = dict(R['AB-201']['verdict'])
  R['AB-195']['controls'].update({k: R['AB-201']['controls'].get(k) for k in ('n', 'any_moved', 'moved_n', 'direction')})
  note(R['AB-195'], 'text fields re-attached: this run folder is the all-pairs run (text entry AB-201), not the re-test')
  note(R['AB-199'], 'text fields re-attached: this run folder is the re-test formerly labelled on AB-195')

# ---------------------------------------------------------------- 3. legs of one round merged into one experiment
LEG = "leg of another included experiment's round (its pairs are merged into that experiment)"
# (leg, parent, {case: new_case_id}, {case: role}) ; parent role fixes separately
MERGES = [('AB-209', 'AB-210', {}, {}), ('AB-211', 'AB-210', {}, {}),
          ('AB-215', 'AB-214', {}, {}),
          ('AB-237', 'AB-236', {'C166': 'C166m'}, {'*': 'control'})]
PARENT_ROLE = {'AB-236': {'C166': 'finding'}}
# rescope: case ids (C166) and experiment ids are re-assigned; translate, and skip a merge whose parts are not raw
_m2 = []
for leg, par, ren, roles in MERGES:
    if leg in R and par in R and R[leg]['provenance'] == 'raw' and R[par]['provenance'] == 'raw':
        if ren:  # original anonymous case id -> the one case the leg shares with its parent in this build
            common = sorted({p['case_id'] for p in pairs if p['experiment_id'] == NEWID[leg]} & {p['case_id'] for p in pairs if p['experiment_id'] == NEWID[par]})
            if len(common) != 1:
                drop('leg merges', 'shared case of leg and parent not unique in this build')
                continue
            CASE_TR = {o: common[0] for o in ren}
            ren = {CASE_TR[o]: CASE_TR[o] + 'm' for o in ren}
            if leg == 'AB-237':
                PARENT_ROLE = {'AB-236': {CASE_TR[o]: v for o, v in PARENT_ROLE['AB-236'].items()}}
        _m2.append((NEWID[leg], NEWID[par], ren, roles))
    else:
        drop('leg merges', 'leg or parent not matched to a rescoped raw experiment')
MERGES = _m2
PARENT_ROLE = {NEWID[k]: v for k, v in PARENT_ROLE.items() if k in NEWID}
R = {r['experiment_id']: r for r in recs}
for p in pairs:
    fix = PARENT_ROLE.get(p['experiment_id'], {})
    if p['case_id'] in fix:
        p['case_role'] = fix[p['case_id']]
for leg, par, ren, roles in MERGES:
    nxt = {}
    for p in pairs:
        if p['experiment_id'] == par:
            nxt[p['case_id']] = max(nxt.get(p['case_id'], -1), int(p['rep']))
    for p in pairs:
        if p['experiment_id'] != leg:
            continue
        if '*' in roles:
            p['case_role'] = roles['*']
        p['case_id'] = ren.get(p['case_id'], p['case_id'])
        nxt[p['case_id']] = nxt.get(p['case_id'], -1) + 1
        p['rep'] = str(nxt[p['case_id']])
        p['experiment_id'] = par
    l, q = R[leg], R[par]
    for k in ('agents_recorded', 'judges_recorded'):
        if l['cost_usd'].get(k) is not None:
            q['cost_usd'][k] = round((q['cost_usd'].get(k) or 0) + l['cost_usd'][k], 2)
    l['included'] = False
    l['exclusion_reason'] = LEG
    note(l, 'merged into %s' % par)
    note(q, 'pairs of %s merged in (same registered round)' % leg)

by = {}
for p in pairs:
    by.setdefault(p['experiment_id'], {}).setdefault(p['case_id'], []).append(p)
for par in sorted({m[1] for m in MERGES}):
    r = R[par]
    cases = by[par]
    roles = [rs[0]['case_role'] for rs in cases.values()]
    reps = sorted(len(rs) for rs in cases.values())
    r['design'].update(n_cases=len(cases), reps_per_arm=reps[len(reps) // 2], n_finding=roles.count('finding'),
                       n_control=roles.count('control'), n_other=roles.count('other'))
    r['recomputed'] = json.loads(json.dumps(A.recompute(cases)))
    r['controls']['n'] = max(r['controls'].get('n') or 0, roles.count('control'))
    r['controls']['moved_down_recomputed'] = len(r['recomputed']['controls']['moved_down'])
    r['reported_vs_recomputed'] = None

# ---------------------------------------------------------------- write
with open(os.path.join(HERE, 'ab_dataset.jsonl'), 'w') as f:
    for r in recs:
        f.write(json.dumps(r) + '\n')
with open(os.path.join(HERE, 'pairs.csv'), 'w', newline='') as f:
    w = csv.DictWriter(f, fieldnames=COLS, lineterminator='\n')
    w.writeheader()
    w.writerows(pairs)
APPLIED['legs_merged'] = len(MERGES)
inc = [r for r in recs if r['included']]
VR = {'unclassified_before': UNCL_BEFORE, 'unclassified_left': sum(1 for r in inc if r['verdict']['class'] == UNCL),
      'applied': APPLIED, 'dropped': DROP, 'key_map_dropped': len(json.load(open(os.path.join(HERE, 'key_map.json')))['dropped']),
      'hand_checked_sample_mapped': len(SAMPLE), 'amendment_count_changed': n_am, 'calibration_changed': n_cal, 'insample_filled': n_ins}
VR['unclassified_resolved'] = VR['unclassified_before'] - VR['unclassified_left']
json.dump(VR, open(os.path.join(HERE, 'apply_verification_report.json'), 'w'), indent=1)
print(json.dumps(VR))
print('included', len(inc), 'unclassified left', sum(1 for r in inc if r['verdict']['class'] == UNCL),
      '| amendment count changed', n_am, '| calibration changed', n_cal, '| in-sample filled', n_ins)
