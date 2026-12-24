#!/usr/bin/env python3
"""INTERNAL - NOT FOR RELEASE. Builds ab_dataset.jsonl, pairs.csv and INTERNAL_mapping.csv
from the raw A/B run directories and the PR-text extractions. Holds internal paths and names.

  python3 INTERNAL_build_dataset.py <extraction_dir>
<extraction_dir> has prs/<n>.json (gh pr view dumps) and ext/<n>.json (structured extraction
of each PR's text, made by reading agents; every number carries a verbatim quote).
"""
import csv, glob, json, os, re, subprocess, sys, statistics
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import analysis as A  # noqa: E402

X = sys.argv[1]
HOME = os.environ['FS_HOME']  # recovery: tree of reconstructed + surviving folders
FLEET = HOME + '/pdrl-runs'
REPO = os.environ.get('FS_REPO', os.path.abspath(os.path.join(HERE, '..', '..')))

# ---------------------------------------------------------------- dir -> PR map (hand-checked)
LOCAL = {  # relative to HOME : (pr, kind)   kind: main | dup (same runs re-sliced/re-scored) | smoke
    'ab_6046/run': (6046, 'main'), 'agent_ab_4221_w1': (6749, 'main'), 'agent_ab_4221_w1/recheck': (6749, 'main'),
    'agent_ab_4221_w2': (6757, 'main'), 'agent_ab_4221_w2/recheck': (6757, 'main'),
    'agent_ab_6085_gate_policy': (6085, 'main'), 'agent_ab_6226': (6226, 'main'), 'agent_ab_6226v2': (6226, 'main'),
    'agent_ab_6228': (6228, 'main'), 'agent_ab_6228/v2': (6228, 'main'), 'agent_ab_6232': (6232, 'main'),
    'agent_ab_6232_rejudge': (6232, 'auto'), 'agent_ab_6232b': (6232, 'main'), 'agent_ab_6233': (6233, 'main'),
    'agent_ab_6233b': (6233, 'main'), 'agent_ab_6280_6282': (6750, 'main'), 'agent_ab_6280_6282/confirm': (6750, 'main'),
    'agent_ab_6280_6282/rerun': (6750, 'main'), 'agent_ab_6285': (6752, 'main'), 'agent_ab_6285/add2': (6752, 'main'),
    'agent_ab_6285/add3': (6752, 'smoke'), 'agent_ab_6457': (6457, 'main'), 'agent_ab_6485f': (6485, 'main'),
    'agent_ab_6569': (6569, 'main'), 'agent_ab_6569_jobs': (6569, 'main'), 'agent_ab_6570_cold': (6570, 'smoke'),
    'agent_ab_6571': (6571, 'main'), 'agent_ab_6571_f1': (6571, 'main'), 'agent_ab_6571_final': (6571, 'main'),
    'agent_ab_6571_long': (6571, 'main'), 'agent_ab_6571_nudge': (6571, 'smoke'), 'agent_ab_6571_pkg': (6571, 'smoke'),
    'agent_ab_6571_redir': (6571, 'smoke'), 'agent_ab_6571_tuned': (6571, 'smoke'), 'agent_ab_6892': (6892, 'main'),
    'agent_ab_6892/paired_excl_advlow01': (6892, 'dup'), 'agent_ab_6893': (6893, 'main'), 'agent_ab_7402': (7504, 'main'),
    'agent_ab_7641': (7641, 'main'), 'agent_ab_7641/combined': (7641, 'dup'), 'agent_ab_7641/followup': (7641, 'main'),
    'agent_ab_7641/pooled': (7641, 'dup'), 'agent_ab_7641/round3': (7641, 'main'), 'agent_ab_7750': (7750, 'main'),
    'agent_ab_7750_r2': (7750, 'main'), 'agent_ab_7824/run': (7824, 'main'), 'agent_ab_8122/run': (8122, 'main'),
    'agent_ab_8269/RUN2': (8269, 'main'), 'agent_ab_8269/RUN3': (8269, 'main'), 'agent_ab_8269/smoke': (8269, 'smoke'),
    'agent_ab_8269/smoke2': (8269, 'smoke'), 'agent_ab_8270/run': (8270, 'main'), 'agent_ab_8270/run2': (8270, 'main'),
    'agent_ab_8369/run1': (8369, 'main'), 'agent_ab_8369/run2': (8369, 'main'), 'agent_ab_aidaplus_6793': (6793, 'main'),
    'agent_ab_aipms/probe_7858_reqdraft': (7858, 'main'), 'agent_ab_aipms/run_7852': (7852, 'main'),
    'agent_ab_aipms/run_7857': (7857, 'main'), 'agent_ab_aipms/run_7858': (7858, 'main'), 'agent_ab_aipms/run_7858b': (7858, 'main'),
    'agent_ab_aipms/run_7924': (7924, 'main'), 'agent_ab_aipms/run_7924b': (7924, 'main'),
    'agent_ab_alayout_customer_run/full': (6044, 'main'), 'agent_ab_alayout_customer_run_r7': (6044, 'main'),
    'agent_ab_alayout_reachable/full': (6046, 'main'), 'agent_ab_alayout_standins/full': (6041, 'main'),
    'agent_ab_fd4': (6224, 'main'), 'agent_ab_fd4_v2': (6224, 'main'), 'agent_ab_fd4_v3': (6224, 'main'),
    'agent_ab_gatenotice_full': (8866, 'main'), 'agent_ab_gatenotice_retest': (8866, 'main'),
    'agent_ab_invariants/ab1_aidaplus': (None, 'main'), 'agent_ab_invariants/ab2_specialists': (None, 'main'),
    'agent_ab_kitrec_acustom': (9024, 'main'), 'agent_ab_kitrec_acustom/retest/scored': (9024, 'auto'),
    'agent_ab_kitrec_alayout': (9022, 'main'),
}
FLEET_SHA = {  # branch sha8 (dir suffix) -> pr
    '57b50a82': None, 'f2968a98': None, '226e2887': None, '9b2137ca': None, '3ab18993': None, '6e09f6df': None, '848dc699': None,
    'f6ecae72': 8385, '2c399840': 8385, '6c708a3f': 8385, '26a8d05d': 8385, 'b9c90fec': 8385,
    'da27e1e2': 8364, 'e5580cf6': 8364, '57017739': 8364, '965d7a29': 8432, '3677d629': 8432,
    '391b4633': 8380, 'cf0a3602': 8380, '5856dd73': 8380, '60fdfc75': 8380, '6910bbe3': 8380,
    'b974e10d': 8374, '100f4b9e': 8374, 'b78d0cec': 8374, '077b1c58': 8374, 'b3448e25': 8386,
    'c51417eb': 8376, '18b51607': 8376, '3790f16f': 8376, 'ed21f716': 8376, 'ba1197b5': 8376, '3af4a0a8': 8376,
    '0d3ad7e9': 8376, 'ff8ff996': 8376,
    '20c11113': 8375, '68a71ff7': 8375, 'f5da9198': 8375, '5b38ac34': 8375, 'b720eae9': 8375, '83f5af35': 8375,
    '6e4f48a0': 8377, '2cc64941': 8377, '3fc0e268': 8377, 'c45daad1': 8377, 'dc2333d9': 8377, '298d2393': 8377,
    'be8d5659': 8430, 'eb6a7efb': 8430, '86b9d65e': 8430, '80cbca38': 8427, '809b2e2d': 8427, '7606f17a': 8429,
    'e422ef2e': 8518, 'b9783a2a': 8516, 'f3a59ca1': 8516, '41f73bb7': 8428, '4a7321fb': None,
}

ROLE = [('ALayout', 'layout'), ('ACustom', 'custom-analog'), ('ARtl', 'RTL'), ('ADV', 'verification'), ('APD', 'physical-design'),
        ('APackage', 'packaging'), ('AidaPlus', 'general assistant'), ('AKnowledge', 'knowledge assistant'), ('AIP', 'project planning'),
        ('ASpecD', 'spec writing'), ('AESD', 'ESD'), ('ALab', 'lab bring-up'), ('ACom', 'communication'), ('APDK', 'kit characterisation')]


def role_of_case(cid):
    for p, r in ROLE:
        if cid.startswith(p + '-'):
            return r
    return None


# ---------------------------------------------------------------- raw loader
def jload(p):
    try:
        return json.load(open(p))
    except Exception:
        return None


AUX = [  # (glob, row key, case fields, pass field(s))
    ('move_checks.as_registered.json', 'rows', ('pair', 'case_id'), ('move_handled', 'gate_pass')),
    ('move_checks.json', 'rows', ('pair', 'case_id'), ('move_handled', 'gate_pass')),
    ('checks.json', 'rows', ('pair', 'case_id'), ('target_correct', 'gate_pass')),
    ('marks_checks.json', 'runs', ('case_id', 'scenario'), ('target_ok', 'target_accuracy')),
    ('visual_checks.json', 'runs', ('case_id',), ('visual_default',)),
    ('show_checks.json', 'runs', ('scenario',), ('target_accuracy',)),
    ('hook_checks.json', 'runs', ('scenario',), ('shown', 'target_accuracy')),
]


def load_dir(d):
    R = jload(d + '/report.json')
    M = jload(d + '/merged.json')
    P = jload(d + '/plan.json') or {}
    L = jload(d + '/launch.json') or {}
    out = {'dir': d, 'has_report': bool(R and 'runs' in R), 'has_merged': bool(M and M.get('results')), 'runs': {}, 'controls': set(),
           'aux': None, 'aux_versions': 0}
    pairmap = {}
    for pk, pv in (P.get('pairs') or {}).items():
        for arm in ('base', 'branch'):
            pairmap[(arm, pv.get(arm))] = pk
    out['same_harness'] = bool(L and L.get('change_type') == 'c' and L.get('base', {}).get('sha') == L.get('branch', {}).get('sha')
                               and (L['branch'].get('env') or []) == (L['base'].get('env') or []))
    out['plan_cases'] = sorted((P.get('pairs') or {}).keys())
    out['plan_reps'] = P.get('repeats')
    start = L.get('launched_utc')

    def run(case, arm, rep):
        return out['runs'].setdefault((case, arm, int(rep)), {'panel': None, 'pass': None, 'cost': None, 'error': None, 'aux': None})
    if out['has_report']:
        for r in R['runs']:
            x = run(r['case_id'], r['arm'], r['rep'])
            x['panel'] = r.get('panel')
            x['cost'] = r.get('cost_usd')
            x['error'] = r.get('error')
        nc = R.get('negative_controls') or {}
        out['controls'] |= set((nc.get('per_control') or {}).keys())
        out['nc_moved'] = list(nc.get('moved') or [])
        out['nc_present'] = bool(nc.get('present'))
        out['judge_cost'] = (R.get('judges') or {}).get('cost')
        out['judges'] = (R.get('meta') or {}).get('judges')
        aj = R.get('all_judges') or {}
        out['harness'] = {'base': aj.get('mean_base'), 'branch': aj.get('mean_branch'), 'delta': aj.get('mean_delta'),
                          'ci95': aj.get('ci95'), 'reading': aj.get('reading')}
        oc = (R.get('outcome_checks') or {}).get('paired_pass_rate')
        if oc:
            out['harness_outcome'] = {'base': oc.get('mean_base'), 'branch': oc.get('mean_branch'), 'delta': oc.get('mean_delta'), 'ci95': oc.get('ci95')}
        arms = (R.get('meta') or {}).get('arms') or {}
        out['run_groups'] = tuple(sorted(str((arms.get(a) or {}).get('run_group_id')) for a in ('base', 'branch')))
        start = start or (arms.get('base') or {}).get('started_at') or (R.get('meta') or {}).get('generated_at')
        out['model'] = (arms.get('base') or {}).get('model')
        out['effort'] = (arms.get('base') or {}).get('effort') or (arms.get('base') or {}).get('arm_effort')
    if out['has_merged']:
        for r in M['results']:
            arm = r.get('ab_arm') or r.get('arm')
            if arm not in ('base', 'branch'):
                continue
            case = pairmap.get((arm, r['case_id']), r['case_id'])
            x = run(case, arm, r.get('rep', 0))
            if x['cost'] is None:
                x['cost'] = r.get('cost_usd')
            x['error'] = x['error'] or r.get('error') or r.get('infra_error')
            recs = r.get('outcome_checks')
            if isinstance(recs, list):
                judged = [c for c in recs if isinstance(c, dict) and c.get('status') in ('PASS', 'FAIL', 'PARTIAL') and not c.get('diagnostic')]
                if judged:
                    x['pass'] = int(all(c.get('status') == 'PASS' for c in judged))
        start = start or M.get('started_at')
        out.setdefault('model', (M.get('arms') or [{}])[0].get('model_id'))
        out.setdefault('effort', M.get('arm_effort'))
    # auxiliary deterministic checkers (fleet visual-marks campaign)
    for fn, rk, cfs, pfs in AUX:
        J = jload(d + '/' + fn)
        if not (isinstance(J, dict) and isinstance(J.get(rk), list) and J[rk]):
            continue
        ok = False
        for row in J[rk]:
            arm = row.get('ab_arm') or row.get('arm')
            if arm not in ('base', 'branch'):
                continue
            case = next((row[c] for c in cfs if row.get(c)), None)
            is_ctrl = bool(row.get('control'))
            val = None
            for pf in (pfs if not is_ctrl else tuple(reversed(pfs))):
                if row.get(pf) is not None:
                    val = float(row[pf])
                    break
            if case is None or val is None:
                continue
            x = run(case, arm, row.get('rep', 0))
            x['aux'] = val
            if x['cost'] is None:
                x['cost'] = row.get('cost_usd')
            if is_ctrl or 'CTRL' in case:
                out['controls'].add(case)
            ok = True
        if ok:
            out['aux'] = fn
            stem = fn.split('.')[0]
            out['aux_versions'] = len(glob.glob(d + '/' + stem + '*.json'))
            rep = jload(d + '/' + stem.replace('checks', 'marks_report') + '.json') or jload(d + '/pv_report.json') or J
            out['aux_verdict'] = rep.get('verdict') or rep.get('decision')
            break
    out['start'] = start
    cases = sorted({k[0] for k in out['runs']})
    out['cases'] = cases
    out['controls'] |= {c for c in cases if 'CTRL' in c}
    reps = Counter()
    for (c, arm, rep) in out['runs']:
        reps[(c, arm)] += 1
    out['reps'] = max(reps.values()) if reps else 0
    out['both_arms'] = bool(cases) and sum(1 for c in cases if reps.get((c, 'base')) and reps.get((c, 'branch'))) >= max(1, len(cases) - 1)
    out['fingerprint'] = frozenset((c, a, r, round(v['cost'] or 0, 5)) for (c, a, r), v in out['runs'].items() if v['cost'])
    return out


# ---------------------------------------------------------------- gather
ext, prs = {}, {}
for f in glob.glob(X + '/ext/*.json'):
    j = jload(f)
    if j:
        ext[int(os.path.basename(f)[:-5])] = j
for f in glob.glob(X + '/prs/*.json'):
    j = jload(f)
    if j:
        prs[j['number']] = j

dirs = []
LOST = []  # rescope: LOCAL folders that no longer exist on disk (not data; listed, never candidates)
DROP_LOST = os.environ.get('FS_DROP_LOST') == '1'
for rel, (pr, kind) in LOCAL.items():
    if DROP_LOST and not os.path.exists(HOME + '/' + rel):
        LOST.append({'rel': rel, 'pr': pr, 'kind': kind})
        continue
    d = load_dir(HOME + '/' + rel)
    d.update(pr=pr, kind=kind, where='local machine', rel=rel)
    dirs.append(d)
for p in sorted(glob.glob(FLEET + '/ab-*')):
    d = load_dir(p)
    sha = os.path.basename(p).split('-')[-1]
    d.update(pr=FLEET_SHA.get(sha), kind='main', where='fleet VM', rel='pdrl-runs/' + os.path.basename(p))
    dirs.append(d)

# duplicates: a dir whose runs are all contained in an earlier/larger dir of the same PR
for d in dirs:
    d['dup_of'] = None
for d in dirs:
    if not d['fingerprint']:
        continue
    for e in dirs:
        if e is d or not e['fingerprint'] or e['dup_of'] or e['kind'] == 'dup':
            continue
        if d['fingerprint'] <= e['fingerprint'] and (len(d['fingerprint']) < len(e['fingerprint']) or (d['kind'] in ('dup', 'auto') and e['kind'] == 'main') or (d['kind'] == e['kind'] and d['rel'] > e['rel'])):
            d['dup_of'] = e['rel']
            break
    if d['kind'] == 'dup' and not d['dup_of']:
        d['dup_of'] = 'pooled/re-sliced copy of sibling runs'


def classify(d):
    if d['dup_of']:
        return 'duplicate or re-scored copy of another run'
    if not d['runs']:
        return 'no results on disk (launch aborted, faulted or dry run)'
    if not d['both_arms']:
        return 'one arm missing or incomplete'
    if d['kind'] == 'smoke' or d['reps'] < 2:
        return 'smoke run (1 rep per arm)'
    if not (d['has_report'] or d['aux']):
        return 'runs finished but never scored (no report, no checker output)'
    if d['pr'] is None:
        return 'no linked change record (infra check or unlinked run)'
    return None


for d in dirs:
    d['excl'] = classify(d)

# ---------------------------------------------------------------- match dirs to extracted experiments
def norm(c):
    return re.sub(r'-(W|M)$', '', c)


def ecases(e):
    return {norm(c) for k in ('finding_cases', 'control_cases', 'other_cases') for c in (e.get(k) or [])}


def primary_score_kind(d, e):
    if d['aux']:
        return 'aux'
    has_pass = any(v['pass'] is not None for v in d['runs'].values())
    ct = (e or {}).get('checker_type')
    if has_pass and ct in ('deterministic', 'both', None):
        return 'pass'
    return 'panel' if d['has_report'] else ('pass' if has_pass else None)


cands = []
for di, d in enumerate(dirs):
    if not d['runs'] or d['pr'] not in ext:
        continue
    for ei, e in enumerate(ext[d['pr']].get('experiments') or []):
        ec = ecases(e)
        dc = {norm(c) for c in d['cases']}
        jac = len(ec & dc) / len(ec | dc) if ec and dc else 0
        h = d.get('harness') or {}
        ho = d.get('harness_outcome') or {}
        vals = [(e.get('primary') or {}).get('delta'), (e.get('judge_secondary') or {}).get('delta')]
        close = any(isinstance(x, (int, float)) and isinstance(y, (int, float)) and abs(x - y) < 0.006 for x in vals for y in (h.get('delta'), ho.get('delta')))
        rid = any(os.path.basename(d['rel']) in str(r) or d['rel'] in str(r) for r in (e.get('run_ids') or []))
        sc = 3 * close + 2 * rid + jac + 0.5 * (e.get('reps_per_arm') == d['reps']) + 1.0 * (e.get('status') == 'completed' and (e.get('verdict_class') or '') != 'void')
        if jac >= 0.3 or close or rid:
            cands.append((sc, di, ei))
cands.sort(reverse=True)
m_dir, m_ext = {}, set()
for sc, di, ei in cands:
    key = (dirs[di]['pr'], ei)
    if di in m_dir or key in m_ext:
        continue
    m_dir[di] = ei
    m_ext.add(key)

# ---------------------------------------------------------------- anonymisation helpers
case_ids = {}


def anon_case(c):
    c = norm(c)
    if c not in case_ids:
        case_ids[c] = 'C%03d' % (len(case_ids) + 1)
    return case_ids[c]


SCRUB = [(r'(?i)\baida\s*\+|\bAidaPlus\b|\bAida\+', 'the general assistant'), (r'\bALayout\b', 'the layout agent'), (r'\bACustom\b', 'the custom-analog agent'),
         (r'\bARtl\b|\bARTL\b', 'the RTL agent'), (r'\bADV\b', 'the verification agent'), (r'\bAPD\b', 'the physical-design agent'),
         (r'\bAPackage\b', 'the packaging agent'), (r'\bAKnowledge\b', 'the knowledge assistant'), (r'\bAIP\b', 'the planning agent'),
         (r'\bASpecD\b', 'the spec-writing agent'), (r'\bAESD\b', 'the ESD agent'), (r'\bALab\b', 'the lab agent'), (r'\bACom\b', 'the communication agent'),
         (r'\bA(Design|Research|Director)\b', 'another agent'), (r'(?i)\bjev[ -]?[\d.]*', 'a small detector model'),
         (r'(?i)aidachip[\w-]*', 'the product'), (r'(?i)\brlnvr[\w-]*', 'field-campaign'), (r'#\d{3,5}\b', '[ref]'), (r'\bPR ?\d{4}\b', '[ref]'),
         (r'(?i)\b(spectre|virtuoso|calibre|xcelium|vcs|innovus|genus|pegasus|hspice|primetime|icv|cadence|synopsys|siemens|mentor|quantus|voltus|tempus|starrc|pvs|assura|ads|hfss|allegro|skill|ocean|maestro)\b', 'a commercial tool'),
         (r'(?i)\b(sky130\w*|ngspice|yosys|verilator)\b', 'an EDA tool or kit'),
         (r'(?i)\b(anthropic|openai|moonshot|coderabbit|kimi|gpt[\w.-]*|sonnet|opus[\w.-]*|claude[\w.-]*|k27|codex)\b', 'a model'),
         (r'(/Users|/home|/srv|~/)[^\s,;)]*', '[path]'), (r'\b[\w./-]+\.(py|md|json|sh|yaml|yml|txt|sch|v|sv)\b', '[file]'),
         (r'`[^`]*`', '[code]'), (r'\b[0-9a-f]{7,40}\b', '[hash]'), (r'(?i)\b(abdu\w*|abdoaom|hesham|islam\w*|hichem[\w-]*|dina|awsi|nizam|qiyas|burhan|zain|tawfiq|rashid|amin|farabi)\b', '[person]'),
         (r'\b[A-Z][A-Za-z]+(?:-[A-Z0-9][A-Za-z0-9]*){2,}\b', '[case]'), (r'(?i)\bA(Layout|Custom|Rtl|PD|Package|Knowledge|ESD|Lab|SpecD|Com)\b[\w-]*', 'an agent'), (r'(?i)@?aida[:\w+-]*', 'product'),
         (r"(?i)\bcustomer('s)?\b", 'user\\1'), (r'(?i)\bfoundry\b', 'vendor')]


def scrub(s, n=400):
    if s is None:
        return None
    s = str(s)
    for c in sorted(case_ids, key=len, reverse=True):
        s = s.replace(c, '[case]')
    for pat, rep in SCRUB:
        s = re.sub(pat, rep, s)
    s = re.sub(r'\s+', ' ', s).strip()
    return s[:n]


CT = {'prompt rule': 'prompt rule', 'skill text': 'skill text', 'tool/backend code': 'tool or backend code', 'refactor (prompt restructure)': 'refactor (prompt restructure)',
      'model/effort': 'model or effort', 'guard/hook': 'guard or hook', 'mixed': 'mixed', 'other': 'other'}
VC = {'proven gain': 'proven gain', 'no change (non-inferiority met)': 'no change', 'not proven': 'not proven', 'failed': 'failed', 'void': 'void'}


def vclass(v):
    v = (v or '').lower()
    for k, x in VC.items():
        if v.startswith(k.split(' (')[0]):
            return x
    return None


def ts(s):
    return (s or '')[:19].replace(' ', 'T')


def prereg_info(pr, start, e):
    p = (e or {}).get('prereg') or {}
    present = p.get('present')
    j = prs.get(pr) or {}
    cts = sorted(ts(c['createdAt']) for c in j.get('comments', []) if re.search(r'(?i)pre-?regist', c.get('body') or '')
                 and c['author']['login'] not in ('coderabbitai', 'github-actions'))
    files = [f['path'] for f in j.get('files', []) if re.search(r'(?i)prereg', f['path'])]
    predates, basis = None, None
    if start and cts and cts[0] < ts(start):
        predates, basis = True, 'review-thread comment timestamp earlier than run start'
    elif start and files:
        t = None
        for f in files:
            try:
                o = subprocess.run(['git', '-C', REPO, 'log', '--diff-filter=A', '--format=%cI', 'origin/main', '--', f], capture_output=True, text=True).stdout.split()
                if o:
                    t = min(t, ts(o[-1])) if t else ts(o[-1])
            except Exception:
                pass
        if t and t < ts(start):
            predates, basis = True, 'registration file commit time earlier than run start'
        else:
            predates, basis = None, 'registration file exists; its commit time on the main branch is the merge time, so order is not provable'
    elif start and cts:
        predates, basis = False, 'earliest registration comment is later than run start'
    elif present:
        basis = 'registration text only in the editable change description; no timestamp to check'
    if present is None and (cts or files):
        present = True
    return {'present': present, 'predates_run': predates, 'basis': basis,
            'stated_before_run_in_text': p.get('stated_before_run'), 'replaces_earlier_registration': p.get('replaces_earlier')}


# ---------------------------------------------------------------- build records
records, pair_rows, maprows = [], [], []
change_ids = {}


def change_id(pr):
    if pr not in change_ids:
        change_ids[pr] = 'CH-%03d' % (len(change_ids) + 1)
    return change_ids[pr]


def majority_role(cases, agents=None):
    rs = Counter(r for r in map(role_of_case, cases) if r)
    if not rs and agents:
        rs = Counter(r for a in agents for p, r in ROLE if a.replace('+', 'Plus').replace('Aida Plus', 'AidaPlus').startswith(p))
    if not rs:
        return None
    top = rs.most_common()
    if len(top) > 1 and top[0][1] < 0.7 * sum(rs.values()):
        return 'multiple roles'
    return top[0][0]


def base_record(pr, e, d):
    j = ext.get(pr) or {}
    ch = j.get('change') or {}
    return {
        'change_type': CT.get(ch.get('change_type'), ch.get('change_type')),
        'change_description': scrub(ch.get('one_line'), 260),
        'outcome': {'landed': 'landed', 'parked': 'parked', 'reverted': 'reverted', 'closed-unmerged': 'parked (closed unmerged)', 'open': 'open'}.get(j.get('outcome'), j.get('outcome')),
        'outcome_note': scrub(j.get('outcome_note'), 220),
    }


cand_list = []  # (sort date, dict)
for di, d in enumerate(dirs):
    e = None
    if di in m_dir:
        e = ext[d['pr']]['experiments'][m_dir[di]]
    cand_list.append({'d': d, 'e': e, 'pr': d['pr'], 'date': ts(d['start'])[:10] if d.get('start') else (e or {}).get('run_date')})
for pr, j in sorted(ext.items()):
    for ei, e in enumerate(j.get('experiments') or []):
        if (pr, ei) in m_ext:
            continue
        cand_list.append({'d': None, 'e': e, 'pr': pr, 'date': e.get('run_date') or ((prs.get(pr) or {}).get('createdAt') or '')[:10], 'ei': ei})
cand_list.sort(key=lambda c: (c['date'] or '9999', c['pr'] or 0, (c['d'] or {}).get('rel', '') if c['d'] else 'zz%s' % c.get('ei')))

for n, c in enumerate(cand_list, 1):
    d, e, pr = c['d'], c['e'], c['pr']
    xid = 'AB-%03d' % n
    j = ext.get(pr) or {}
    rec = {'experiment_id': xid, 'change_id': change_id(pr) if pr else None, 'date': c['date'], 'provenance': 'raw' if d else 'reported'}
    # rescope: stable key (does not depend on sort order) and lost-raw flag
    rec['stable_key'] = ('pr:%s|dir:%s' % (pr, d['rel'])) if d else ('pr:%s|ext:%s' % (pr, c.get('ei')))
    rec['ext_index'] = (m_dir.get(next(i for i, x in enumerate(dirs) if x is d)) if d else c.get('ei'))
    rec['pr'] = pr
    rec['pr_has_lost_folder'] = bool((not d) and pr is not None and any(l['pr'] == pr for l in LOST))
    rec.update(base_record(pr, e, d))
    e_ = e or {}
    excl = None
    if d:
        excl = d['excl']
        if excl is None and vclass(e_.get('verdict_class')) == 'void':
            excl = 'declared void by the authors (raw run exists; reason in void_reason)'
    else:
        st = e_.get('status')
        vc = vclass(e_.get('verdict_class'))
        pm = e_.get('primary') or {}
        if st != 'completed' or vc in (None, 'void'):
            excl = 'reported as void, aborted, dry or superseded (no raw files found)'
        elif (e_.get('reps_per_arm') or 0) < 2:
            excl = 'smoke run (1 rep per arm)' if e_.get('reps_per_arm') == 1 else 'reps per arm not stated (reported only)'
        elif not j.get('has_ab'):
            excl = 'not a paired base-vs-changed agent run'
    rec['included'] = excl is None
    rec['exclusion_reason'] = excl
    cases = d['cases'] if d else sorted(ecases(e_))
    rec['agent_role'] = majority_role(cases, (j.get('change') or {}).get('agents'))
    rec['suite'] = (rec['agent_role'] + ' cases') if rec['agent_role'] else 'unassigned cases'
    rec['comparison_kind'] = 'same harness, two input forms (words vs marks)' if (d and d['same_harness']) else 'base harness vs changed harness'
    start = d['start'] if d else None
    rec['prereg'] = prereg_info(pr, start, e_) if pr else {'present': None, 'predates_run': None, 'basis': None}
    rec['void_reason'] = scrub(e_.get('void_reason'), 200)
    rec['accept_rule'] = scrub(e_.get('accept_rule'), 420)
    rec['primary_metric'] = scrub(e_.get('primary_metric'), 200)
    rec['checker_type'] = e_.get('checker_type')
    rec['judge_calibration'] = e_.get('judge_calibration')
    rec['model'] = None
    rec['where_run'] = d['where'] if d else e_.get('where_run')
    am = [scrub(a, 200) for a in (e_.get('amendments_after_registration') or [])]
    if d and d['aux_versions'] > 1:
        am.append('checker output re-scored: %d versions of the deterministic checker file on disk' % d['aux_versions'])
    rec['amendments'] = {'count': len(am), 'nature': am}
    rec['checker_bugs_found'] = [scrub(a, 200) for a in (e_.get('checker_bugs_found') or [])]
    pm = e_.get('primary') or {}
    rec['reported'] = {'base': pm.get('base'), 'branch': pm.get('branch'), 'delta': pm.get('delta'), 'ci95': pm.get('ci95'), 'p': pm.get('p'),
                       'unit': scrub(pm.get('unit'), 120), 'judge_delta': (e_.get('judge_secondary') or {}).get('delta'),
                       'judge_ci95': (e_.get('judge_secondary') or {}).get('ci95')} if e else None
    rec['verdict'] = {'class': vclass(e_.get('verdict_class')) or ('unclassified (no reported verdict found)' if d else None),
                      'reported_words': scrub(e_.get('verdict_reported'), 160), 'source': 'change-review text' if e else None}
    ctl = e_.get('controls') or {}
    rec['controls'] = {'n': ctl.get('n'), 'any_moved': bool(ctl.get('moved')) if e else None, 'moved_n': len(ctl.get('moved') or []) if e else None,
                       'direction': ctl.get('direction'), 'source': 'reported' if e else None}
    cr = e_.get('cost_usd') or {}
    rec['cost_usd'] = {'agents_reported': cr.get('agents'), 'judges_reported': cr.get('judges'), 'total_reported': cr.get('total'),
                       'agents_recorded': None, 'judges_recorded': None}
    rec['design'] = {'n_cases': len(cases) or None, 'reps_per_arm': (d['reps'] if d else e_.get('reps_per_arm')),
                     'n_finding': None, 'n_control': None, 'n_other': None}
    rec['cases_written_after_failure'] = j.get('cases_written_after_failure')
    rec['recomputed'] = None
    rec['reported_vs_recomputed'] = None
    rec['notes'] = []
    mrow = {'experiment_id': xid, 'change_id': rec['change_id'], 'pr': pr, 'run_dir': d['rel'] if d else '', 'ext_experiment_label': e_.get('label', ''),
            'duplicate_of': (d or {}).get('dup_of') or '', 'exclusion_reason': excl or '', 'case_ids': ' '.join(cases)}
    if d and d['runs']:
        kind = primary_score_kind(d, e)
        fnd = {norm(x) for x in (e_.get('finding_cases') or [])}
        oth = {norm(x) for x in (e_.get('other_cases') or [])}
        ctrl_e = {norm(x) for x in (e_.get('control_cases') or [])}
        pre = {norm(x) for x in (j.get('cases_preexisting') or [])}
        roles = {}
        for cs in d['cases']:
            nc_ = norm(cs)
            if cs in d['controls'] or nc_ in ctrl_e:
                roles[cs] = 'control'
            elif nc_ in fnd:
                roles[cs] = 'finding'
            elif nc_ in oth or nc_ in pre:
                roles[cs] = 'other'
            elif not fnd and e is None and not re.search(r'-(LOW|MED|HIGH)-\d+$', cs):
                roles[cs] = 'finding'
            elif fnd:
                roles[cs] = 'other'
            else:
                roles[cs] = 'finding' if not re.search(r'-(LOW|MED|HIGH)-\d+$', cs) else 'other'
        rc = Counter(roles.values())
        rec['design'].update(n_finding=rc.get('finding', 0), n_control=rc.get('control', 0), n_other=rc.get('other', 0))
        rec['primary_metric_raw'] = {'aux': 'deterministic checker written for the experiment (per-run pass or target accuracy)',
                                     'pass': 'deterministic outcome checks: run passes if every judged check passes',
                                     'panel': 'judge-panel mean score in [0,1]'}.get(kind)
        if rec['checker_type'] is None:
            rec['checker_type'] = {'aux': 'deterministic', 'pass': 'deterministic', 'panel': 'judge'}.get(kind)
        errs = 0
        if excl is None:
            for cs in d['cases']:
                for rep in range(d['reps']):
                    b, br = d['runs'].get((cs, 'base', rep)), d['runs'].get((cs, 'branch', rep))
                    if not b or not br:
                        continue
                    errs += bool(b['error']) + bool(br['error'])
                    def sc(x):
                        return x['aux'] if kind == 'aux' else x['pass'] if kind == 'pass' else x['panel']
                    preflag = 'yes' if norm(cs) in pre else ('no' if (roles[cs] == 'finding' and j.get('cases_written_after_failure')) else 'unknown')
                    pair_rows.append({'experiment_id': xid, 'case_id': anon_case(cs), 'case_role': roles[cs], 'case_preexisting': preflag, 'rep': rep,
                                      'base_score': sc(b), 'branch_score': sc(br), 'score_kind': {'aux': 'deterministic', 'pass': 'deterministic', 'panel': 'judge panel'}[kind],
                                      'base_panel': b['panel'], 'branch_panel': br['panel'], 'base_pass': b['pass'] if b['pass'] is not None else (b['aux'] if kind == 'aux' else None),
                                      'branch_pass': br['pass'] if br['pass'] is not None else (br['aux'] if kind == 'aux' else None),
                                      'base_cost_usd': b['cost'], 'branch_cost_usd': br['cost']})
        rec['errored_runs'] = errs
        costs = [v['cost'] for v in d['runs'].values() if v['cost'] is not None]
        rec['cost_usd']['agents_recorded'] = round(sum(costs), 2) if costs else None
        rec['cost_usd']['judges_recorded'] = d.get('judge_cost')
        rec['model'] = 'frontier model, %s effort' % d.get('effort') if d.get('effort') else None
        rec['harness_report'] = {'panel': d.get('harness'), 'outcome_checks': d.get('harness_outcome'),
                                 'controls_present': d.get('nc_present'), 'controls_moved_n': len(d.get('nc_moved') or []),
                                 'deterministic_checker_verdict': scrub(d.get('aux_verdict'), 80)}
        moved_h = len(d.get('nc_moved') or [])
        if rec['controls']['n'] is None:
            rec['controls']['n'] = rc.get('control', 0)
        rec['controls']['moved_n_harness_report'] = moved_h
        if not e:
            rec['controls'].update(any_moved=bool(moved_h), moved_n=moved_h, source='harness report')
        elif moved_h and not rec['controls']['any_moved']:
            rec['notes'].append('harness report flags %d control(s) as moved (judge-panel rule) but the review text reports none moved' % moved_h)
    records.append(rec)
    maprows.append(mrow)

# recompute from the pair rows through analysis.py (single source of the statistics)
by = defaultdict(lambda: defaultdict(list))
for r in pair_rows:
    by[r['experiment_id']][r['case_id']].append({k: ('' if v is None else str(v)) for k, v in r.items()})
for rec in records:
    if rec['provenance'] != 'raw' or not rec['included']:
        continue
    cases = by.get(rec['experiment_id'])
    if not cases or not A.exp_pairs(cases):
        rec['included'] = False
        rec['exclusion_reason'] = 'runs finished but never scored (no report, no checker output)'
        continue
    rc = A.recompute(cases)
    rec['recomputed'] = rc
    rep = rec['reported'] or {}
    g = rc.get('gain') or {}
    al = rc.get('all_cases') or {}
    best = None
    gp, ap = A.exp_pairs(cases, {'finding'}, col='panel'), A.exp_pairs(cases, col='panel')
    def dl(pp):
        return (sum(sum(y) / len(y) - sum(x) / len(x) for x, y in pp.values()) / len(pp)) if pp else None
    rvals = (('recomputed gain-case delta (primary score)', g.get('delta')), ('recomputed all-case delta (primary score)', al.get('delta')),
             ('recomputed gain-case delta (judge panel)', dl(gp)), ('recomputed all-case delta (judge panel)', dl(ap)))
    unit = str(rep.get('unit') or '').lower()
    comparable = not any(w in unit for w in ('usd', 'token', 'row', 'call', 'second', 'word', 'char', 'count'))
    for name, val in (('reported primary delta', rep.get('delta')), ('reported judge delta', rep.get('judge_delta'))):
        if not isinstance(val, (int, float)) or (name == 'reported primary delta' and not comparable):
            continue
        rb = rep.get('base') if name == 'reported primary delta' else None
        if isinstance(rb, (int, float)) and rb > 1.0 and 'point' not in unit and '%' not in unit:
            continue
        cand_v = [val] if abs(val) <= 1.0 else []
        if ('point' in unit or '%' in unit or abs(val) > 1.0) and abs(val) <= 100:
            cand_v.append(val / 100.0)
        for v in cand_v:
            for rname, rv in rvals:
                if rv is None:
                    continue
                diff = abs(v - rv)
                if best is None or diff < best['abs_diff']:
                    best = {'reported': v, 'reported_field': name, 'recomputed': rv, 'recomputed_field': rname, 'abs_diff': diff}
    if best:
        vc = rec['verdict']['class']
        best['reported_verdict'] = vc
        best['uniform_rule_reading'] = 'accept' if rc['pd_rule_accept'] else (g.get('reading') or 'n/a')
        rec['reported_vs_recomputed'] = best
    if rec['controls'].get('source') == 'harness report' or rec['controls']['any_moved'] is None:
        pass
    rec['controls']['moved_down_recomputed'] = len(rc['controls']['moved_down'])

# a reported-only experiment of a change that also has an unmatched raw run may be that same run: do not count it twice
unmatched_raw = {r['change_id'] for r in records if r['included'] and r['provenance'] == 'raw' and r['reported'] is None}
for rec in records:
    if rec['included'] and rec['provenance'] == 'reported' and rec['change_id'] in unmatched_raw:
        rec['included'] = False
        rec['exclusion_reason'] = 'reported-only entry that may be the same run as an unmatched raw run of the same change'
inc_ids = {r['experiment_id'] for r in records if r['included']}
pair_rows = [r for r in pair_rows if r['experiment_id'] in inc_ids]
for rec in records:
    if not rec['notes']:
        rec['notes'] = None

with open(HERE + '/ab_dataset.jsonl', 'w') as f:
    for r in records:
        f.write(json.dumps(r, default=str) + '\n')
cols = ['experiment_id', 'case_id', 'case_role', 'case_preexisting', 'rep', 'base_score', 'branch_score', 'score_kind', 'base_panel', 'branch_panel',
        'base_pass', 'branch_pass', 'base_cost_usd', 'branch_cost_usd']
with open(HERE + '/pairs.csv', 'w', newline='') as f:
    w = csv.DictWriter(f, cols)
    w.writeheader()
    for r in pair_rows:
        w.writerow({k: ('' if r[k] is None else r[k]) for k in cols})
with open(HERE + '/INTERNAL_mapping.csv', 'w', newline='') as f:
    f.write('# INTERNAL - NOT FOR RELEASE. Maps anonymous ids to real change-review numbers, run directories and case ids.\n')
    w = csv.DictWriter(f, ['kind', 'experiment_id', 'change_id', 'pr', 'run_dir', 'ext_experiment_label', 'duplicate_of', 'exclusion_reason', 'case_ids'])
    w.writeheader()
    for m in maprows:
        w.writerow({'kind': 'experiment', **m})
    for c, a in sorted(case_ids.items(), key=lambda x: x[1]):
        w.writerow({'kind': 'case', 'experiment_id': a, 'case_ids': c})
json.dump(LOST, open(HERE + '/lost_dirs.json', 'w'), indent=1)
print('lost local folders dropped', len(LOST))
print('candidates', len(records), 'included', len(inc_ids), 'raw', sum(1 for r in records if r['included'] and r['provenance'] == 'raw'),
      'pairs', len(pair_rows), 'cases', len(case_ids))
print(Counter(r['exclusion_reason'] for r in records if not r['included']))
