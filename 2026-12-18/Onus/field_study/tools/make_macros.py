#!/usr/bin/env python3
"""Every one of the 190 generated paper macros (parts/_macros.tex, BEGIN/END GENERATED block) from the rescoped
field-study outputs. Writes macros_new.tex, macro_table.md and macros_new.json.

  python3 make_macros.py <run_dir> <stage_dir> <paper_macros.tex> <out_dir>

<stage_dir>/macros_out.json is build_numbers_fs.py's output on the rescoped run (the paper's own field-study
macro code). This script adds the macros the paper's build_overleaf step made from the same files
(false_win.rrsi.*, c_power.*, suites.*.pooled, by_role), the release-build ones (accept-rule features, agent
model), the worked example, headroom, the change-level suite re-reading and the public AnalogCoder delta.
"""
import ast, json, os, re, sys
RUN, STAGE, PM, OUT = sys.argv[1:5]
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

# formatting: the paper's own helpers (build_numbers_fs.py top section)
_src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'build_numbers_fs.py')).read()
_ns = {}
for node in ast.parse(_src).body:
    if isinstance(node, ast.FunctionDef) and node.name in ('esc', 'integer', 'pct', 'small_pct', 'pts', 'pts_bound', 'ci', 'usd', 'pval', 'word', 'camel', 'join_names'):
        exec(compile(ast.Module(body=[node], type_ignores=[]), 'build_numbers_fs.py', 'exec'), _ns)
    if isinstance(node, ast.Assign) and getattr(node.targets[0], 'id', '') == 'WORDS':
        exec(compile(ast.Module(body=[node], type_ignores=[]), 'build_numbers_fs.py', 'exec'), _ns)
globals().update(_ns)

J = lambda p: json.load(open(os.path.join(RUN, p)))
S, T = J('summary_numbers.json'), J('threat_numbers.json')
recs = [json.loads(l) for l in open(os.path.join(RUN, 'ab_dataset.jsonl')) if l.strip()]
inc = [r for r in recs if r['included']]
BN = {n: (t, s) for n, t, s in json.load(open(os.path.join(STAGE, 'macros_out.json')))['macros']}
PROBLEMS = json.load(open(os.path.join(STAGE, 'macros_out.json'))).get('problems', [])
SN, TN, RHN, VN = 'run/summary_numbers.json', 'run/threat_numbers.json', 'run/rule_hybrid.json', 'stage/field_study/verification_report.json'
GEN = {}  # name -> (tex, script:input, status, note)


def put(name, tex, src, status='COMPUTED', note=''):
    GEN[name] = (str(tex), src, status, note)


# ---- design constants (value does not depend on data): cite where defined
CONST = {
    'FSNullThreshold': 'analysis.py TOL = 0.2 (line 39; key control_delta_below_minus_0.2)',
    'FSAgreeTolerance': 'analysis.py reported_vs_recomputed tolerance 0.02 (line 606, key agree_within_0.02)',
    'FSHeldoutReps': 'analysis.py heldout_plan(reps=5) (line 504)',
    'FWSims': 'analysis.py false_win_study(n_sim=400) (line 247)',
    'FWBoot': 'analysis.py false_win_study(n_boot=1000) (line 247)',
    'FWKList': 'analysis.py false_win_study(ks=(1, 4, 8)) (line 247)',
    'FWSplitPerExperiment': 'analysis.py a1_split_half: 100 split-half comparisons per experiment (comparisons / n_experiments)',
    'FWRRSINull': 'analysis.py RRSI_NULL = 2000 (line 223)',
    'VerThreshold': 'verification design: re-extract a field for all when its sample error rate > 10% (tools/verification_report.py THRESHOLD)',
}

# ---- 1. everything build_numbers_fs.py already makes
for n, (t, s) in BN.items():
    src = s.replace('field_study/summary_numbers.json', SN).replace('field_study/threat_numbers.json', TN) \
           .replace('field_study/rule_hybrid.json', RHN).replace('field_study/verification_report.json', VN) \
           .replace('field_study/rule_variants.json', 'run/rule_variants.json')
    put(n, t, 'tools/build_numbers_fs.py: ' + src, 'CONSTANT' if n in CONST else 'COMPUTED', CONST.get(n, ''))

# ---- 2. false-win macros the paper's overleaf step added (same summary_numbers.json keys)
FW = S['false_win']
A1, RR, BK, PW = FW['a1_split_half'], FW['rrsi'], FW['b_best_of_k_null'], FW['c_power_on_reported_proven_gains']
src = 'tools/make_macros.py: ' + SN + ' false_win.'
put('FWSplitRRSI', small_pct(A1['rrsi_accept_rate']), src + 'a1_split_half.rrsi_accept_rate')
put('FWRRSINull', integer(RR['n_null_splits']), src + 'rrsi.n_null_splits', 'CONSTANT', CONST['FWRRSINull'])
put('FWRRSIDeltaZero', integer(RR['delta_zero_experiments']), src + 'rrsi.delta_zero_experiments')
for tag, i in (('Lo', 0), ('Med', 1), ('Hi', 2)):
    put('FWRRSIDelta' + tag, '{:.0f}'.format(100 * RR['delta_quartiles'][i]), src + 'rrsi.delta_quartiles[%d] (points)' % i)
for k in sorted(BK, key=int):
    put('FWRRSIK' + word(k), small_pct(BK[k]['rrsi_false_win_rate']), src + 'b_best_of_k_null.%s.rrsi_false_win_rate' % k)
put('FWPowerN', integer(PW['n_experiments']), src + 'c_power_on_reported_proven_gains.n_experiments')
put('FWRRSIPower', integer(PW['rrsi_accepts_real_data']), src + 'c_power_on_reported_proven_gains.rrsi_accepts_real_data')
put('FWPowerLtSix', integer(PW['experiments_lt6_differing_pairs']), src + 'c_power_on_reported_proven_gains.experiments_lt6_differing_pairs')

# ---- 3. suites / roles (overleaf step)
SU = S['suites']
DISP = {'custom-analog': 'circuit design'}
short = lambda n: n[:-len(' cases')] if n.endswith(' cases') else n
det = lambda n, p: '{} ({} points, 95\\% CI {})'.format(short(n), pts(p['delta']), ci(p['ci95']))
pf = [(n, x['pooled']['finding']) for n, x in SU.items() if (x['pooled'].get('finding') or {}).get('reading') == 'proven gain']
co = [(n, x['pooled']['finding']) for n, x in SU.items() if (x['pooled'].get('finding') or {}).get('ci_only_reading') == 'proven gain'
      and x['pooled']['finding'].get('reading') != 'proven gain']
src = 'tools/make_macros.py: ' + SN + ' suites.*.pooled.finding'
put('OLProvenFindingMin', pts(min(p['delta'] for _, p in pf)) if pf else 'none', src + ' (smallest proven gain)')
put('OLProvenFindingMax', pts(max(p['delta'] for _, p in pf)) if pf else 'none', src + ' (largest proven gain)')
put('OLProvenFindingDetail', join_names(det(n, p) for n, p in pf), src + ' (suites that read proven gain)')
put('OLCIOnlyDetail', join_names(det(n, p) for n, p in co), src + ' (ci_only_reading proven gain, reading not proven)')
put('OLCIOnlyPairs', join_names(str(p['n_pairs']) for _, p in co), src + '.n_pairs (interval-only suites)')
put('OLCIOnlyP', join_names('${:g}$'.format(p['p_gain']) for _, p in co), src + '.p_gain (interval-only suites)')
BR = S['by_role']
for tag, key in (('Layout', 'layout'), ('Circuit', 'custom-analog'), ('RTL', 'RTL')):
    put('OLRole' + tag, integer((BR.get(key) or {}).get('_n', 0)), 'tools/make_macros.py: ' + SN + ' by_role.%s._n' % key)

# ---- 4. judge calibration "not needed" bucket (judge-scored experiments whose calibration is "not needed")
jd = [r for r in inc if r['checker_type'] in ('judge', 'both')]
nn = sum(1 for r in jd if str(r.get('judge_calibration') or '').startswith('not needed'))
assert nn == T['judge_scored'] - T['judge_calibrated'] - T['judge_uncalibrated_stated'] - T['judge_calibration_not_stated']
put('FSJudgeCalNotNeeded', integer(nn), 'tools/make_macros.py: run/ab_dataset.jsonl included, checker_type judge|both, judge_calibration "not needed (deterministic)"')

# ---- 5. change-level suite re-reading
CB = J('cluster_by_change.json')
put('FSSuitesProvenChange', integer(CB['_suites_holding']), 'tools/cluster_by_change.py: ' + SN + ' suites.*.experiments (final_round gain.delta)')

# ---- 6. release-build features: accept-rule features (build_release.py ACCEPT_FEATURES on the same accept_rule text)
brs = open(os.path.join(RUN, 'INTERNAL_release_build', 'build_release.py')).read()
AF = next(ast.literal_eval(n.value) for n in ast.parse(brs).body if isinstance(n, ast.Assign) and getattr(n.targets[0], 'id', '') == 'ACCEPT_FEATURES')


def feats(a):
    if not a:
        return []
    f = [k for k, p in AF if re.search(p, a, re.I)]
    if 'smoke_or_gate_only' in f and len(a) > 60 and not re.search(r'must (fail|reproduce|pass on both)|^smoke', a, re.I):
        f.remove('smoke_or_gate_only')
    return f


fc = {k: sum(1 for r in inc if k in feats(r.get('accept_rule'))) for k, _ in AF}
src = 'tools/make_macros.py: run/ab_dataset.jsonl accept_rule x INTERNAL_release_build/build_release.py ACCEPT_FEATURES: '
put('FSRulePassCount', integer(fc['pass_count_threshold']), src + 'pass_count_threshold')
put('FSRuleCI', integer(fc['ci_excludes_zero_gain']), src + 'ci_excludes_zero_gain')
put('FSRulePointDelta', integer(fc['positive_point_delta']), src + 'positive_point_delta')
put('FSRuleCtl', integer(fc['controls_must_hold']), src + 'controls_must_hold')
AMJ = J('agent_models.json')['experiments']
rec_m = [r for r in inc if r.get('model')]
put('FSModelRecorded', integer(len(rec_m)), 'tools/make_macros.py: run/ab_dataset.jsonl included with a model field')
put('FSModelNotRecorded', integer(len(inc) - len(rec_m)), 'tools/make_macros.py: run/ab_dataset.jsonl included without a model field')
put('FSModelOpusMedium', integer(sum(1 for v in AMJ.values() if (v['model'], v['effort']) == ('claude-opus-5-5', 'medium'))),
    'tools/agent_models.py: run/agent_models.json (report.json meta.arms.base.model/effort of the surviving folders)')

# ---- 7. stage-0 headroom (build_numbers.py Round 7 code on the md-derived totals)
import decimal
HR = J('stage0_headroom.json')
rates, runs = [], 0
for sv in HR['suites'].values():
    for arms in sv['totals'].values():
        for arm, t in arms.items():
            runs += t['n']
            if arm == 'h0' and t['n']:
                rates.append(t['pass'] / t['n'])
phu = lambda x: '{}\\%'.format(decimal.Decimal(repr(100 * x)).quantize(decimal.Decimal('1'), rounding=decimal.ROUND_HALF_UP))
src = 'tools/headroom.py: ~/pdrl-paper-recovered/field_study/stage0_headroom.md per-case tables -> run/stage0_headroom.json '
put('FSHeadMin', phu(min(rates)), src + 'h0 pass/n (min)', note='from report text; raw run folders of the stage-0 check are not kept')
put('FSHeadMax', phu(max(rates)), src + 'h0 pass/n (max)', note='from report text')
put('FSHeadRuns', integer(runs), src + 'all runs', note='from report text')
put('FSHeadAgents', word(len(HR['suites'])).lower(), src + 'suites', note='from report text')

# ---- 8. worked example (Fig. 1 / App. A)
WE = J('worked_example.json')
src = 'tools/worked_example.py: TA3 origin/main docs/eval/dataset/gate_notice/PR8866_{retest_report,report,PREREGISTRATION}.md '
proxy = 'per-run pass = panel >= 0.6 (report threshold); deterministic per-run checks of the lost folders are not kept'
put('OLExDelta', '${:+.1f}$'.format(WE['OLExDelta']), src + 'recomputed gain delta', note=proxy)
put('OLExCI', '[{}, {}]'.format(*['${:+.0f}$'.format(x) for x in WE['OLExCI']]), src + 'recomputed gain ci95', note=proxy)
put('OLExP', '{:.3f}'.format(WE['OLExP']), src + 'recomputed gain p_gain', note=proxy)
for k in ('OLExReps', 'OLExPairs', 'OLExRuns'):
    put(k, integer(WE[k]), src + k, note=proxy if k == 'OLExPairs' else '')
for k in ('OLExCaseOneBase', 'OLExCtlOneBase', 'OLExCaseTwoBase', 'OLExCtlTwoBase', 'OLExRoneCtlBase', 'OLExRoneCtlChg', 'OLExOwnBase', 'OLExOwnChg'):
    put(k, WE[k], src + k, note=proxy)
put('OLExOwnMargin', WE['OLExOwnMargin'], src + 'registration rule 1 "base pass count + N"')
for k in ('OLExCostAgents', 'OLExCostJudges', 'OLExCostBaseArm'):
    put(k, usd(WE[k]), src + k + ' (per-run cost $ column / judge cost line)')

# ---- 9. public AnalogCoder delta (PD-RL repo, reproduced by scripts/reproduce.sh check --only analogcoder)
pr = json.load(open(os.path.join(RUN, 'pdrl_analogcoder_check.json')))
put('PubAcDelta', '${:+.1f}$'.format(pr['delta_points']), 'PD-RL@b22bcf2 scripts/reproduce.sh check --only analogcoder (results/analogcoder_2026-11-11)',
    'CONSTANT', 'public benchmark, not field-study data; reproduce check: ' + pr['check'])

# ---- 10. macros added at sign-off (numbers that were typed into the prose)
src = 'tools/make_macros.py: ' + SN + ' '
put('FSGainEffN', integer(S['proven_gain_effect_n_all']), src + 'proven_gain_effect_n_all')
put('FSCostPartialN', integer(S['cost_partial_n']), src + 'cost_partial_n')
put('FSReextractedIncluded', integer(T['included_reextracted']), 'tools/make_macros.py: ' + TN + ' included_reextracted')
put('FSNotReextracted', integer(T['included_not_reextracted']), 'tools/make_macros.py: ' + TN + ' included_not_reextracted')
put('FSNotReextractedChanges', integer(T['included_not_reextracted_changes']), 'tools/make_macros.py: ' + TN + ' included_not_reextracted_changes')
put('FSSuitesProvenChangeWord', 'none' if CB['_suites_holding'] == 0 else word(CB['_suites_holding']).lower(), 'tools/cluster_by_change.py: _suites_holding (as a word)')
# change-level layout reading (the suite with the proven pooled finding gain)
pfs = [n for n, _ in pf]
LS = pfs[0] if pfs else 'layout cases'
cl = CB[LS]
put('OLChgSuiteChanges', word(SU[LS]['n_changes']).lower(), src + 'suites.%s.n_changes' % LS)
put('OLChgN', word(cl['changes_last_round']).lower(), 'tools/cluster_by_change.py: run/cluster_by_change.json %s.changes_last_round' % LS)
put('OLChgMean', '${:+.1f}$'.format(cl['mean_delta_points']), 'tools/cluster_by_change.py: run/cluster_by_change.json %s.mean_delta_points' % LS)
put('OLChgCI', '[{}, {}]'.format(*['${:+.1f}$'.format(v) for v in cl['boot95']]), 'tools/cluster_by_change.py: run/cluster_by_change.json %s.boot95' % LS)
put('OLChgP', '{:g}'.format(cl['signflip_p_gain']), 'tools/cluster_by_change.py: run/cluster_by_change.json %s.signflip_p_gain' % LS)
put('OLChgMinP', '{:.3f}'.format(2 ** -cl['changes_last_round']), 'tools/cluster_by_change.py: 2^-changes_last_round of %s' % LS)
# circuit-design finding cases (the not-proven suite with a negative gain)
cf = SU['custom-analog cases']['pooled']['finding']
put('OLCircuitDrop', '{:.0f}'.format(-100 * cf['delta']), src + 'suites."custom-analog cases".pooled.finding.delta (points, sign dropped)')
put('OLCircuitCI', ci(cf['ci95']), src + 'suites."custom-analog cases".pooled.finding.ci95')
put('OLCircuitPLoss', '{:.3f}'.format(cf['p_loss']), src + 'suites."custom-analog cases".pooled.finding.p_loss')
nf_cases = [n for n, x in SU.items() if (x['pooled'].get('finding') or {}).get('distinct_cases')]
put('OLSuitesNotProvenWithCases', word(sum(1 for n in nf_cases if SU[n]['pooled']['finding'].get('reading') != 'proven gain')).lower(),
    src + 'suites.*.pooled.finding (with cases, reading not proven gain)')
# control intervals near zero (Fig. suites caption)
lc, pc = SU['layout cases']['pooled']['control'], SU['packaging cases']['pooled']['control']
put('OLCtlLoLayout', '${:+.1f}$'.format(100 * lc['ci95'][0]), src + 'suites."layout cases".pooled.control.ci95[0]')
put('OLCtlLoPackaging', '${:+.1f}$'.format(100 * pc['ci95'][0]), src + 'suites."packaging cases".pooled.control.ci95[0]')
phc = SU['physical-design cases']['pooled']['control']
put('OLCtlPhysCI', ci(phc['ci95']), src + 'suites."physical-design cases".pooled.control.ci95')
put('OLCtlPhysDiffering', word(phc['n_differing']).lower(), src + 'suites."physical-design cases".pooled.control.n_differing')
put('OLCtlPhysPairs', word(phc['n_pairs']).lower(), src + 'suites."physical-design cases".pooled.control.n_pairs')
# moved-control rounds whose change landed and that are followed by a later included round of the same change
order = sorted(inc, key=lambda r: (r['date'] or '', r['experiment_id']))
pos = {r['experiment_id']: i for i, r in enumerate(order)}
mv = [r for r in inc if r['experiment_id'] in S['controls']['moved_ids'] and r['outcome'] == 'landed']
later = sum(1 for r in mv if any(q['change_id'] == r['change_id'] and pos[q['experiment_id']] > pos[r['experiment_id']] for q in inc))
assert len(mv) == S['controls']['moved_then_outcome'].get('landed', 0)
put('FSCtlMovedLandedLater', integer(later), 'tools/make_macros.py: run/ab_dataset.jsonl moved-control rounds of landed changes with a later included round')
# worked example, round 1
src = 'tools/worked_example.py: gate-notice run reports '
put('OLExRoneFinding', integer(WE['OLExRoneFinding']), src + 'round1_finding_cases')
put('OLExRoneDelta', '${:+.1f}$'.format(WE['OLExRoneDelta']), src + 'round1_gain.delta')
put('OLExRoneCI', '[{}, {}]'.format(*['${:+.0f}$'.format(x) for x in WE['OLExRoneCI']]), src + 'round1_gain.ci95')
put('OLExRoneP', '{:.4f}'.format(WE['OLExRoneP']), src + 'round1_gain.p_gain')
assert WE['OLExRoneReading'] == 'proven gain'

# ---------------------------------------------------------------- compare with the paper's 190
txt = open(PM).read()
blk = txt.split('BEGIN GENERATED', 1)[1].split('END GENERATED', 1)[0]
orig = []
for l in blk.split('\n'):
    m = re.match(r'\\newcommand\{\\([A-Za-z]+)\}\{(.*)\}%\s*(.*)$', l.strip())
    if m:
        orig.append(m.groups())
rows, cnt, lines = [], {}, ['% GENERATED by rescope/tools/make_macros.py from surviving inputs only (rescope/reproduce.sh). Drop-in for the',
                            '% field-study block of parts/_macros.tex; same names. Status per macro in macro_table.md.', '']
for i, (n, old, osrc) in enumerate(orig, 1):
    if n in GEN:
        tex, src, st, note = GEN[n]
    else:
        tex, src, st, note = None, '-', 'NO DATA', 'no surviving input produces it (old source: %s)' % osrc
    cnt[st] = cnt.get(st, 0) + 1
    same = 'same' if tex == old else ('changed' if tex is not None else '-')
    rows.append({'n': i, 'name': n, 'old': old, 'new': tex, 'status': st, 'source': src, 'note': note, 'vs_old': same})
    if tex is None:
        lines.append('%% \\newcommand{\\%s}{%s}%% NO DATA: %s' % (n, old, note))
    else:
        lines.append('\\newcommand{\\%s}{%s}%% %s [%s]%s' % (n, tex, src, st, (' ' + note) if note else ''))
seen = {r['name'] for r in rows}
for n in GEN:
    if n not in seen and n not in BN:
        tex, src, st, note = GEN[n]
        cnt[st] = cnt.get(st, 0) + 1
        rows.append({'n': len(rows) + 1, 'name': n, 'old': None, 'new': tex, 'status': st, 'source': src, 'note': note, 'vs_old': 'new'})
        lines.append('\\newcommand{\\%s}{%s}%% %s [%s]%s' % (n, tex, src, st, (' ' + note) if note else ''))
open(os.path.join(OUT, 'macros_new.tex'), 'w').write('\n'.join(lines) + '\n')


def tag(src):
    """Short neutral source tag for the paper: script:key, no paths or notes."""
    m = re.match(r'(?:tools/)?([\w.]+\.py)(?:@\w+)?:\s*(.*)$', src) or re.match(r'(PD-RL)@\w+ (.*)$', src)
    if not m:
        return src
    script, rest = m.groups()
    rest = re.sub(r'TA3 origin/main docs/eval/dataset/gate_notice/PR8866_\{[^}]*\}\.md', 'gate-notice run reports', rest)
    rest = re.sub(r'~/\S*/(\S+)', r'\1', rest)                 # drop home directories
    rest = re.sub(r'\brun/|\bstage/field_study/|\bINTERNAL_release_build/', '', rest)
    rest = re.sub(r'\s+', ' ', rest).strip()
    return '%s:%s' % (script, rest)


clean = ['% Generated by tools/make_macros.py (reproduce.sh); each comment names script:key.', '']
for r in rows:
    if r['new'] is not None:
        clean.append('\\newcommand{\\%s}{%s}%% %s' % (r['name'], r['new'], tag(r['source'])))
open(os.path.join(OUT, 'macros_paper.tex'), 'w').write('\n'.join(clean) + '\n')
json.dump({'rows': rows, 'counts': cnt, 'problems': PROBLEMS}, open(os.path.join(OUT, 'macros_new.json'), 'w'), indent=1)
md = ['# Field-study macros, rescoped (190)', '',
      'Status: COMPUTED = produced by a script from surviving inputs; CONSTANT = design constant or public result (source cited); NO DATA = nothing surviving produces it.',
      '`vs old`: same / changed against the value in the paper today.', '',
      'Counts: ' + ', '.join('%s %d' % kv for kv in sorted(cnt.items())) + ' | same as paper: %d, changed: %d' % (
          sum(r['vs_old'] == 'same' for r in rows), sum(r['vs_old'] == 'changed' for r in rows)), '',
      '| # | macro | old | new | vs old | status | source (script: input key) | note |', '|---|---|---|---|---|---|---|---|']
cell = lambda s: str(s if s is not None else '').replace('|', '\\|').replace('\n', ' ')
for r in rows:
    md.append('| %d | %s | %s | %s | %s | %s | %s | %s |' % (r['n'], r['name'], cell(r['old']), cell(r['new']), r['vs_old'], r['status'], cell(r['source']), cell(r['note'])))
md += ['', '## Prose facts build_numbers.py asserts that the rescoped data no longer supports', ''] + ['- ' + p for p in PROBLEMS]
open(os.path.join(OUT, 'macro_table.md'), 'w').write('\n'.join(md) + '\n')
print(cnt, 'same', sum(r['vs_old'] == 'same' for r in rows), 'changed', sum(r['vs_old'] == 'changed' for r in rows))
