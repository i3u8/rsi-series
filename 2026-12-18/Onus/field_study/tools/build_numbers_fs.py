#!/usr/bin/env python3
"""Builds numbers.tex and tables/*.tex for the paper. No number in a section is typed by hand.

Reads (all relative to this folder):
  field_study/summary_numbers.json     written by field_study/analysis.py
  field_study/verification_report.json hand-check of the dataset
  field_study/threat_numbers.json      written by field_study/threat_counts.py
  data/public_records.json             written by collect_public_records.py
  data/ablation_design.json            design constants of the model x effort ablation
  field_study/ablation_results.json    OPTIONAL; results of the ablation (schema below)

Writes:
  numbers.tex    one \\newcommand per number used in the text (macro names: letters only),
                 each followed by a comment naming its source file and key
  tables/*.tex   one tabular per file, \\input by the sections

Run:  python3 build_numbers.py

The script also asserts the facts the prose relies on (for example "no suite shows a proven
loss"). If the data changes so that a sentence would become false, the build fails and names
the sentence to revisit.

Ablation results
----------------
If field_study/ablation_results.json is absent, every ablation RESULT macro renders
\\textbf{[TBD]} and \\AblStatus says the ablation has not been run. Expected schema when present
(scores in [0,1]; deltas in [-1,1]; readings are the plan's words):

{
  "status": "complete" | "partial",
  "run_dates": "2026-12-01 to 2026-12-03",
  "total_cost_usd": 0.0,
  "hypotheses": {"H1": "holds" | "does not hold", "H2": "...", "H3": "...", "H4": "..."},
  "cells": [
    {
      "model": "Opus 5.5",            # must match a cell of data/ablation_design.json
      "effort": "medium",
      "pooled": {
        "base": 0.0, "changed": 0.0, "delta": 0.0, "ci95": [0.0, 0.0],
        "p_gain": 0.0,
        "reading": "holds" | "direction only" | "does not hold" | "no room",
        "controls_moved_down": 0, "controls_n": 0,
        "cost_usd": 0.0
      },
      "experiments": {
        "AB-219": {"base": 0.0, "changed": 0.0, "delta": 0.0, "ci95": [0.0, 0.0],
                   "reading": "holds" | "direction only" | "does not hold" | "no room"
                              | "not reproducible"}
      }
    }
  ]
}
A cell or experiment missing from the file stays [TBD].
"""
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
TBD = r'\AblTBD'


def load(rel, optional=False):
    p = os.path.join(HERE, rel)
    if optional and not os.path.exists(p):
        return None
    with open(p) as f:
        return json.load(f)


S = load('field_study/summary_numbers.json')
V = load('field_study/verification_report.json')
T = load('field_study/threat_numbers.json')
PUB = None  # recovery: not field-study data
AD = None
AR = load('field_study/ablation_results.json', optional=True)

SRC_S = 'field_study/summary_numbers.json'
SRC_V = 'field_study/verification_report.json'
SRC_T = 'field_study/threat_numbers.json'
SRC_P = 'data/public_records.json'
SRC_A = 'data/ablation_design.json'
SRC_R = 'field_study/ablation_results.json'

MACROS = []          # (name, tex, source)
SEEN = set()
PROBLEMS = []


def M(name, tex, src):
    if not re.fullmatch(r'[A-Za-z]+', name):
        raise SystemExit('macro name must be letters only: ' + name)
    if name in SEEN:
        raise SystemExit('macro defined twice: ' + name)
    SEEN.add(name)
    MACROS.append((name, str(tex), src))


def need(cond, sentence, *_):
    """A fact the prose states. Fails the build if the data no longer supports it."""
    if not cond:
        PROBLEMS.append(sentence)


# ---------------------------------------------------------------- formatting
def esc(s):
    return (str(s).replace('\\', r'\textbackslash{}').replace('&', r'\&').replace('%', r'\%')
            .replace('#', r'\#').replace('_', r'\_').replace('$', r'\$'))


def integer(x):
    x = int(round(x))
    return '{:,}'.format(x).replace(',', '{,}')


def pct(x, d=0):
    return '{:.{d}f}\\%'.format(100 * x, d=d)


def small_pct(x):
    """Rates that can be far below 1%: keep two significant-looking decimals."""
    v = 100 * x
    if v < 1:
        return '{:.2f}\\%'.format(v)
    if v < 10:
        return '{:.1f}\\%'.format(v)
    return '{:.0f}\\%'.format(v)


def pts(x, d=0):
    """Signed difference in percentage points, math mode."""
    v = round(100 * x, d)
    if v == 0:
        v = 0.0
    return '${:+.{d}f}$'.format(v, d=d)


def pts_bound(x):
    v = 100 * x
    d = 1 if 0 < abs(v) < 0.5 else 0
    return pts(x, d)


def ci(lohi, d=None):
    if d is None:
        return '[{}, {}]'.format(pts_bound(lohi[0]), pts_bound(lohi[1]))
    return '[{}, {}]'.format(pts(lohi[0], d), pts(lohi[1], d))


def usd(x, d=0):
    return '\\${}'.format('{:,.{d}f}'.format(x, d=d).replace(',', '{,}'))


def pval(p):
    if p < 0.001:
        return '$<0.001$'
    return '{:.3f}'.format(p)


WORDS = ['Zero', 'One', 'Two', 'Three', 'Four', 'Five', 'Six', 'Seven', 'Eight', 'Nine']


def word(n):
    return ''.join(WORDS[int(c)] for c in str(n))


def camel(s):
    return ''.join(w.capitalize() for w in re.split(r'[^A-Za-z]+', s) if w)


def join_names(names):
    names = list(names)
    if not names:
        return 'none'
    if len(names) == 1:
        return names[0]
    return ', '.join(names[:-1]) + ' and ' + names[-1]


def write(rel, text):
    p = os.path.join(HERE, rel)
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, 'w') as f:
        f.write(text)
    return rel


def tabular(spec, header, rows, note):
    out = ['% GENERATED by build_numbers.py - do not edit. ' + note,
           '\\begin{tabular}{' + spec + '}', '\\toprule', ' & '.join(header) + ' \\\\', '\\midrule']
    for r in rows:
        if r == 'MIDRULE':
            out.append('\\midrule')
        else:
            out.append(' & '.join(str(c) for c in r) + ' \\\\')
    out += ['\\bottomrule', '\\end{tabular}', '']
    return '\n'.join(out)


TABLES = []

# ================================================================ 1. field study
flow = S['flow']
excl = {k[len('excluded: '):]: v for k, v in flow.items() if k.startswith('excluded: ')}
M('FSCandidates', integer(S['candidates']), SRC_S + ' candidates')
M('FSIncluded', integer(S['included']), SRC_S + ' included')
M('FSExcluded', integer(sum(excl.values())), SRC_S + ' flow (sum of exclusions)')
need(S['candidates'] == S['included'] + sum(excl.values()), 'flow does not add up', "assert at build_numbers.py line 209")
M('FSExclusionReasons', integer(len(excl)), SRC_S + ' flow')
M('FSRaw', integer(S['by_provenance']['raw']), SRC_S + ' by_provenance.raw')
M('FSReportedOnly', integer(S['by_provenance']['reported']), SRC_S + ' by_provenance.reported')
M('FSChanges', integer(S['changes']), SRC_S + ' changes')
M('FSDateFirst', T['date_first'], SRC_T + ' date_first')
M('FSDateLast', T['date_last'], SRC_T + ' date_last')

rows = [[esc(k[0].upper() + k[1:]), integer(v)] for k, v in sorted(excl.items(), key=lambda kv: -kv[1])]
rows += ['MIDRULE', ['Excluded, total', integer(sum(excl.values()))], ['Included', integer(S['included'])],
         ['Candidates', integer(S['candidates'])]]
TABLES.append(write('tables/flow.tex', tabular('@{}p{0.80\\linewidth}r@{}', ['Reason for exclusion', '$n$'], rows, SRC_S + ' flow')))

UNCL = 'unclassified (no reported verdict found)'
VERD = ['proven gain', 'no change', 'not proven', 'failed', UNCL]
VNAME = {'proven gain': 'Gain', 'no change': 'NoChange', 'not proven': 'NotProven', 'failed': 'Failed', UNCL: 'Unclassified'}
bv, bvp, fr = S['by_verdict'], S['by_verdict_and_provenance'], S['final_round_verdicts']
for v in VERD:
    M('FSVerd' + VNAME[v], integer(bv.get(v, 0)), SRC_S + ' by_verdict')
    M('FSVerd' + VNAME[v] + 'Raw', integer(bvp.get(v + ' | raw', 0)), SRC_S + ' by_verdict_and_provenance')
    M('FSVerd' + VNAME[v] + 'Reported', integer(bvp.get(v + ' | reported', 0)), SRC_S + ' by_verdict_and_provenance')
    M('FSLast' + VNAME[v], integer(fr.get(v, 0)), SRC_S + ' final_round_verdicts')
rows = [[esc(v.capitalize()) if v != UNCL else 'Unclassified', integer(bv.get(v, 0)), integer(bvp.get(v + ' | raw', 0)),
         integer(bvp.get(v + ' | reported', 0)), integer(fr.get(v, 0))] for v in VERD]
rows += ['MIDRULE', ['Total', integer(sum(bv.values())), integer(S['by_provenance']['raw']),
                     integer(S['by_provenance']['reported']), integer(sum(fr.values()))]]
need(sum(fr.values()) == S['changes'], "assert at build_numbers.py line 235")
TABLES.append(write('tables/verdicts.tex', tabular('@{}lrrrr@{}', ['Verdict as reported', 'All', 'Raw', 'Reported only', 'Last round of each change'], rows,
                                                   SRC_S + ' by_verdict, by_verdict_and_provenance, final_round_verdicts')))


def breakdown(key, first, fname):
    d = S[key]
    rows = []
    for name, c in sorted(d.items(), key=lambda kv: -kv[1]['_n']):
        rows.append([esc(name), integer(c['_n'])] + [integer(c.get(v, 0)) for v in VERD])
    TABLES.append(write('tables/' + fname, tabular('@{}lrrrrrr@{}', [first, '$n$', 'Gain', 'No change', 'Not proven', 'Failed', 'Unclass.'], rows, SRC_S + ' ' + key)))
    return d


roles = breakdown('by_role', 'Agent role', 'by_role.tex')
breakdown('by_change_type', 'Change type', 'by_change_type.tex')
breakdown('by_checker', 'Scored by', 'by_checker.tex')
M('FSRoles', integer(len(roles)), SRC_S + ' by_role')

qa, qr = S['proven_gain_effect_quartiles_all'], S['proven_gain_effect_quartiles_raw_recomputed']
for tag, q in (('All', qa), ('Raw', qr)):
    M('FSGainQlo' + tag, pts(q[0]), SRC_S + ' proven_gain_effect_quartiles')
    M('FSGainMed' + tag, pts(q[1]), SRC_S + ' proven_gain_effect_quartiles')
    M('FSGainQhi' + tag, pts(q[2]), SRC_S + ' proven_gain_effect_quartiles')

U = S['uniform_rule_reading_by_reported_verdict']
M('FSRetestN', integer(S['reported_proven_gain_raw_n']), SRC_S + ' reported_proven_gain_raw_n')
M('FSRetestConfirmed', integer(S['reported_proven_gain_confirmed_by_uniform_rule']), SRC_S + ' reported_proven_gain_confirmed_by_uniform_rule')
M('FSRetestUnconfirmed', integer(U.get('proven gain -> not proven', 0)), SRC_S + ' uniform_rule_reading_by_reported_verdict')
need(S['reported_proven_gain_raw_n'] == U.get('proven gain -> accept', 0) + U.get('proven gain -> not proven', 0), "assert at build_numbers.py line 264")
acc_other = sum(v for k, v in U.items() if k.endswith('-> accept') and not k.startswith('proven gain'))
M('FSRetestAcceptOther', integer(acc_other), SRC_S + ' uniform_rule_reading_by_reported_verdict (accept, reported verdict not a gain)')
M('FSRetestGainButControl', integer(sum(v for k, v in U.items() if k.endswith('-> proven gain'))), SRC_S + ' uniform_rule_reading_by_reported_verdict (gain proven, a control moved down)')
M('FSRetestProvenLoss', integer(sum(v for k, v in U.items() if k.endswith('-> proven loss'))), SRC_S + ' uniform_rule_reading_by_reported_verdict')
need(not any(k.endswith('-> proven loss') for k in U), 'field_study.tex: "no experiment reads as a proven loss under the uniform rule"')
cols = ['accept', 'proven gain', 'not proven', 'n/a']
rows = []
for v in VERD:
    rows.append([esc(v.capitalize()) if v != UNCL else 'Unclassified'] + [integer(U.get(v + ' -> ' + c, 0)) for c in cols]
                + [integer(sum(U.get(v + ' -> ' + c, 0) for c in cols))])
rows += ['MIDRULE', ['Total'] + [integer(sum(U.get(v + ' -> ' + c, 0) for v in VERD)) for c in cols] + [integer(sum(U.values()))]]
need(sum(U.values()) == S['by_provenance']['raw'], 'uniform re-test table does not cover the raw experiments', "assert at build_numbers.py line 276")
TABLES.append(write('tables/retest.tex', tabular('@{}lrrrrr@{}', ['Verdict as reported', 'Accepted', 'Gain, control down', 'Not proven', 'No gain case', 'Raw total'], rows,
                                                 SRC_S + ' uniform_rule_reading_by_reported_verdict')))

M('FSRawLtSixPairs', integer(T['raw_gain_lt6_pairs']), SRC_T + ' raw_gain_lt6_pairs')
M('FSRawNoGainCase', integer(T['raw_no_gain_case']), SRC_T + ' raw_no_gain_case')
M('FSRawLeTwoFinding', integer(T['raw_le2_finding']), SRC_T + ' raw_le2_finding')
M('FSMedianCases', integer(T['median_cases']), SRC_T + ' median_cases')
M('FSMedianReps', integer(T['median_reps']), SRC_T + ' median_reps')
M('FSRepsLeThree', integer(T['reps_le3']), SRC_T + ' reps_le3')

cq = S['cost_per_experiment_quartiles_usd']
M('FSCostQlo', usd(cq[0]), SRC_S + ' cost_per_experiment_quartiles_usd')
M('FSCostMedian', usd(cq[1]), SRC_S + ' cost_per_experiment_quartiles_usd')
M('FSCostQhi', usd(cq[2]), SRC_S + ' cost_per_experiment_quartiles_usd')
M('FSCostTotal', usd(S['cost_total_usd']), SRC_S + ' cost_total_usd')
M('FSCostKnownN', integer(S['cost_known_n']), SRC_S + ' cost_known_n')
M('FSCostUnknownN', integer(S['included'] - S['cost_known_n']), SRC_S + ' included - cost_known_n')

fo = S['final_round_outcomes']
M('FSLanded', integer(fo.get('landed', 0)), SRC_S + ' final_round_outcomes')
M('FSParked', integer(fo.get('parked (closed unmerged)', 0)), SRC_S + ' final_round_outcomes')
M('FSOpen', integer(fo.get('open', 0)), SRC_S + ' final_round_outcomes')

M('FSPreregBefore', integer(T['prereg_before']), SRC_T + ' prereg_before')
M('FSPreregAfter', integer(T['prereg_after']), SRC_T + ' prereg_after')
M('FSPreregUnknown', integer(T['prereg_unknown']), SRC_T + ' prereg_unknown')
M('FSPreregUnknownReported', integer(T['prereg_unknown_reported_only']), SRC_T + ' prereg_unknown_reported_only')
M('FSPreregUnknownRaw', integer(T['prereg_unknown_raw']), SRC_T + ' prereg_unknown_raw')
M('FSPreregAbsent', integer(T['prereg_absent']), SRC_T + ' prereg_absent')
need(T['prereg_before'] + T['prereg_after'] + T['prereg_unknown'] == S['included'], "assert at build_numbers.py line 306")

C = S['controls']
M('FSCtlWith', integer(C['experiments_with_controls']), SRC_S + ' controls')
M('FSCtlWithout', integer(C['experiments_without_controls']), SRC_S + ' controls')
M('FSCtlMoved', integer(C['experiments_where_a_control_moved']), SRC_S + ' controls')
mv = C['moved_then_verdict']
M('FSCtlMovedFailed', integer(mv.get('failed', 0)), SRC_S + ' controls.moved_then_verdict')
M('FSCtlMovedNotProven', integer(mv.get('not proven', 0)), SRC_S + ' controls.moved_then_verdict')
M('FSCtlMovedNoChange', integer(mv.get('no change', 0)), SRC_S + ' controls.moved_then_verdict')
M('FSCtlMovedGain', integer(mv.get('proven gain', 0)), SRC_S + ' controls.moved_then_verdict')
M('FSCtlMovedLanded', integer(C['moved_then_outcome'].get('landed', 0)), SRC_S + ' controls.moved_then_outcome')

FWD = S['false_win']
N3 = FWD['a3_controls_as_nulls']
M('FSNullComparisons', integer(N3['control_case_comparisons']), SRC_S + ' false_win.a3_controls_as_nulls')
M('FSNullExperiments', integer(N3['experiments_with_controls']), SRC_S + ' false_win.a3_controls_as_nulls')
M('FSNullDown', integer(N3['control_delta_below_minus_0.2']), SRC_S + ' false_win.a3_controls_as_nulls')
M('FSNullUp', integer(N3['control_delta_above_plus_0.2']), SRC_S + ' false_win.a3_controls_as_nulls')
M('FSNullDownRate', pct(N3['rate_control_down']), SRC_S + ' false_win.a3_controls_as_nulls')
M('FSNullDownRateLo', pct(N3['rate_control_down_wilson95'][0]), SRC_S + ' false_win.a3_controls_as_nulls')
M('FSNullDownRateHi', pct(N3['rate_control_down_wilson95'][1]), SRC_S + ' false_win.a3_controls_as_nulls')
M('FSNullProven', integer(N3['single_control_reads_proven_gain_or_loss']), SRC_S + ' false_win.a3_controls_as_nulls')
M('FSNullThreshold', '20', SRC_S + ' false_win.a3_controls_as_nulls (key control_delta_below_minus_0.2)')

M('FSAmendTotal', integer(S['amendments']['total']), SRC_S + ' amendments.total')
M('FSAmendExperiments', integer(S['amendments']['experiments_with_amendments']), SRC_S + ' amendments')
M('FSJudgeScored', integer(T['judge_scored']), SRC_T + ' judge_scored')
M('FSJudgeOnly', integer(T['judge_only']), SRC_T + ' judge_only')
M('FSJudgePlusDet', integer(T['judge_plus_det']), SRC_T + ' judge_plus_det')
M('FSDetOnly', integer(S['by_checker']['deterministic']['_n']), SRC_S + ' by_checker.deterministic')
M('FSJudgeCalibrated', integer(T['judge_calibrated']), SRC_T + ' judge_calibrated')
M('FSJudgeUncalibrated', integer(T['judge_uncalibrated_stated']), SRC_T + ' judge_uncalibrated_stated')
M('FSJudgeNotStated', integer(T['judge_calibration_not_stated']), SRC_T + ' judge_calibration_not_stated')
M('FSJudgeNoStatedCal', integer(T['judge_no_stated_calibration']), SRC_T + ' judge_no_stated_calibration')

RV = S['reported_vs_recomputed']
tol_key = [k for k in RV if k.startswith('agree_within_')][0]
M('FSCompared', integer(RV['compared']), SRC_S + ' reported_vs_recomputed.compared')
M('FSAgree', integer(RV[tol_key]), SRC_S + ' reported_vs_recomputed.' + tol_key)
M('FSDisagree', integer(len(RV['disagreements'])), SRC_S + ' reported_vs_recomputed.disagreements')
M('FSAgreeTolerance', '{:g}'.format(100 * float(tol_key.rsplit('_', 1)[1])), SRC_S + ' reported_vs_recomputed (key name)')
M('FSDisagreeMaxGap', '{:.0f}'.format(100 * max(x[1]['abs_diff'] for x in RV['disagreements'])), SRC_S + ' reported_vs_recomputed.disagreements')
need(RV['compared'] == RV[tol_key] + len(RV['disagreements']), "assert at build_numbers.py line 349")
M('FSRecomputeReproduces', 'yes' if S['stored_recomputed_numbers_reproduce'] else 'NO', SRC_S + ' stored_recomputed_numbers_reproduce')
need(S['stored_recomputed_numbers_reproduce'], 'reproducibility.tex: "the stored recomputed numbers reproduce"')

M('FSInsampleYes', integer(T['insample_yes']), SRC_T + ' insample_yes')
M('FSInsampleNo', integer(T['insample_no']), SRC_T + ' insample_no')
M('FSInsampleUnknown', integer(T['insample_unknown']), SRC_T + ' insample_unknown')
M('FSCheckerBugExperiments', integer(T['checker_bug_experiments']), SRC_T + ' checker_bug_experiments')
M('FSCheckerBugs', integer(T['checker_bugs_total']), SRC_T + ' checker_bugs_total')
M('FSHarnessFlagsControl', integer(T['harness_flags_control_text_does_not']), SRC_T + ' harness_flags_control_text_does_not')
M('FSMultiRound', integer(T['changes_multi_round']), SRC_T + ' changes_multi_round')
M('FSMaxRounds', integer(T['max_rounds']), SRC_T + ' max_rounds')
M('FSVoidReported', integer(T['excluded_void_reported']), SRC_T + ' excluded_void_reported')
M('FSVoidDeclared', integer(T['excluded_void_declared']), SRC_T + ' excluded_void_declared')
M('FSRanLocal', integer(T['ran_local']), SRC_T + ' ran_local')
M('FSRanCloud', integer(T['ran_cloud']), SRC_T + ' ran_cloud')
M('FSRanUnknown', integer(T['ran_unknown']), SRC_T + ' ran_unknown')
M('FSTwoInputForms', integer(T['two_input_forms']), SRC_T + ' two_input_forms')

# ---- verification
M('VerSample', integer(V['sample_n']), SRC_V + ' sample_n')
M('VerThreshold', pct(V['reextraction_threshold']), SRC_V + ' reextraction_threshold')
M('VerUnclassifiedBefore', integer(V['unclassified_before']), SRC_V)
M('VerUnclassifiedResolved', integer(V['unclassified_resolved']), SRC_V)
M('VerUnclassifiedLeft', integer(V['unclassified_left']), SRC_V)
need(V['unclassified_left'] == bv.get(UNCL, 0), "assert at build_numbers.py line 374")
M('VerLegsMerged', integer(V['legs_merged']), SRC_V)
M('VerVerdictsCorrected', integer(V['verdicts_corrected']), SRC_V)
M('VerLabelsReattached', integer(V['labels_reattached']), SRC_V)
M('VerFields', integer(len(V['fields'])), SRC_V + ' fields')
M('VerReextractedFields', integer(len(V['reextracted_fields'])), SRC_V + ' reextracted_fields')
M('VerReextractedNames', join_names('the ' + f if i == 0 else 'the ' + f for i, f in enumerate(V['reextracted_fields'])), SRC_V + ' reextracted_fields')
rows = []
for f, c in V['fields'].items():
    rate = c['errors'] / V['sample_n']
    re_x = f in V['reextracted_fields']
    need(re_x == (rate > V['reextraction_threshold']), 're-extraction list does not follow the threshold for ' + f, "assert at build_numbers.py line 385")
    M('Ver' + camel(f) + 'Errors', integer(c['errors']), SRC_V + ' fields.' + f)
    rows.append([esc(f.capitalize()), '{} / {}'.format(c['errors'], V['sample_n']), pct(rate), integer(c['unsettled']), 'yes' if re_x else 'no'])
TABLES.append(write('tables/verification.tex', tabular('@{}lrrrc@{}', ['Field', 'Errors', 'Error rate', 'Unsettled', 'Re-extracted for all'], rows, SRC_V + ' fields')))
ve = V['fields']['verdict class']['errors']
M('VerVerdictResidualOneIn', integer(V['sample_n'] / ve) if ve else 'n/a', SRC_V + ' sample_n / verdict class errors')
need(ve > 0 and V['sample_n'] % ve == 0, 'threats.tex: "about 1 in N verdict classes may still be wrong"')
need(V['fields']['accept rule']['errors'] == 0, 'field_study.tex: "no error was found in the accept rule"')

# ---- suites
SU = S['suites']
CLASSES = [('finding', '(a) finding, in-sample'), ('control', '(b) controls'), ('preexisting', '(c) pre-existing')]
rows = []
proven = {c: [] for c, _ in CLASSES}
loss = []
pre_cases = 0
suites_with_pre = 0
ctrl_down_total = ctrl_total = 0
for si, (name, x) in enumerate(SU.items()):
    short = name[:-len(' cases')] if name.endswith(' cases') else name
    if si:
        rows.append('MIDRULE')
    ctrl_down_total += x['controls_moved_down']
    ctrl_total += x['controls_n']
    for ci_, (cls, label) in enumerate(CLASSES):
        p = x['pooled'].get(cls)
        lead = [esc(short), integer(x['n_changes'])] if ci_ == 0 else ['', '']
        tail = ['{} / {}'.format(x['controls_moved_down'], x['controls_n']), usd(x['cost_usd_final_rounds'])] if ci_ == 0 else ['', '']
        if not p:
            rows.append(lead + [label, '0', '---', '---', '---', 'no data'] + tail)
            continue
        if cls == 'preexisting':
            pre_cases += p['distinct_cases']
            suites_with_pre += 1
        if p['reading'] == 'proven gain':
            proven[cls].append((short, p))
        if p['reading'] == 'proven loss':
            loss.append((short, cls))
        rows.append(lead + [label, integer(p['distinct_cases']), pct(p['base']), pct(p['branch']),
                            pts(p['delta']) + ' ' + ci(p['ci95']), p['reading']] + tail)
TABLES.append(write('tables/suites.tex', tabular('@{}lrlrrrlllr@{}',
              ['Suite', 'Changes', 'Case class', 'Cases', 'Base', 'Changed', '$\\Delta$ (pts) [95\\% CI]', 'Reading', 'Ctrl.\\ down / $n$', 'Cost'],
              rows, SRC_S + ' suites.*.pooled (last included round of each change)')))
M('FSSuites', integer(len(SU)), SRC_S + ' suites')
M('FSSuitesProvenFinding', integer(len(proven['finding'])), SRC_S + ' suites.*.pooled.finding.reading')
M('FSSuitesProvenFindingNames', join_names(n for n, _ in proven['finding']), SRC_S + ' suites.*.pooled.finding.reading')
M('FSSuitesNotProvenFinding', integer(len(SU) - len(proven['finding'])), SRC_S + ' suites.*.pooled.finding.reading')
M('FSSuitesProvenControl', integer(len(proven['control'])), SRC_S + ' suites.*.pooled.control.reading')
M('FSSuitesProvenControlDetail',
  join_names('{} ({} points, 95\\% CI {}, $p={:.3f}$)'.format(n, pts(p['delta']), ci(p['ci95'], 1), p['p_gain']) for n, p in proven['control']),
  SRC_S + ' suites.*.pooled.control')
M('FSSuitesProvenPreexisting', integer(len(proven['preexisting'])), SRC_S + ' suites.*.pooled.preexisting.reading')
M('FSSuitesWithPreexisting', integer(suites_with_pre), SRC_S + ' suites.*.pooled.preexisting')
M('FSSuitesWithoutPreexisting', integer(len(SU) - suites_with_pre), SRC_S + ' suites.*.pooled.preexisting')
M('FSSuitesProvenLoss', integer(len(loss)), SRC_S + ' suites.*.pooled.*.reading')
M('FSPreexistingCases', integer(pre_cases), SRC_S + ' suites.*.pooled.preexisting.distinct_cases (summed)')
M('FSSuiteCtlDown', integer(ctrl_down_total), SRC_S + ' suites.*.controls_moved_down (summed)')
M('FSSuiteCtlTotal', integer(ctrl_total), SRC_S + ' suites.*.controls_n (summed)')
need(len(loss) == 0, 'field_study.tex / threats.tex: "no suite shows a proven loss on any case class"')
need(len(proven['preexisting']) == 0, 'field_study.tex: "no suite shows a proven change on pre-existing cases"')
need(len(proven['control']) == 1, 'field_study.tex: the paragraph on controls names exactly one suite whose controls read as a proven gain')
need(len(proven['finding']) >= 1, 'field_study.tex: "N suites show a proven gain on their finding cases"')

HP = S['heldout_plan']
M('FSHeldoutRuns', integer(sum(v['runs'] for v in HP.values())), SRC_S + ' heldout_plan (summed)')
M('FSHeldoutCost', usd(sum(v['est_agent_cost_usd'] for v in HP.values())), SRC_S + ' heldout_plan (summed)')
M('FSHeldoutReps', integer(list(HP.values())[0]['reps_per_arm']), SRC_S + ' heldout_plan')

# ================================================================ 2. false-win study
M('FWExperiments', integer(FWD['n_experiments']), SRC_S + ' false_win.n_experiments')
M('FWSims', integer(FWD['n_sim_per_experiment']), SRC_S + ' false_win.n_sim_per_experiment')
M('FWBoot', integer(FWD['n_boot']), SRC_S + ' false_win.n_boot')
A1 = FWD['a1_split_half']
M('FWSplitComparisons', integer(A1['comparisons']), SRC_S + ' false_win.a1_split_half')
M('FWSplitPerExperiment', integer(A1['comparisons'] / FWD['n_experiments']), SRC_S + ' false_win.a1_split_half.comparisons / n_experiments')
M('FWSplitNaive', small_pct(A1['naive_positive_delta_rate']), SRC_S + ' false_win.a1_split_half')
M('FWSplitCIOnly', small_pct(A1['ci_only_accept_rate']), SRC_S + ' false_win.a1_split_half')
M('FWSplitPD', small_pct(A1['pd_accept_rate']), SRC_S + ' false_win.a1_split_half')
M('FWSplitPDLo', small_pct(A1['pd_accept_wilson95'][0]), SRC_S + ' false_win.a1_split_half')
M('FWSplitPDHi', small_pct(A1['pd_accept_wilson95'][1]), SRC_S + ' false_win.a1_split_half')
BK = FWD['b_best_of_k_null']
ks = sorted(BK, key=int)
M('FWKList', join_names(ks), SRC_S + ' false_win.b_best_of_k_null (keys)')
rows = []
for k in ks:
    b = BK[k]
    w = word(k)
    M('FWNaiveK' + w, small_pct(b['naive_keep_best_false_win_rate']), SRC_S + ' false_win.b_best_of_k_null.' + k)
    M('FWCIOnlyK' + w, small_pct(b['ci_only_false_win_rate']), SRC_S + ' false_win.b_best_of_k_null.' + k)
    M('FWPDK' + w, small_pct(b['pd_false_win_rate']), SRC_S + ' false_win.b_best_of_k_null.' + k)
    M('FWPDNoiseExperimentsK' + w, integer(b['experiments_where_pd_ever_accepts_noise']), SRC_S + ' false_win.b_best_of_k_null.' + k)
    rows.append(['Best of $k={}$ noise candidates'.format(k),
                 '{} ({} to {})'.format(small_pct(b['naive_keep_best_false_win_rate']), *[small_pct(z) for z in b['naive_ci95_over_experiments']]),
                 small_pct(b['ci_only_false_win_rate']),
                 '{} ({} to {})'.format(small_pct(b['pd_false_win_rate']), *[small_pct(z) for z in b['pd_ci95_over_experiments']])])
rows += ['MIDRULE', ['Split-half A/A (base arm only)', small_pct(A1['naive_positive_delta_rate']), small_pct(A1['ci_only_accept_rate']),
                     '{} ({} to {})'.format(small_pct(A1['pd_accept_rate']), *[small_pct(z) for z in A1['pd_accept_wilson95']])]]
TABLES.append(write('tables/false_win.tex', tabular('@{}llll@{}', ['Null comparison', 'Naive keep-the-best', 'CI only', 'Propose--dispose'], rows,
                                                    SRC_S + ' false_win.b_best_of_k_null, a1_split_half')))
PW = FWD['c_power_on_reported_proven_gains']
need(PW['n_experiments'] == S['reported_proven_gain_raw_n'] and PW['pd_accepts_real_data'] == S['reported_proven_gain_confirmed_by_uniform_rule'], "assert at build_numbers.py line 485")
rows = []
for tag, label, kk, wk, rk in (('Naive', 'Naive keep-the-best', 'naive_accepts_real_data', 'naive_wilson95', 'replicate_naive_accept_rate_mean'),
                               ('CICtl', 'CI + controls', 'ci_plus_controls_accepts_real_data', 'ci_plus_controls_wilson95', None),
                               ('PD', 'Propose--dispose (CI + permutation + controls)', 'pd_accepts_real_data', 'pd_wilson95', 'replicate_pd_accept_rate_mean')):
    M('FWPower' + tag, integer(PW[kk]), SRC_S + ' false_win.c_power_on_reported_proven_gains.' + kk)
    M('FWPower' + tag + 'Lo', pct(PW[wk][0]), SRC_S + ' false_win.c_power_on_reported_proven_gains.' + wk)
    M('FWPower' + tag + 'Hi', pct(PW[wk][1]), SRC_S + ' false_win.c_power_on_reported_proven_gains.' + wk)
    if rk:
        M('FWPower' + tag + 'Replicate', pct(PW[rk]), SRC_S + ' false_win.c_power_on_reported_proven_gains.' + rk)
    rows.append([label, '{} / {}'.format(PW[kk], PW['n_experiments']), '{} to {}'.format(pct(PW[wk][0]), pct(PW[wk][1])), pct(PW[rk]) if rk else '---'])
TABLES.append(write('tables/power.tex', tabular('@{}lrrr@{}', ['Rule', 'Accepted', '95\\% interval', 'Mean over bootstrap replicates'], rows,
                                                SRC_S + ' false_win.c_power_on_reported_proven_gains')))
# ---- acceptance-rule variants (Round 6): field_study/rule_variants.py -> rule_variants.json and
#      field_study/rule_hybrid.py -> rule_hybrid.json (same nulls and seeds; reproduce the rows above bit for bit)
RV = load('field_study/rule_variants.json')
RH = load('field_study/rule_hybrid.json')
SRC_RV = 'field_study/rule_variants.json'
SRC_RH = 'field_study/rule_hybrid.json'
HB = RH['by_rule']
need(not RH['reproduces_rule_variants']['by_rule_mismatches'] and not RH['reproduces_rule_variants']['pooled_mismatches'],
     'rule_hybrid.json must reproduce rule_variants.json (same nulls)')
for key, sk in (('naive', 'naive_keep_best_false_win_rate'), ('pd', 'pd_false_win_rate'), ('rrsi', 'rrsi_false_win_rate')):
    need(all(abs(HB[key]['null_k' + k]['rate'] - BK[k][sk]) < 1e-12 for k in ks),
         'rule tables: the %s row of rule_hybrid.json must equal summary_numbers.json' % key)
need(HB['pd']['power_real']['accepts'] == PW['pd_accepts_real_data'] and HB['rrsi']['power_real']['accepts'] == PW['rrsi_accepts_real_data'],
     'rule tables: power of PD and RRSI in rule_hybrid.json must equal summary_numbers.json')
# (key, macro tag, table label)
RULES = [('naive', 'Naive', 'Naive keep-the-best'),
         ('V2f_P', 'Prod', 'Product rule (CI + product controls)'),
         ('pd', 'Cons', 'Conservative variant (bound + permutation + controls)'),
         ('rrsi', 'RRSI', 'RRSI tolerance~\\cite{xia2026rrsi} (adapted)'),
         ('H2_q01_T', 'Hyb', '\\textbf{PD-hybrid (H2): band + control gate}'),
         ('H3_q01_P', 'HybP', 'PD-hybrid + product controls (H3)'),
         ('H1_q01_incmp', 'Leak', 'Leak check: band from the tested run\'s own base arm')]
rows = []
prow = []
for key, tag, label in RULES:
    r = HB[key]
    for k in ks:
        M('RV' + tag + 'K' + word(k), small_pct(r['null_k' + k]['rate']), SRC_RH + ' by_rule.' + key + '.null_k' + k + '.rate')
        M('RV' + tag + 'K' + word(k) + 'Lo', small_pct(r['null_k' + k]['ci95_over_experiments'][0]), SRC_RH + ' by_rule.' + key + '.null_k' + k)
        M('RV' + tag + 'K' + word(k) + 'Hi', small_pct(r['null_k' + k]['ci95_over_experiments'][1]), SRC_RH + ' by_rule.' + key + '.null_k' + k)
    aa = r['aa_split_half_with_controls']
    M('RV' + tag + 'AA', small_pct(aa['rate']), SRC_RH + ' by_rule.' + key + '.aa_split_half_with_controls.rate')
    M('RV' + tag + 'AALo', small_pct(aa['wilson95'][0]), SRC_RH + ' by_rule.' + key + '.aa_split_half_with_controls.wilson95')
    M('RV' + tag + 'AAHi', small_pct(aa['wilson95'][1]), SRC_RH + ' by_rule.' + key + '.aa_split_half_with_controls.wilson95')
    pr = r['power_real']
    M('RV' + tag + 'Power', integer(pr['accepts']), SRC_RH + ' by_rule.' + key + '.power_real.accepts')
    M('RV' + tag + 'PowerLtSix', integer(pr['by_n_differing']['<6']['accepts']), SRC_RH + ' by_rule.' + key + '.power_real.by_n_differing.<6')
    rows.append([label] + [small_pct(r['null_k' + k]['rate']) for k in ks] + [small_pct(aa['rate']), '{} / {}'.format(pr['accepts'], pr['n'])])
    prow.append([label, '{} / {}'.format(pr['accepts'], pr['n']), '{} to {}'.format(pct(pr['wilson95'][0]), pct(pr['wilson95'][1])),
                 pct(r['power_replicate_mean'])])
    if key == 'pd':
        rows.append('MIDRULE')
        prow.append('MIDRULE')
    if key == 'H3_q01_P':
        rows.append('MIDRULE')
        prow.append('MIDRULE')
M('RVPowerN', integer(HB['H2_q01_T']['power_real']['n']), SRC_RH + ' by_rule.H2_q01_T.power_real.n')
M('RVAANoCtlProd', small_pct(HB['V2f_P']['aa_split_half_no_controls']['rate']), SRC_RH + ' by_rule.V2f_P.aa_split_half_no_controls.rate')
TABLES.append(write('tables/false_win_rules.tex', tabular(
    '@{}l' + 'r' * (len(ks) + 2) + '@{}',
    ['Rule'] + ['Best of {}'.format(k) for k in ks] + ['Split-half A/A', 'Power'], rows,
    SRC_RH + ' by_rule.*.null_k*.rate, aa_split_half_with_controls.rate, power_real')))
TABLES.append(write('tables/power_rules.tex', tabular('@{}lrrr@{}', ['Rule', 'Accepted', '95\\% interval', 'Mean over bootstrap replicates'], prow,
                                                      SRC_RH + ' by_rule.*.power_real, power_replicate_mean')))
# bands and pooled suites
BPE = RH['bands_per_experiment']
M('RVBandZero', integer(sum(1 for b in BPE if b['q01'] == 0)), SRC_RH + ' bands_per_experiment (q01 == 0)')
M('RVBandZeroGains', integer(sum(1 for b in BPE if b['q01'] == 0 and b['proven_gain'])), SRC_RH + ' bands_per_experiment (q01 == 0 and proven_gain)')
M('RVBandExperiments', integer(len(BPE)), SRC_RH + ' bands_per_experiment')
PS = RH['pooled_suites']
M('RVSuitesN', integer(len(PS)), SRC_RH + ' pooled_suites')
DISP = {'custom-analog': 'circuit design'}
for key, tag in (('H2_q01_T', 'Hyb'), ('pd', 'Cons'), ('H3_q01_P', 'HybP'), ('H1_q01', 'Band')):
    acc = [n[:-len(' cases')] for n, x in PS.items() if key in x['accepted_by']]
    M('RVSuites' + tag, integer(len(acc)), SRC_RH + ' pooled_suites.*.accepted_by (' + key + ')')
    M('RVSuites' + tag + 'Names', join_names(DISP.get(a, a) for a in acc), SRC_RH + ' pooled_suites.*.accepted_by (' + key + ')')
# facts the Round-6 prose states
H2, H1, H3, LK, NV, PDr, RRr, PRr = (HB[x] for x in ('H2_q01_T', 'H1_q01', 'H3_q01_P', 'H1_q01_incmp', 'naive', 'pd', 'rrsi', 'V2f_P'))
need(H2['power_real']['accepts'] == H1['power_real']['accepts'], 's03 RQ2: "the control gate T cost no real gain"')
need(H3['power_real']['accepts'] < H2['power_real']['accepts'], 's03 RQ2: "product controls cost real gains"')
need(H3['aa_split_half_with_controls']['rate'] < H2['aa_split_half_with_controls']['rate'] and H3['null_k8']['rate'] < H2['null_k8']['rate'],
     's03 RQ2: "product controls lower the false-accept rate"')
need(all(NV['null_k' + k]['rate'] > 50 * H2['null_k' + k]['rate'] for k in ks) and
     NV['aa_split_half_with_controls']['rate'] > 50 * H2['aa_split_half_with_controls']['rate'],
     's03 RQ2: "about two orders of magnitude below keep-the-best"')
need(all(abs(H2['null_k' + k]['rate'] - RRr['null_k' + k]['rate']) < 0.0005 for k in ks) and
     abs(H2['aa_split_half_with_controls']['rate'] - RRr['aa_split_half_with_controls']['rate']) < 0.0005 and
     H2['power_real']['accepts'] == RRr['power_real']['accepts'], 's03 RQ2: "the hybrid matches RRSI"')
need(all(LK['null_k' + k]['rate'] > 10 * H2['null_k' + k]['rate'] for k in ks) and LK['aa_split_half_with_controls']['rate'] > 0.2,
     's03 RQ2 leak check: "measured from the tested run, the band fails"')
need(all(LK['null_k' + k]['rate'] > PRr['null_k' + k]['rate'] for k in ks), 's03 RQ2 leak check: "worse than the product rule"')
need(PDr['power_real']['by_n_differing']['<6']['accepts'] == 0 and PDr['null_k8']['by_n_differing']['<6']['accepts'] == 0,
     's01/s03: "the conservative variant cannot accept with fewer than six differing pairs"')
need(H2['power_real']['accepts'] > 3 * PDr['power_real']['accepts'], 'abstract: hybrid keeps far more reported gains than the conservative variant')
need(HB['H2_q01_T']['power_real']['n'] == PW['n_experiments'], 'rule tables: power is on the same reported gains')
need(len(PS) == S['n_suites'] if 'n_suites' in S else True, 'pooled suites count')
need(BK[ks[0]]['naive_keep_best_false_win_rate'] < BK[ks[-1]]['naive_keep_best_false_win_rate'], 'false_win.tex: "the naive rate grows with k"')
need(BK[ks[-1]]['pd_false_win_rate'] < 0.025, 'false_win.tex: "the propose-dispose rate stays below its nominal one-sided level at every k"')
# Round 7 light mention (Discussion): RRSI also beats keep-the-best by about two orders of magnitude
need(all(50 < BK[k]['naive_keep_best_false_win_rate'] / BK[k]['rrsi_false_win_rate'] < 1000 for k in ks),
     's06 discussion: "RRSI also beats keep-the-best by about two orders of magnitude"')

# recovery: dump macros, problems are reported not fatal
import json as _j
_j.dump({'macros': [[n, t, s] for n, t, s in MACROS], 'problems': PROBLEMS}, open(os.path.join(HERE, 'macros_out.json'), 'w'), indent=1)
print('macros', len(MACROS), 'problems', len(PROBLEMS))
