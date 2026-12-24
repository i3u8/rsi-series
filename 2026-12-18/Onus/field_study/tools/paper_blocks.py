#!/usr/bin/env python3
"""The paper's generated table and figure blocks that are not plain copies of stage/tables, built from the
pipeline outputs so a rerun updates them: eval-verdicts, eval-suites, falsewin, bn-power, worked-example, fig-example.
  python3 paper_blocks.py <run_dir> <stage_dir> <out_dir>"""
import ast, json, os, re, sys
RUN, STAGE, OUT = sys.argv[1:4]
os.makedirs(OUT, exist_ok=True)
_src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'build_numbers_fs.py')).read()
_ns = {}
for node in ast.parse(_src).body:
    if isinstance(node, ast.FunctionDef) and node.name in ('small_pct', 'pct', 'pts', 'pts_bound', 'ci', 'usd', 'integer'):
        exec(compile(ast.Module(body=[node], type_ignores=[]), 'build_numbers_fs.py', 'exec'), _ns)
globals().update(_ns)
S = json.load(open(os.path.join(RUN, 'summary_numbers.json')))
WE = json.load(open(os.path.join(RUN, 'worked_example.json')))


def rows_of(path):
    """Data rows of a stage tabular, as cell lists; MIDRULE marks a \\midrule between data rows."""
    t = open(path).read()
    body = t.split('\\midrule', 1)[1].rsplit('\\bottomrule', 1)[0]
    out = []
    for l in body.strip().split('\n'):
        l = l.strip()
        if l == '\\midrule':
            out.append('MIDRULE')
        elif l.endswith('\\\\'):
            out.append([c.strip() for c in l[:-2].split(' & ')])
    return out


def put(name, text):
    open(os.path.join(OUT, name + '.tex'), 'w').write(text)


# ---- eval-verdicts: stage/tables/verdicts.tex + Accepted / Raw total of stage/tables/retest.tex
V, R = rows_of(STAGE + '/tables/verdicts.tex'), rows_of(STAGE + '/tables/retest.tex')
L = ['\\begin{tabular}{@{}lrrrrr@{}}', '\\toprule',
     'Verdict as reported & All & Raw & \\twoline{Reported}{only} & \\twoline{Last}{round} & \\twoline{Uniform}{accepts} \\\\', '\\midrule']
for v, r in zip(V, R):
    if v == 'MIDRULE':
        L.append('\\midrule'); continue
    assert v[0] == r[0], (v, r)
    L.append(' & '.join(v + ['%s / %s' % (r[1], r[-1])]) + ' \\\\')
L += ['\\bottomrule', '\\end{tabular}']
put('eval-verdicts', '\n'.join(L) + '\n')

# ---- eval-suites: stage/tables/suites.tex, one row per suite, stars on proven gains
NAME = {'custom-analog': 'circuit design', 'multiple roles': 'cross-agent changes'}
SR = [r for r in rows_of(STAGE + '/tables/suites.tex') if r != 'MIDRULE']
L = ['\\begin{tabular}{@{}lrrclrclrclcr@{}}', '\\toprule',
     ' & & \\multicolumn{3}{c}{(a) Finding cases, in-sample} & \\multicolumn{3}{c}{(b) Negative controls} & \\multicolumn{3}{c}{(c) Pre-existing cases} & & \\\\',
     '\\cmidrule(lr){3-5}\\cmidrule(lr){6-8}\\cmidrule(lr){9-11}',
     'Suite & Changes & $n$ & Base$\\to$chg. & $\\Delta$ [95\\% CI] & $n$ & Base$\\to$chg. & $\\Delta$ [95\\% CI] & $n$ & Base$\\to$chg. & $\\Delta$ [95\\% CI] & \\twoline{Controls}{moved} & Cost \\\\',
     '\\midrule']
for i in range(0, len(SR), 3):
    a, b, c = SR[i:i + 3]
    cells = [NAME.get(a[0], a[0]), a[1]]
    for r in (a, b, c):
        j = next(k for k, x in enumerate(r) if x.startswith('('))  # case-class column
        n, base, chg, d, reading = r[j + 1:j + 6]
        if n == '0' or d == '---':
            cells += [n, '--', '--']
        else:
            cells += [n, '%s$\\to$%s' % (base, chg), d + ('$^{\\ast}$' if reading == 'proven gain' else '')]
    cells += [a[8], a[9]]
    L.append(' & '.join(cells) + ' \\\\')
L += ['\\bottomrule', '\\end{tabular}']
put('eval-suites', '\n'.join(L) + '\n')

# ---- falsewin: naive / CI only / RRSI / Onus, from summary_numbers.json false_win
FW = S['false_win']
BK, A1 = FW['b_best_of_k_null'], FW['a1_split_half']
rng = lambda v, c: '{} ({} to {})'.format(small_pct(v), *[small_pct(z) for z in c])
L = ['\\resizebox{\\columnwidth}{!}{%', '\\begin{tabular}{@{}lllll@{}}', '\\toprule',
     'Null comparison & Naive keep-the-best & CI only & RRSI tolerance & \\method{} \\\\', '\\midrule']
for k in sorted(BK, key=int):
    b = BK[k]
    L.append('Best of $k=%s$ noise candidates & %s & %s & %s & %s \\\\' % (
        k, rng(b['naive_keep_best_false_win_rate'], b['naive_ci95_over_experiments']), small_pct(b['ci_only_false_win_rate']),
        rng(b['rrsi_false_win_rate'], b['rrsi_ci95_over_experiments']), rng(b['pd_false_win_rate'], b['pd_ci95_over_experiments'])))
L += ['\\midrule', 'Split-half A/A (base arm only) & %s & %s & %s & %s$^{\\dagger}$ \\\\' % (
    small_pct(A1['naive_positive_delta_rate']), small_pct(A1['ci_only_accept_rate']),
    rng(A1['rrsi_accept_rate'], A1['rrsi_accept_wilson95']), rng(A1['pd_accept_rate'], A1['pd_accept_wilson95'])),
    '\\bottomrule', '\\end{tabular}%', '}']
put('falsewin', '\n'.join(L) + '\n')

# ---- bn-power: stage/tables/power.tex rows + the RRSI row of stage/tables/power_rules.tex
P, PR = rows_of(STAGE + '/tables/power.tex'), rows_of(STAGE + '/tables/power_rules.tex')
rr = next(r for r in PR if r != 'MIDRULE' and r[0].startswith('RRSI'))
out = []
for r in P:
    if r[0].startswith('Propose--dispose'):
        out.append(['RRSI noise tolerance (adapted)'] + rr[1:])
        r = ['\\method{} (CI + permutation + controls)'] + r[1:]
    out.append(r)
L = ['\\resizebox{\\columnwidth}{!}{%', '\\begin{tabular}{@{}lrrr@{}}', '\\toprule',
     'Rule & Accepted & 95\\% interval & Mean over bootstrap replicates \\\\', '\\midrule']
L += [' & '.join(r) + ' \\\\' for r in out]
L += ['\\bottomrule', '\\end{tabular}%', '}']
put('bn-power', '\n'.join(L) + '\n')

# ---- worked-example table: per case and repetition, from worked_example.json per_run_table
T = WE['per_run_table']
find, ctrl = WE['finding_cases'], WE['control_cases']
reps = len(T[find[0]])
L = ['\\begin{tabular}{@{}l%sr@{}}' % ('c' * reps), '\\toprule',
     'Case & ' + ' & '.join('Rep.~%d' % (i + 1) for i in range(reps)) + ' & $\\Delta$ pts \\\\', '\\midrule']
for label, cs in (('Case', find), ('Control', ctrl)):
    for i, c in enumerate(cs, 1):
        d = 100 * sum(b2 - b1 for b1, b2 in T[c]) / len(T[c])
        L.append('%s %d & ' % (label, i) + ' & '.join('%d$\\to$%d' % tuple(x) for x in T[c]) + ' & $%+.0f$ \\\\' % d)
L += ['\\midrule', '\\multicolumn{%d}{@{}l}{Paired delta on the two cases (\\OLExPairs{} pairs): \\OLExDelta{} pts} \\\\' % (reps + 2),
      '\\multicolumn{%d}{@{}l}{95\\%% CI \\OLExCI{}, $p=\\OLExP{}$: \\textbf{%s}; controls %s} \\\\' % (
          reps + 2, WE['recomputed_gain']['reading'], 'held' if not WE['controls_moved_down_retest'] else 'moved'),
      '\\bottomrule', '\\end{tabular}']
put('worked-example', '\n'.join(L) + '\n')

# ---- fig-example: panel 5 (finding cases) and 6 (controls) of Fig. 1; geometry of the figure:
# pass rate r -> y = 1.45 + 1.85 r; case i at x0 + 0.55 (i-1), changed arm 0.22 to the right; gain axis x = 12.35 + 1.05 * pts/100
rate = lambda c, arm: sum(x[arm] for x in T[c]) / len(T[c])
L = []
for x0, cs in ((10.95, find), (14.45, ctrl)):
    for i, c in enumerate(cs):
        xb, xc = x0 + 0.55 * i, x0 + 0.55 * i + 0.22
        yb, yc = 1.45 + 1.85 * rate(c, 0), 1.45 + 1.85 * rate(c, 1)
        L += ['\\draw[exline] (%.3f,%.3f) -- (%.3f,%.3f);' % (xb, yb, xc, yc), '\\node[exbase] at (%.3f,%.3f) {};' % (xb, yb),
              '\\node[exchg] at (%.3f,%.3f) {};' % (xc, yc)]
gx = lambda v: 12.35 + 1.05 * v / 100
lo, hi = WE['OLExCI']
L += ['\\draw[exci] (%.3f,2.350) -- (%.3f,2.350);' % (gx(lo), gx(hi)), '\\draw[exci] (%.3f,2.280) -- (%.3f,2.420);' % (gx(lo), gx(lo)),
      '\\draw[exci] (%.3f,2.280) -- (%.3f,2.420);' % (gx(hi), gx(hi)), '\\node[exchg] at (%.3f,2.350) {};' % gx(WE['OLExDelta'])]
put('fig-example', '\n'.join(L) + '\n')
print('wrote', sorted(os.listdir(OUT)))
