#!/usr/bin/env python3
"""verification_report.json for build_numbers: tallied from the surviving hand-check files (out/batch*.json)
and the rescoped apply step's own report. Rule (reproduces the original tallies exactly, see controls):
error = the auditor disagrees (agree is False) and does not say the text leaves it open;
unsettled = agree is None, or the auditor's value says the text does not settle it.
  python3 verification_report.py <verification_inputs_dir> <apply_verification_report.json|-> <out.json>"""
import json, glob, sys, re
V, AP, OUT = sys.argv[1:4]
FIELDS = [('verdict_class', 'verdict class'), ('accept_rule', 'accept rule'), ('amendments_count', 'amendment count'),
          ('judge_calibration', 'judge calibration'), ('cases_written_after_failure', 'in-sample flag')]
THRESHOLD = 0.1  # design constant of the verification pass: a field is re-extracted for all when its error rate > 10%
smp = [e for f in sorted(glob.glob(V + '/out/batch*.json')) for e in json.load(open(f))]
fields = {}
for k, name in FIELDS:
    err = uns = 0
    for e in smp:
        v = e['fields'][k]
        open_ = v.get('agree') is None or bool(re.search(r'not settled|does not settle', str(v.get('mine')), re.I))
        if open_:
            uns += 1
        elif v.get('agree') is False:
            err += 1
    fields[name] = {'errors': err, 'unsettled': uns}
n = len(smp)
rep = {'note': 'recomputed from out/batch*.json (hand-check sample) and apply_verification_report.json',
       'sample_n': n, 'fields': fields, 'reextraction_threshold': THRESHOLD,
       'reextracted_fields': [name for _, name in FIELDS if fields[name]['errors'] / n > THRESHOLD]}
if AP != '-':
    a = json.load(open(AP))
    rep.update(unclassified_before=a['unclassified_before'], unclassified_resolved=a['unclassified_resolved'],
               unclassified_left=a['unclassified_left'], legs_merged=a['applied']['legs_merged'],
               verdicts_corrected=a['applied']['verdicts_corrected_classified'], labels_reattached=a['applied']['reattached'],
               dropped=a['dropped'], key_map_dropped=a['key_map_dropped'])
json.dump(rep, open(OUT, 'w'), indent=1)
print(json.dumps({k: rep[k] for k in ('sample_n', 'fields', 'reextracted_fields')}))
