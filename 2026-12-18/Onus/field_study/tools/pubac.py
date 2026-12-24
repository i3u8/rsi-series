#!/usr/bin/env python3
"""PubAcDelta from the public PD-RL repo: runs its own $0 check (scripts/reproduce.sh check --only analogcoder) and
reads the regenerated headline (pdrl_loop cli rebuild-results --published). Usage: python3 pubac.py <PD-RL dir> <out.json>"""
import json, re, subprocess, sys, os
D, OUT = os.path.abspath(sys.argv[1]), sys.argv[2]
chk = subprocess.run(['bash', 'scripts/reproduce.sh', 'check', '--only', 'analogcoder'], cwd=D, capture_output=True, text=True)
last = chk.stdout.strip().splitlines()[-1]
py = os.path.join(D, '.venv/bin/python')
code = 'import sys; sys.argv=["x"]; from pdrl_loop import cli; sys.exit(cli.main(["rebuild-results","--published","results/analogcoder_2026-11-11"]))'
rb = subprocess.run([py, '-c', code], cwd=D, capture_output=True, text=True, env=dict(os.environ, PYTHONPATH='src'))
line = next(l for l in rb.stdout.splitlines() if l.startswith('final:'))
m = re.search(r'delta ([+-][\d.]+) pp', line)
json.dump({'check': last, 'check_rc': chk.returncode, 'final_line': line, 'delta_points': float(m.group(1))}, open(OUT, 'w'), indent=1)
print(last, '|', line)
