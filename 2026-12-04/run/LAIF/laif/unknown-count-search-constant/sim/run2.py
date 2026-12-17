"""One numerical solve of the reduced program (multiw.py) with timing; free = 1 leaves C_T free.
usage: run2.py N T free tol k1 k2 ...   e.g. run2.py 1024 100 1 1e-8 1 4"""
import sys, time, multiw
from math import sqrt
N, T, fr, tol = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]); S = [int(s) for s in sys.argv[5:]]
t0 = time.time()
st, v, E = multiw.solve(N, T, S, {a: sqrt(a / N) for a in S}, free=fr, tol=tol)
print(N, T, S, "free" if fr else "end0", tol, st, round(v, 6), "viol %.1e" % multiw.solve.viol, {a: round(e, 4) for a, e in E.items()}, "%.0fs" % (time.time() - t0), flush=True)
