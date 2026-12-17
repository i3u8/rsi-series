"""Independent check of the reduced program (multiw.py) and of the certificate (cert63.py) at small N: the same Gram
program written densely over all inputs, without symmetry reduction, with the worst case over every input x:
per query t, Gamma^(i) >= 0 (i in [N]), nul >= 0, H^z >= 0 supported on inputs containing z,
C_t = sum_i Gamma^(i) + nul, C_{t+1} = sum_i Z_i Gamma^(i) Z_i + nul - sum_z H^z >= 0, C_0 = J, C_T = 0;
minimize max_x sqrt(|x|/N) sum_t C_t(x, x).
usage: densecheck.py N T k1 k2 ..."""
import os, sys, itertools
for _v in ("RAYON_NUM_THREADS", "OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"): os.environ[_v] = "1"
import numpy as np, cvxpy as cp
from math import sqrt
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import multiw as MW, cert63

def dense(N, T, S, free=False, solver="SCS"):
    xs = [x for x in itertools.product((0, 1), repeat=N) if sum(x) in S]; n = len(xs)
    Z = [np.diag([(-1.0) ** x[i] for x in xs]) for i in range(N)]
    C = [np.ones((n, n))] + [cp.Variable((n, n), PSD=True) for _ in range(T - 1)] + [cp.Variable((n, n), PSD=True) if free else np.zeros((n, n))]
    cons = []
    for t in range(T):
        G = [cp.Variable((n, n), PSD=True) for _ in range(N)]; nul = cp.Variable((n, n), PSD=True)
        hal = 0
        for z in range(N):
            sup = [j for j, x in enumerate(xs) if x[z]]
            Hz = cp.Variable((len(sup), len(sup)), PSD=True)
            P = np.zeros((n, len(sup))); P[sup, range(len(sup))] = 1
            hal = hal + P @ Hz @ P.T
        cons += [sum(G) + nul == C[t], sum(Z[i] @ G[i] @ Z[i] for i in range(N)) + nul - hal == C[t + 1]]
    tau = cp.Variable()
    cons += [sqrt(sum(x) / N) * sum(C[t][j, j] for t in range(T)) <= tau for j, x in enumerate(xs)]
    p = cp.Problem(cp.Minimize(tau), cons)
    if solver == "SCS": p.solve(solver="SCS", eps_abs=1e-8, eps_rel=1e-8, max_iters=500000)   # interior-point values are slightly infeasible here
    else: p.solve(solver="CLARABEL", tol_gap_abs=1e-9, tol_gap_rel=1e-9, tol_feas=1e-9, max_iter=1000)
    return p.status, p.value

if __name__ == "__main__":
    N, T = int(sys.argv[1]), int(sys.argv[2]); S = [int(s) for s in sys.argv[3:]]
    vals = {}
    for free in (True, False):
        st, vd = dense(N, T, S, free); vals[free] = vd
        st2, vr, _ = MW.solve(N, T, S, {a: sqrt(a / N) for a in S}, tol=1e-8, free=free, solver="SCS")
        print("N=%d T=%d S=%s free=%d dense %s %.7f   reduced %s %.7f" % (N, T, S, free, st, vd, st2, vr), flush=True)
        if free: assert abs(vd - vr) < 5e-3, (vd, vr)  # solver accuracy about 1e-3; the C_T = 0 runs are less accurate
    lb = float(cert63.certify(N, T, S, 1e-6))
    print("certified LB %.7f (free-end dense optimum above)" % lb)
    assert lb <= vals[True] + 1e-4                      # LB never exceeds the free-end optimum (up to solver accuracy)
