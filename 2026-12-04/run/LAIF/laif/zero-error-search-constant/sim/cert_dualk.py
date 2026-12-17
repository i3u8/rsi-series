"""Exact dual certificate for zero-error Find-All with any known k, m = 1 (program of findallk.py), as cert_dual.py:
Lagrangian multipliers mu_t, nu_t >= 0 on the Johnson eigenvalues (rational, rounded from the solver), y, z by back
substitution, Z_t from the square linear map Z -> A(Z) (block coordinates vs orbit keys), checked PSD exactly;
then every algorithm, of any length, costs >= 1 - <y_0, 1>.
usage: cert_dualk.py k N T [eps]"""
import os, sys
for _v in ("RAYON_NUM_THREADS", "OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"): os.environ[_v] = "1"
import numpy as np, cvxpy as cp, sympy
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import findallk as F

def zcoords(blk):
    cols = []
    for Bq in blk:
        if Bq.shape[1] == 2: cols += [Bq[:, 0, 0], 2 * Bq[:, 0, 1], Bq[:, 1, 1]]
        else: cols += [Bq[:, 0, 0]]
    return np.array(cols, dtype=object).T

def solve_dual(k, N, T, eps):
    blk = F.blocks(k, N); Sp, Sm = F.sums(k, N); J = F.johnson(k, N)
    nq = len(F.keys(k)); w = np.array([1 / float(max(abs(v) for v in row)) for row in Sp])
    r = np.array([float(max(abs(v) for v in row)) for row in J]); Jn = np.array(J, float) / r[:, None]
    blks = []
    for Bq in blk:
        Bs = np.array(Bq, float) * w[:, None, None]; dg = np.sqrt(np.abs(np.einsum("qii->qi", Bs)).max(axis=0)); dg[dg == 0] = 1
        blks.append(Bs / np.outer(dg, dg)[None])
    Spf, Smf = np.array(Sp, float), np.array(Sm, float)
    e = np.zeros(k + 1); e[k] = 1
    y = cp.Variable((T, k + 1)); z = cp.Variable((T, k + 1)); mu = cp.Variable((T, k + 1), nonneg=True); nu = cp.Variable((T, k + 1), nonneg=True)
    cons = []
    for t in range(T):
        cons += [y[t] + z[t] == Jn.T @ mu[t], -z[t, k] >= eps]
        cons += [(y[t + 1] + z[t] == e - Jn.T @ nu[t]) if t + 1 < T else (z[t] == -Jn.T @ nu[t])]
        lhs = cp.multiply(w, Spf @ y[t] + Smf @ z[t]); rhs = 0
        for Bs in blks:
            d = Bs.shape[1]; Zb = cp.Variable((d, d), symmetric=True)
            cons.append(Zb - eps * np.eye(d) >> 0 if d > 1 else Zb[0, 0] >= eps)
            rhs = rhs + cp.hstack([cp.trace(Zb @ Bs[q]) for q in range(nq)])
        cons.append(lhs == rhs)
    prob = cp.Problem(cp.Maximize(1 - cp.sum(y[0])), cons)
    prob.solve(solver="CLARABEL", tol_gap_abs=1e-9, tol_gap_rel=1e-9, tol_feas=1e-9, max_iter=2000)
    print("dual status", prob.status, "value", prob.value, file=sys.stderr)
    return mu.value / r[None, :], nu.value / r[None, :], blk, Sp, Sm, J

def certify(k, N, T, eps):
    mu, nu, blk, Sp, Sm, J = solve_dual(k, N, T, eps)
    q = 10 ** 18; K1 = k + 1
    rat = lambda x: Fr(max(0, int(round(x * q))), q)
    JT = lambda v: [sum(Fr(int(J[i, j])) * v[i] for i in range(K1)) for j in range(K1)]
    Ainv = sympy.Matrix([[int(v) for v in row] for row in zcoords(blk)]).inv()
    muF = [[rat(x) for x in row] for row in mu]; nuF = [[rat(x) for x in row] for row in nu]
    e = [0] * k + [1]
    y = [None] * T; z = [None] * T
    z[T - 1] = [-v for v in JT(nuF[T - 1])]
    for t in range(T - 1, -1, -1):
        y[t] = [a - b for a, b in zip(JT(muF[t]), z[t])]
        if t > 0: z[t - 1] = [ee - a - b for ee, a, b in zip(e, JT(nuF[t - 1]), y[t])]
    for t in range(T):
        if z[t][k] > 0: print("rho < 0 at t =", t); return None
        rhs = sympy.Matrix([sum(int(Sp[qq, j]) * y[t][j] + int(Sm[qq, j]) * z[t][j] for j in range(K1)) for qq in range(Sp.shape[0])])
        Zc = list(Ainv * rhs); i = 0
        for Bq in blk:
            if Bq.shape[1] == 2:
                a, b, c = Zc[i:i + 3]; i += 3
                if not (a >= 0 and c >= 0 and a * c - b * b >= 0): print("Z not PSD at t =", t); return None
            else:
                if not Zc[i] >= 0: print("Z not PSD at t =", t); return None
                i += 1
    return Fr(1) - sum(y[0])

if __name__ == "__main__":
    k, N, T = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); eps = float(sys.argv[4]) if len(sys.argv) > 4 else 1e-7
    LB = certify(k, N, T, eps)
    Hk = sum(r ** -0.5 for r in range(1, k + 1)); ref = np.pi / 4 * np.sqrt(N) * Hk
    if LB is not None:
        print("k=%d N=%d T=%d eps=%g: CERTIFIED every zero-error Find-All algorithm uses >= %.6f queries in expectation"
              " (ratio %.5f to (pi/4) sqrt(N) H_k)" % (k, N, T, eps, float(LB), float(LB) / ref), flush=True)
