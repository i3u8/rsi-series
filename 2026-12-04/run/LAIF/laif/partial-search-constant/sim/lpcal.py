"""Rigorous lower bound on the continuum value V(1,0) (README, independent check of Theorem 3) by a piecewise-linear calibration.
Unit box system: |p'| <= 2r, |s'| <= 2r, r^2 = R = 1 - p^2 - (K-1)s^2, start (1,0), target s = p (paths stay in 0 <= s <= p).
Triangulation of {0 <= s <= p <= 1} with rational nodes (the line s = p is made of edges). W piecewise linear;
if on every triangle T meeting {R >= 0}: (|W_p| + |W_s|) * 2 sqrt(Rmax(T)) <= 1, and W <= 0 on the line s = p,
then every path needs time >= W(1,0) (dW/dtau >= -(|W_p|+|W_s|) 2r >= -1). An LP maximizes W(1,0); the solution is
then checked in exact rational arithmetic (Rmax(T) = 1 - pmin^2 - (K-1) smin^2 >= R on T, as p, s >= 0).
usage: lpcal.py K n [grade]"""
import os, sys
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"): os.environ[_v] = "1"
import time, numpy as np, scipy.sparse as sp
T0 = time.time()
from fractions import Fraction as Fr
from scipy.optimize import linprog
from scan import c_grk

K = int(sys.argv[1]); n = int(sys.argv[2]); g = int(sys.argv[3]) if len(sys.argv) > 3 else n
den = 2 ** 30
pts = set(Fr(round(i / n * den), den) for i in range(n + 1))
pts |= set(Fr(round(np.cos(0.5 * i / g) * den), den) for i in range(g + 1))   # graded towards p = 1
P = sorted(pts); assert P[0] == 0 and P[-1] == 1; m = len(P)
Pf = np.array([float(x) for x in P])
idx = {}
def node(i, j):
    if (i, j) not in idx: idx[(i, j)] = len(idx)
    return idx[(i, j)]
tris = []   # (v0, v1, v2) as (i, j) pairs
for i in range(1, m):
    for j in range(0, i):
        if 1 - P[i - 1] ** 2 - (K - 1) * P[j] ** 2 < 0: break          # cell entirely outside {R >= 0}
        if j + 1 <= i - 1:
            tris += [((i - 1, j), (i, j), (i, j + 1)), ((i - 1, j), (i, j + 1), (i - 1, j + 1))]
        else:
            tris.append(((i - 1, i - 1), (i, i - 1), (i, i)))
for t in tris:
    for v in t: node(*v)
nv = len(idx); start = idx[(m - 1, 0)]
rows, cols, vals, rhs = [], [], [], []
def grad_coeffs(t, F=float):
    (i0, j0), (i1, j1), (i2, j2) = t
    x0, y0, x1, y1, x2, y2 = (F(P[k]) if F is not float else Pf[k] for k in (i0, j0, i1, j1, i2, j2))
    det = (x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0)
    # W = W0 + a (x - x0) + b (y - y0): a = ((W1-W0)(y2-y0) - (W2-W0)(y1-y0))/det, b = ((W2-W0)(x1-x0) - (W1-W0)(x2-x0))/det
    ca = [(-(y2 - y0) + (y1 - y0)) / det, (y2 - y0) / det, -(y1 - y0) / det]
    cb = [(-(x1 - x0) + (x2 - x0)) / det, -(x2 - x0) / det, (x1 - x0) / det]
    return ca, cb
def rmax(t, F=float):
    imin = min(v[0] for v in t); jmin = min(v[1] for v in t)
    R = 1 - P[imin] ** 2 - (K - 1) * P[jmin] ** 2
    return R if F is not float else float(R)
r = 0
for t in tris:
    ca, cb = grad_coeffs(t); lim = 1 / (2 * np.sqrt(max(rmax(t), 0.0)) + 1e-300)
    vs = [idx[v] for v in t]
    for sa in (1, -1):
        for sb in (1, -1):
            co = [sa * ca[k] + sb * cb[k] for k in range(3)]; sc = max(abs(x) for x in co)   # row scaling
            for k in range(3):
                rows.append(r); cols.append(vs[k]); vals.append(co[k] / sc)
            rhs.append(min(lim, 1e4) / sc); r += 1
diag = [idx[(i, i)] for i in range(m) if (i, i) in idx]
A = sp.csr_matrix((vals, (rows, cols)), shape=(r, nv))
bounds = [(None, None)] * nv
for d in diag: bounds[d] = (None, 0)
c = np.zeros(nv); c[start] = -1
print(f'built {time.time()-T0:.1f}s rows={r}', flush=True)
import highspy
hs = highspy.Highs(); hs.setOptionValue("output_flag", False); hs.setOptionValue("threads", 1)
hs.setOptionValue("solver", "ipm"); hs.setOptionValue("run_crossover", "off"); hs.setOptionValue("ipm_optimality_tolerance", 1e-10); hs.setOptionValue("primal_feasibility_tolerance", 1e-9); hs.setOptionValue("dual_feasibility_tolerance", 1e-9)
lp = highspy.HighsLp(); lp.num_col_ = nv; lp.num_row_ = r
lp.col_cost_ = c; lp.col_lower_ = np.array([-highspy.kHighsInf if bd[0] is None else bd[0] for bd in bounds], float)
lp.col_upper_ = np.array([highspy.kHighsInf if bd[1] is None else bd[1] for bd in bounds], float)
lp.row_lower_ = np.full(r, -highspy.kHighsInf); lp.row_upper_ = np.array(rhs)
Ac = A.tocsc(); lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
lp.a_matrix_.start_ = Ac.indptr; lp.a_matrix_.index_ = Ac.indices; lp.a_matrix_.value_ = Ac.data
hs.passModel(lp); hs.run()
print("status", hs.modelStatusToString(hs.getModelStatus()), flush=True)
class _R: pass
res = _R(); res.x = np.array(hs.getSolution().col_value)
print(f'lp {time.time()-T0:.1f}s', flush=True)
W = res.x; tau = np.pi / 4 - c_grk(K) / np.sqrt(K)
print(f"K={K} nodes={nv} tris={len(tris)} LP W(1,0)={W[start]:.6f} tau_GRK={tau:.6f}", flush=True)
# exact check: clip the line s = p to <= 0, scale down by (1 - kappa), verify every triangle in rationals
Wq = [Fr(float(w)) for w in W]
for d in diag: Wq[d] = min(Wq[d], Fr(0))
qmax = 0.0                                   # float pass: the uniform shrink factor that repairs LP tolerance violations
for t in tris:
    R = float(rmax(t, Fr))
    if R <= 0: continue
    ca, cb = grad_coeffs(t); vs = [idx[v] for v in t]
    a = sum(ca[k] * float(Wq[vs[k]]) for k in range(3)); b = sum(cb[k] * float(Wq[vs[k]]) for k in range(3))
    qmax = max(qmax, 4 * (abs(a) + abs(b)) ** 2 * R)
kappa = Fr(max(0.0, 1 - 1 / np.sqrt(qmax)) + 1e-6).limit_denominator(10 ** 9) + Fr(1, 10 ** 6)
Wq = [w * (1 - kappa) for w in Wq]
print(f"shrink kappa = {float(kappa):.2e}", flush=True)
worst = Fr(0)
for t in tris:
    R = rmax(t, Fr)
    if R <= 0: continue
    ca, cb = grad_coeffs(t, Fr); vs = [idx[v] for v in t]
    a = sum(ca[k] * Wq[vs[k]] for k in range(3)); b = sum(cb[k] * Wq[vs[k]] for k in range(3))
    q = 4 * (abs(a) + abs(b)) ** 2 * R
    assert q <= 1, (t, float(q)); worst = max(worst, q)
assert all(Wq[d] <= 0 for d in diag)
lb = Wq[start]
import math   # safe rounding: V down, c up (pi/4 from float adds < 1e-15, far below the rounding margin)
print(f"exact check ok (max 4(|a|+|b|)^2 Rmax = {float(worst):.9f}); V(1,0) >= {math.floor(float(lb) * 1e6) / 1e6:.6f}; "
      f"c* <= {math.ceil((np.pi/4 - float(lb)) * np.sqrt(K) * 1e4) / 1e4:.4f} (c_GRK = {math.floor(c_grk(K) * 1e4) / 1e4:.4f})")
