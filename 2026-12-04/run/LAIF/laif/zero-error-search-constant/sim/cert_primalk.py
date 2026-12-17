"""Exact primal certificate for any known k (program of findallk.py, gn = 0), as cert_primal.py: a feasible point checked
in exact fractions, whose cost is an upper bound on the optimal expected number of queries of zero-error Find-All, m = 1
(every feasible Gram sequence is realized by an algorithm; the mass left after T rounds restarts an exact
deterministic algorithm with R queries).
Faces: where a Johnson eigenvalue j of C_t is exactly 0, every query block must annihilate the PSD matrix M^(j) with
A(M^(j)) = (Sp J_j^T): these linear equalities are imposed in the solve and kept exactly after rounding.
C_t has no part in the Johnson eigenspaces j > t (each query raises the degree by one): faces at t < k.
usage: cert_primalk.py k N T [eps]"""
import os, sys
for _v in ("RAYON_NUM_THREADS", "OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"): os.environ[_v] = "1"
import numpy as np, cvxpy as cp, sympy
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import findallk as FK, cert_dualk as CD
from math import ceil, asin, pi as PI, sqrt

K = None
def exact_R(N):
    """queries of a deterministic zero-error Find-All: exact amplitude amplification (r among N - K + r, r = K..1)"""
    j = lambda n, k: ceil(PI / (4 * asin(sqrt(k / n))) - 0.5)
    return sum(j(N - K + r, r) for r in range(1, K + 1))

def data(N):
    return FK.blocks(K, N), *FK.sums(K, N), FK.johnson(K, N)

def blockmats(gF, blkF):
    """exact query blocks for coefficients gF: list of 2x2 / 1x1 sympy matrices"""
    return [sympy.Matrix(len(B[0]), len(B[0]), lambda i, j: sum(gF[q] * B[q][i][j] for q in range(len(gF)))) for B in blkF]

def face_mats(blk, Sp, J, zero_eigs):
    """per block: sum over j in zero_eigs of the PSD face matrix M^(j) (exact); the block must annihilate its range"""
    A = sympy.Matrix([[sympy.Integer(int(v)) for v in row] for row in CD.zcoords(blk)])
    out = [sympy.zeros(Bq.shape[1], Bq.shape[1]) for Bq in blk]
    for j in zero_eigs:
        s = sympy.Matrix([sum(int(Sp[q, k]) * int(J[j, k]) for k in range(K + 1)) for q in range(NQ)])
        Mc = list(A.inv() * s); i = 0
        for b, Bq in enumerate(blk):
            if Bq.shape[1] == 2: out[b] += sympy.Matrix([[Mc[i], Mc[i + 1]], [Mc[i + 1], Mc[i + 2]]]); i += 3
            else: out[b] += sympy.Matrix([[Mc[i]]]); i += 1
    return out

def face_rows(blk, Sp, J, zero_eigs):
    """linear equalities (rows over g, exact) forcing every block to annihilate M^(j) for j in zero_eigs"""
    A = sympy.Matrix([[sympy.Integer(int(v)) for v in row] for row in CD.zcoords(blk)])
    rows = []
    for j in zero_eigs:
        s = sympy.Matrix([sum(int(Sp[q, k]) * int(J[j, k]) for k in range(K + 1)) for q in range(NQ)])
        Mc = list(A.inv() * s); i = 0
        for b, Bq in enumerate(blk):
            k = Bq.shape[1]
            if k == 2: M = sympy.Matrix([[Mc[i], Mc[i + 1]], [Mc[i + 1], Mc[i + 2]]]); i += 3
            else: M = sympy.Matrix([[Mc[i]]]); i += 1
            assert all(ev >= 0 for ev in M.eigenvals()), "M not PSD: face argument fails"
            if M.is_zero_matrix: continue
            # rows: (sum_q g_q B_q) M = 0, entries linear in g
            for r in range(k):
                for c in range(k):
                    rows.append([sum(sympy.Integer(int(Bq[q, r, m])) * M[m, c] for m in range(k)) for q in range(NQ)])
    if not rows: return sympy.zeros(0, NQ)
    return _indep(sympy.Matrix(rows))

def _indep(R):
    piv = R.T.rref()[1]
    return R.extract(list(piv), list(range(R.shape[1])))

def solve_margin(N, T, eps, R, faces):
    blkI, Sp, Sm, J = data(N); Sp, Sm, J = (np.array(x, float) for x in (Sp, Sm, J))
    nq = NQ; w = 1 / np.abs(Sp).max(axis=1)
    blk, dgs = [], []
    for Bq in blkI:
        Bs = np.array(Bq, float) * w[:, None, None]; dg = np.sqrt(np.abs(np.einsum("qii->qi", Bs)).max(axis=0)); dg[dg == 0] = 1
        blk.append(Bs / np.outer(dg, dg)[None]); dgs.append(dg)
    Jn = J / np.abs(J).max(axis=1, keepdims=True)
    facemat, nulls = {}, {}
    for t in faces:
        Ms = face_mats(blkI, Sp, J, list(range(t + 1, K + 1)))
        facemat[t] = [m.rank() for m in Ms]
        nulls[t] = [np.array([float(x) for x in m.nullspace()[0]]) if 0 < m.rank() < m.shape[0] else None for m in Ms]
    h = cp.Variable((T, nq)); c = cp.Variable((T + 1, K + 1)); d = cp.Variable(T, nonneg=True)
    cons = [c[0] == np.ones(K + 1), h[0] == (1 / N) / w]
    for t in range(T):
        Fr_ = faces.get(t)
        if Fr_ is not None and Fr_.shape[0]:
            Fn = np.array(Fr_.tolist(), float) * w[None, :]; Fn /= np.abs(Fn).max(axis=1, keepdims=True)
            cons.append(Fn @ h[t] == 0)
        for b, Bq in enumerate(blk):
            M = sum(h[t, q] * Bq[q] for q in range(nq)); n = Bq.shape[1]
            fr = facemat.get(t, [None] * len(blk))[b]
            if fr is None or fr == 0: cons.append(M - eps * np.eye(n) >> 0 if n > 1 else M[0, 0] >= eps)
            elif fr < n:      # 2x2 block with a rank-one face: block = alpha u u^T, margin on alpha
                u = nulls[t][b] * dgs[b]; u = u / np.linalg.norm(u); cons.append(u @ M @ u >= eps)
            # fr == n: block forced to 0 by the face rows
        cons += [c[t] == h[t] @ (Sp * w[:, None])]
        post = h[t] @ (Sm * w[:, None])
        cons += [c[t + 1][:K] == post[:K], c[t + 1][K] == post[K] - d[t]]
        cons += [Jn[:t + 2] @ c[t + 1] >= (eps if t >= 1 else 0), Jn[t + 2:] @ c[t + 1] >= 0]
    prob = cp.Problem(cp.Minimize(cp.sum(c[:T, K]) + R * c[T, K]), cons)
    prob.solve(solver="CLARABEL", tol_gap_abs=1e-9, tol_gap_rel=1e-9, tol_feas=1e-9, max_iter=2000)
    print("primal status", prob.status, "value", prob.value, file=sys.stderr)
    return h.value * w[None, :], d.value, blkI, Sp, Sm, J

def certify(N, T, eps):
    R = exact_R(N)
    blkI, Sp, Sm, J = data(N)
    faces = {t: face_rows(blkI, Sp, J, list(range(t + 1, K + 1))) for t in range(K)}
    g, d, blkI, Sp, Sm, J = solve_margin(N, T, eps, R, faces)
    q = 10 ** 15; rat = lambda x: sympy.Rational(int(round(x * q)), q)
    blkF = [[[[sympy.Integer(int(round(v))) for v in r] for r in Bq[qq]] for qq in range(NQ)] for Bq in blkI]
    SpS = sympy.Matrix([[int(v) for v in row] for row in Sp]); SmS = sympy.Matrix([[int(v) for v in row] for row in Sm])
    JS = sympy.Matrix([[int(v) for v in row] for row in J])
    C = sympy.Matrix([[1] * (K + 1)]); U = sympy.Integer(0)
    wm = [max(abs(int(v)) for v in row) for row in Sp]; Wd = sympy.diag(*[sympy.Rational(1, x) for x in wm])
    for t in range(T):
        U += C[K]
        eig = JS * C.T
        zero = [j for j in range(K + 1) if eig[j] == 0]
        assert all(e >= 0 for e in eig), ("C not PSD", t)
        if t == 0: gt = sympy.Matrix([[sympy.Rational(1, N)] * NQ])
        else:
            g0 = sympy.Matrix([[rat(x * wm[i]) / wm[i] for i, x in enumerate(g[t])]])   # round the scaled variable h = g max|Sp_q|
            rows = [SpS.T] + ([face_rows(blkI, Sp, J, zero)] if zero else [])
            Aeq = sympy.Matrix.vstack(*rows); b = sympy.Matrix.vstack(C.T, sympy.zeros(Aeq.shape[0] - K - 1, 1))
            Aeq_ind = _indep(Aeq.row_join(b)); Aeq, b = Aeq_ind[:, :-1], Aeq_ind[:, -1]
            Aw = Aeq * Wd; corr = Wd * Aw.T * (Aw * Aw.T).inv() * (b - Aeq * g0.T)   # exact least-norm projection in h
            gt = g0 + corr.T
        assert gt * SpS == C, ("equality", t)
        for M in blockmats(list(gt), blkF):
            if M.shape[0] == 1: ok = M[0, 0] >= 0
            else: ok = M[0, 0] >= 0 and M[1, 1] >= 0 and M.det() >= 0
            if not ok: print("block not PSD at t =", t, M.evalf(6), "zero", zero, "det", sympy.N(M.det(), 6), "eig", [sympy.N(e, 6) for e in eig]); return None
        post = gt * SmS
        pe = JS * post.T
        dt = min(max(sympy.Integer(0), rat(d[t])), min(pe)) if d[t] > 1e-9 else sympy.Integer(0)   # tiny halting would leave the faces
        C = post - dt * sympy.Matrix([[0] * K + [1]])
    U += C[K] * R
    return U, R

if __name__ == "__main__":
    K, N, T = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); eps = float(sys.argv[4]) if len(sys.argv) > 4 else 1e-7
    NQ = len(FK.keys(K))
    r = certify(N, T, eps)
    ref = np.pi / 4 * np.sqrt(N) * sum(x ** -0.5 for x in range(1, K + 1))
    if r: print("k=%d N=%d T=%d eps=%g: CERTIFIED feasible point with cost %.6f (ratio %.5f), restart cost R=%d"
                % (K, N, T, eps, float(r[0]), float(r[0]) / ref, r[1]), flush=True)
