"""Rigorous lower bound for zero-error search with |x| in S unknown (program of multiw.py, truncated at T queries,
so it holds for algorithms of any length): for every algorithm, max_a w_a E_a >= sum_a lam_a w_a E_a >= LB.
Dual (potential) certificate with symmetric Y_t, Yt_t (per S_N irrep l), Y_T = 0, D_l = diag(lam_a w_a):
  (nul) D - Y_t + Yt_{t+1} >= 0        (G) A*(D - Y_t) + AZ*(Yt_{t+1}) >= 0   (per l')
  (H)  -AH*(Yt_{t+1}) >= 0             (Z) Y_{t+1} - Yt_{t+1} >= 0
Then for every feasible run <D, C_t> + <Y_{t+1}, C_{t+1}> >= <Y_t, C_t>, so sum_{t<T} <D, C_t> >= <Y_0, C_0> = LB
(C_0 = all ones on l = 0). Y, Yt, lam are rationals (multiples of 2^-40 and a rational lam); the conditions without
Clebsch-Gordan factors are checked by exact LDL, those with CG factors (A*, AZ*, AH*) by mpmath interval enclosures:
midpoint M, radius r per entry, then exact LDL of M - n r_max I (Weyl). w_a is a rational lower bound of sqrt(a/N).
usage: cert63.py N T k1 k2 ... [--eps 1e-6]   (builds and checks a certificate, writes cert_N<N>_S<k1-k2-..>.json)
       cert63.py verify cert_N<N>_S<...>.json [tamper]   (re-checks a stored certificate; tamper > 0 must fail)"""
import os, sys, json
for _v in ("RAYON_NUM_THREADS", "OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"): os.environ[_v] = "1"
import numpy as np
from fractions import Fraction as Fr
from math import isqrt
import mpmath
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import multiw as MW

def adj(X, Y):          # A*(Y)_(p,q) = sum_ij X[i,j,p,q] Y(i,j)
    return np.einsum("ijpq,ij->pq", X, Y)

def dual_numeric(N, T, S, eps, lam_fixed=None):
    import cvxpy as cp
    S, L, Cl, Gl, Hl = MW.structure(N, S)
    M, MZ = MW.maps(N, S)
    hidx = [[Gl[lp].index(u) for u in Hl[lp]] for lp in range(L + 1)]
    w = {a: np.sqrt(a / N) for a in S}
    lam = cp.Variable(len(S), nonneg=True)
    D = [cp.diag(cp.hstack([lam[S.index(a)] * w[a] for a in Cl[l]])) if Cl[l] else None for l in range(L + 1)]
    Y = [[cp.Variable((len(Cl[l]),) * 2, symmetric=True) if Cl[l] else None for l in range(L + 1)] for t in range(T)]
    Yt = [[cp.Variable((len(Cl[l]),) * 2, symmetric=True) if Cl[l] else None for l in range(L + 1)] for t in range(T + 1)]
    Y.append([np.zeros((len(Cl[l]),) * 2) if Cl[l] else None for l in range(L + 1)])
    cons = [cp.sum(lam) == 1] if lam_fixed is None else [lam == np.array(lam_fixed, float)]
    def cadj(X, Z): return sum(Z[i, j] * X[i, j] for i in range(X.shape[0]) for j in range(X.shape[1]))
    for t in range(T):
        for l in range(L + 1):
            if Cl[l]:
                n = len(Cl[l])
                cons += [D[l] - Y[t][l] + Yt[t + 1][l] >> eps * np.eye(n), Y[t + 1][l] - Yt[t + 1][l] >> eps * np.eye(n)]
        for lp in range(L + 1):
            g = 0; h = 0
            for l in (lp, lp + 1):
                if (l, lp) not in M: continue
                g = g + cadj(M[l, lp], D[l] - Y[t][l]) + cadj(MZ[l, lp], Yt[t + 1][l])
                hi = hidx[lp]
                if hi: h = h - cadj(M[l, lp][:, :, hi][:, :, :, hi], Yt[t + 1][l])
            if Gl[lp]: cons += [(g + g.T) / 2 >> eps * np.eye(len(Gl[lp]))]
            if Hl[lp]: cons += [(h + h.T) / 2 >> eps * np.eye(len(Hl[lp]))]
    obj = cp.sum(Y[0][0])
    prob = cp.Problem(cp.Maximize(obj), cons)
    prob.solve(solver="CLARABEL", tol_gap_abs=1e-9, tol_gap_rel=1e-9, tol_feas=1e-9, max_iter=1000)
    val = lambda Z: None if Z is None else (Z.value if hasattr(Z, "value") else Z)
    return prob.status, prob.value, lam.value, [[val(z) for z in r] for r in Y], [[val(z) for z in r] for r in Yt]

def ivends(x):
    """exact Fraction endpoints of an mpmath interval"""
    from mpmath.libmp import to_rational
    return tuple(Fr(*to_rational(e)) for e in x._mpi_)

def ldl_psd(Mq):
    """exact: Mq (Fractions, symmetric) positive definite?"""
    A = [row[:] for row in Mq]; n = len(A)
    if any(A[i][j] != A[j][i] for i in range(n) for j in range(i)): return False   # only symmetric matrices are certified
    for k in range(n):
        if A[k][k] <= 0: return False
        for i in range(k + 1, n):
            f = A[i][k] / A[k][k]
            for j in range(k + 1, n): A[i][j] -= f * A[k][j]
    return True

def check(N, T, S, lq, Yq, Ytq):
    """exact verification of a rational certificate; returns (ok, number of PD checks)"""
    S_, L, Cl, Gl, Hl = MW.structure(N, S)
    # rational w_a <= sqrt(a/N) (exact when a/N is a rational square); a lower weight only lowers the bound
    w = {a: Fr(isqrt(a * 2 ** 100 // N), 2 ** 50) for a in S}
    assert all(x * x * N <= a for a, x in w.items())
    Dq = [[[lq[S.index(a)] * w[a] if i == j else Fr(0) for j, _ in enumerate(Cl[l])] for i, a in enumerate(Cl[l])] if Cl[l] else None
          for l in range(L + 1)]
    sub = lambda A, B: [[A[i][j] - B[i][j] for j in range(len(A))] for i in range(len(A))]
    add = lambda A, B: [[A[i][j] + B[i][j] for j in range(len(A))] for i in range(len(A))]
    mpmath.iv.dps = 60
    def cgi(l, lp, a, b):          # interval CG, same formula as MW.cg
        jp2 = N - 1 - 2 * lp; m2 = N - 2 * a; w_ = a - b
        if not (lp <= w_ <= N - 1 - lp) or not (l <= a <= N - l): return mpmath.iv.mpf(0)
        A = mpmath.iv.mpf(jp2 + m2 + 1) / 2; B = mpmath.iv.mpf(jp2 - m2 + 1) / 2; Dd = mpmath.iv.mpf(jp2 + 1)
        if lp == l: return mpmath.iv.sqrt(A / Dd) if b == 0 else mpmath.iv.sqrt(B / Dd)
        if lp == l - 1: return -mpmath.iv.sqrt(B / Dd) if b == 0 else mpmath.iv.sqrt(A / Dd)
        return mpmath.iv.mpf(0)
    def ivq(x): return mpmath.iv.mpf(x.numerator) / x.denominator     # outward-rounded enclosure of a rational
    def blockcheck(lp, labels, terms):
        """terms: list of (l, sign_mode, Zq) with value sum_l sum_ij cg cg sgn Zq(i,j); checked PD via enclosure"""
        n = len(labels); E = [[mpmath.iv.mpf(0)] * n for _ in range(n)]
        for l, mode, Zq in terms:
            for p, (b, a) in enumerate(labels):
                if a not in Cl[l]: continue
                i = Cl[l].index(a); cp_ = cgi(l, lp, a, b)
                for q, (b2, a2) in enumerate(labels):
                    if a2 not in Cl[l]: continue
                    j = Cl[l].index(a2); sg = -1 if (mode == "Z" and b != b2) else 1
                    E[p][q] = E[p][q] + sg * cp_ * cgi(l, lp, a2, b2) * ivq(Zq[i][j])
        ends = [[ivends(E[p][q]) for q in range(n)] for p in range(n)]
        mid = [[(lo + hi) / 2 for lo, hi in row] for row in ends]
        mid = [[(mid[p][q] + mid[q][p]) / 2 for q in range(n)] for p in range(n)]   # the true matrix is symmetric and lies within rad of this
        rad = max((hi - lo) / 2 for row in ends for lo, hi in row)
        assert rad < Fr(1, 10 ** 30), rad
        return ldl_psd([[mid[p][q] - (n * rad if p == q else 0) for q in range(n)] for p in range(n)])
    ok = True; ncheck = 0
    for t in range(T):
        for l in range(L + 1):
            if not Cl[l]: continue
            Yn = Yq[t + 1][l] if t + 1 < T else [[Fr(0)] * len(Cl[l]) for _ in Cl[l]]
            r1 = ldl_psd(add(sub(Dq[l], Yq[t][l]), Ytq[t + 1][l])); r2 = ldl_psd(sub(Yn, Ytq[t + 1][l])); ok &= r1 and r2; ncheck += 2
            if not (r1 and r2): print("fail nul/Z", t, l, r1, r2)
        for lp in range(L + 1):
            terms = []; hterms = []
            for l in (lp, lp + 1):
                if l > L or not Cl[l]: continue
                terms += [(l, "I", sub(Dq[l], Yq[t][l])), (l, "Z", Ytq[t + 1][l])]
                hterms += [(l, "I", [[-x for x in row] for row in Ytq[t + 1][l]])]
            if Gl[lp]:
                r1 = blockcheck(lp, Gl[lp], terms); ok &= r1; ncheck += 1
                if not r1: print("fail G", t, lp)
            if Hl[lp]:
                r1 = blockcheck(lp, Hl[lp], hterms); ok &= r1; ncheck += 1
                if not r1: print("fail H", t, lp)
        if not ok: print("FAIL at t =", t, "after", ncheck, "checks"); break
    return ok, ncheck

def certify(N, T, S, eps=1e-6, out=None):
    S = sorted(S)
    st, v, lam, Y, Yt = dual_numeric(N, T, S, eps)
    print("dual numeric (lam free):", st, v, "lam", lam, flush=True)
    lq = [Fr(float(x)).limit_denominator(10 ** 6) for x in np.clip(lam, 0, None)]; s_ = sum(lq); lq = [x / s_ for x in lq]
    st, v, lam, Y, Yt = dual_numeric(N, T, S, eps, [float(x) for x in lq])
    print("dual numeric (lam fixed %s):" % [str(x) for x in lq], st, v, flush=True)
    assert st in ("optimal", "optimal_inaccurate"), st   # rigor comes from the exact check below
    Q = lambda x: Fr(round(float(x) * 2 ** 40), 2 ** 40)
    for delta in (0, 1e-9, 1e-8, 1e-7, 1e-6, 3e-6, 1e-5, 3e-5, 1e-4, 3e-4, 1e-3):
        sh = lambda z, t: None if z is None else z - delta * (T - t) * np.eye(len(z))   # repair shift delta_t = delta (T - t)
        Yq = [[None if z is None else [[Q((sh(z, t)[i][j] + sh(z, t)[j][i]) / 2) for j in range(len(z))] for i in range(len(z))] for z in row] for t, row in enumerate(Y)]
        Ytq = [[None if z is None else [[Q((sh(z, t)[i][j] + sh(z, t)[j][i]) / 2) for j in range(len(z))] for i in range(len(z))] for z in row] for t, row in enumerate(Yt)]
        ok, ncheck = check(N, T, S, lq, Yq, Ytq)
        print('delta', delta, 'ok' if ok else 'fail', flush=True)
        if ok: break
    LB = sum(sum(row) for row in Yq[0][0])
    print("N=%d T=%d S=%s: %d PD checks %s; certified max_a sqrt(a/N) E_a >= %.6f (lam = %s)"
          % (N, T, S, ncheck, "PASS" if ok else "FAIL", float(LB), [str(x) for x in lq]), flush=True)
    assert ok
    if out:
        json.dump({"N": N, "T": T, "S": S, "lam": [str(x) for x in lq], "LB": str(LB), "LBf": float(LB),
                   "Y": [[None if z is None else [[str(x) for x in rr] for rr in z] for z in row] for row in Yq],
                   "Yt": [[None if z is None else [[str(x) for x in rr] for rr in z] for z in row] for row in Ytq]}, open(out, "w"))
    return LB

def verify(path, tamper=0.0):
    """re-check a stored certificate from its JSON file; tamper > 0 adds tamper to every entry of Y_0 (must then fail)"""
    d = json.load(open(path)); P = lambda z: None if z is None else [[Fr(x) for x in r] for r in z]
    Yq = [[P(z) for z in row] for row in d["Y"]]; Ytq = [[P(z) for z in row] for row in d["Yt"]]
    lq = [Fr(x) for x in d["lam"]]
    assert all(x >= 0 for x in lq) and sum(lq) == 1
    if tamper: Yq[0][0] = [[x + Fr(tamper) for x in r] for r in Yq[0][0]]
    ok, n = check(d["N"], d["T"], d["S"], lq, Yq, Ytq)
    LB = sum(sum(r) for r in Yq[0][0])
    assert tamper or LB == Fr(d["LB"])
    print("%s: N=%d T=%d S=%s %d checks %s, LB = %.6f" % (os.path.basename(path), d["N"], d["T"], d["S"], n, "PASS" if ok else "FAIL", float(LB)))
    return ok

if __name__ == "__main__":
    if sys.argv[1] == "verify":
        tamper = float(sys.argv[3]) if len(sys.argv) > 3 else 0.0
        ok = verify(sys.argv[2], tamper); assert ok == (tamper == 0), "tampered certificate passed" if tamper else "FAIL"
        sys.exit()
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    eps = float(sys.argv[sys.argv.index("--eps") + 1]) if "--eps" in sys.argv else 1e-6
    if "--eps" in sys.argv: args.remove(sys.argv[sys.argv.index("--eps") + 1])
    N, T = int(args[0]), int(args[1]); S = [int(x) for x in args[2:]]
    certify(N, T, S, eps, out=os.path.join(os.path.dirname(os.path.abspath(__file__)), "cert_N%d_S%s.json" % (N, "-".join(map(str, S)))))
