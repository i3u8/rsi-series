"""Rigorous check of an N-uniform certificate of unif63.py: every condition matrix (nul, G, H) is positive definite for
all tau in [0, inf] and s in [0, s0]. Branch and bound over (tau, s) boxes; each entry is enclosed by the intersection of
its naive interval value and the centred form g(centre) + dg/dtau(box)[-r_t, r_t] + dg/ds(box)[-r_s, r_s]; positive
definiteness of every matrix in the enclosure by interval Cholesky (all pivots > 0). The tail tau in [TMAX, inf] is
checked with naive intervals, split in s and in rho. Coefficients and lam must be exact floats (the certificate JSON).
usage: unifv63.py cert.json [s0] [maxboxes] [--tamper d]   (run2, the second-order test, is used; run is first order)"""
import os, sys, json, time
for _v in ("RAYON_NUM_THREADS", "OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"): os.environ[_v] = "1"
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from iv63 import I, AD, AD2, dn, up
import unif63 as U

def h_ad(n, d, s):
    """sqrt((n0 + n1 s^2)/(d0 + d1 s^2)) for AD s (value and s-derivative)"""
    s2 = s.v.sq() if isinstance(s, AD) else I.c(s).sq()
    Nn = I.c(float(n[0])) + I.c(float(n[1])) * s2; Dd = I.c(float(d[0])) + I.c(float(d[1])) * s2
    v = (Nn * Dd.recip_pos()).sqrt_pos()
    if not isinstance(s, AD): return v
    # dv/ds = s (n1 D - d1 N) / (D^2 v)
    dv = s.v * (I.c(float(n[1])) * Dd - I.c(float(d[1])) * Nn) * (Dd.sq() * v).recip_pos()
    return AD(v, I(0.0), dv)                               # d/dtau = 0; s is the box variable (ds/ds = 1)

def spow(x, e, s):
    for _ in range(e): x = x * s
    return x

def basis_ad(tau, s, A, M, tail=False):
    K_ = type(tau) if isinstance(tau, (AD, AD2)) else None
    one = K_.c(1.0) if K_ else I(1.0)
    ph, php, dph = [one], [one], [K_.c(0.0) if K_ else I(0.0)]
    for a in A:
        r = a * (tau + a).recip_pos(); rp = a * (tau + s + a).recip_pos()
        u, upp = 2 * r - 1.0, 2 * rp - 1.0
        T, Tp, TD = [one, u], [one, upp], [0.0, 1.0]
        for k in range(1, M):
            T.append(2 * (u * T[k]) - T[k - 1]); Tp.append(2 * (upp * Tp[k]) - Tp[k - 1])
            TD.append(2 * Tp[k] + 2 * (u * TD[k]) - TD[k - 1])
        fac = (r * rp) * (I.c(-2.0) * I.c(a).recip_pos())     # (u' - u)/s = -2 rho rho'/a
        for k in range(1, M + 1):
            ph.append(T[k]); php.append(Tp[k]); dph.append(fac * TD[k])
    return ph, php, dph

def combine(x, ph):
    acc = ph[0] * float(x[0])
    for k in range(1, len(x)):
        if x[k] != 0.0: acc = acc + ph[k] * float(x[k])
    return acc

def cond_enclosures(cert, tlo, thi, slo, shi, tail=False):
    """per condition: list of (kind, l, matrix of I enclosures) for a batch of boxes"""
    A, M, X, lam1 = cert["A"], cert["M"], cert["X"], cert["lam1"]
    Dh = [[[lam1, 0.0], [0.0, 2 * (1 - lam1)]]] * 2 + [[[2 * (1 - lam1)]]] * 3
    ops_ad = {"h": h_ad, "spow": spow, "zero": 0.0}
    def build(tau, s):
        ph, php, dph = basis_ad(tau, s, A, M)
        F = U.blocks_from([combine(X[k], ph) for k in range(9)]); Fp = U.blocks_from([combine(X[k], php) for k in range(9)])
        dF = U.blocks_from([combine(X[k], dph) for k in range(9)])
        return U.conds(F, Fp, dF, Dh, s, ops_ad)
    if tail:
        tau = I(tlo, thi); s = I(slo, shi)
        return [(k, l, [[I.c(e) for e in row] for row in Mx]) for k, l, Mx in build(tau, s)]
    tau = AD(I(tlo, thi), I(1.0), I(0.0)); s = AD(I(slo, shi), I(0.0), I(1.0))
    box = build(tau, s)
    tc, sc = (tlo + thi) / 2, (slo + shi) / 2                 # float centres; radii rounded up so the box is covered
    r1 = up(np.maximum(up(thi - tc), up(tc - tlo))); r2 = up(np.maximum(up(shi - sc), up(sc - slo)))
    rt, rs = I(-r1, r1), I(-r2, r2)
    cen = build(AD(I(tc), I(1.0), I(0.0)), AD(I(sc), I(0.0), I(1.0)))
    out = []
    for (k, l, Mb), (_, _, Mc) in zip(box, cen):
        n = len(Mb); E = [[None] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                b = AD.c(Mb[i][j]); c = AD.c(Mc[i][j])
                cf = c.v + b.t * rt + b.s * rs
                E[i][j] = I(np.maximum(cf.lo, b.v.lo), np.minimum(cf.hi, b.v.hi))
        out.append((k, l, E))
    return out

def chol_ok(E):
    """interval Cholesky: True where every symmetric matrix in the enclosure is positive definite"""
    n = len(E); A = [[E[i][j] for j in range(n)] for i in range(n)]
    ok = np.ones_like(A[0][0].lo, dtype=bool)
    for k in range(n):
        piv = A[k][k]; ok &= piv.lo > 0
        if k == n - 1: break
        pl = np.where(ok, piv.lo, 1.0); ph_ = np.where(ok, piv.hi, 1.0); inv = I(pl, ph_).recip_pos()
        for i in range(k + 1, n):
            for j in range(i, n):
                prod = A[i][k].sq() * inv if i == j else (A[i][k] * A[k][j]) * inv
                A[i][j] = A[i][j] - prod
                if j != i: A[j][i] = A[i][j]
    return ok

def run(cert, s0, maxboxes=5_000_000, TMAX=1e4, batch=20000, verbose=True):
    t0 = time.time()
    edges = np.concatenate([[0.0], np.geomspace(1e-5, TMAX, 4000)])
    Q = [(edges[:-1], edges[1:], np.zeros(len(edges) - 1), np.full(len(edges) - 1, s0))]
    done = 0; nb = 0
    while Q:
        tlo, thi, slo, shi = Q.pop()
        if len(tlo) > batch:
            Q.append((tlo[batch:], thi[batch:], slo[batch:], shi[batch:])); tlo, thi, slo, shi = tlo[:batch], thi[:batch], slo[:batch], shi[:batch]
        nb += len(tlo); assert nb <= maxboxes, "box budget exhausted"
        ok = np.ones(len(tlo), bool)
        for k, l, E in cond_enclosures(cert, tlo, thi, slo, shi):
            if len(E): ok &= chol_ok(E)
        bad = ~ok
        if bad.any():
            tl, th, sl, sh = tlo[bad], thi[bad], slo[bad], shi[bad]
            i = np.argmin(th - tl)
            assert np.maximum(th - tl, sh - sl).min() > 1e-12, ("box width underflow", tl[i], th[i], sl[i], sh[i])
            # split the wider side (tau and s enter as tau + s, so widths are compared directly)
            fl = (sh - sl) > (th - tl)
            tm = (tl + th) / 2; sm = (sl + sh) / 2
            T1 = np.concatenate([tl[~fl], tm[~fl], tl[fl], tl[fl]]); T2 = np.concatenate([tm[~fl], th[~fl], th[fl], th[fl]])
            S1n = np.concatenate([sl[~fl], sl[~fl], sl[fl], sm[fl]]); S2n = np.concatenate([sh[~fl], sh[~fl], sm[fl], sh[fl]])
            Q.append((T1, T2, S1n, S2n))
        done += ok.sum()
        if verbose and nb % 200000 < batch: print("boxes %d verified %d queue %d  %.0fs" % (nb, done, sum(len(q[0]) for q in Q), time.time() - t0), flush=True)
    # tail: tau in [TMAX, inf], naive intervals, split in s
    ns = 1
    while True:
        se = np.linspace(0, s0, ns + 1)
        ok = np.ones(ns, bool)
        for k, l, E in cond_enclosures(cert, np.full(ns, TMAX), np.full(ns, np.inf), se[:-1], se[1:], tail=True):
            if len(E): ok &= chol_ok(E)
        if ok.all(): break
        ns *= 4; assert ns < 10 ** 6, "tail fails"
    print("VERIFIED: all conditions PD on tau in [0, inf], s in [0, %g]; %d boxes + %d tail boxes, %.0fs" % (s0, nb, ns, time.time() - t0), flush=True)
    return True

def h_ad2(n, d, s):
    """sqrt((n0 + n1 s^2)/(d0 + d1 s^2)) with AD2 arithmetic"""
    s2 = s * s
    Nn = s2 * float(n[1]) + float(n[0]) if n[1] else AD2.c(float(n[0]))
    Dd = s2 * float(d[1]) + float(d[0]) if d[1] else AD2.c(float(d[0]))
    return (Nn * Dd.recip_pos()).sqrt_pos()

def build2(cert, tau, s):
    A, M, X, lam1 = cert["A"], cert["M"], cert["X"], cert["lam1"]
    Dh = [[[lam1, 0.0], [0.0, 2 * (1 - lam1)]]] * 2 + [[[2 * (1 - lam1)]]] * 3
    ph, php, dph = basis_ad(tau, s, A, M)
    F = U.blocks_from([combine(X[k], ph) for k in range(9)]); Fp = U.blocks_from([combine(X[k], php) for k in range(9)])
    dF = U.blocks_from([combine(X[k], dph) for k in range(9)])
    return U.conds(F, Fp, dF, Dh, s, {"h": h_ad2, "spow": spow, "zero": 0.0})

def ok2(cert, tlo, thi, slo, shi):
    """second-order Taylor test per box: M(c + D) = M(c) + J(c) D + R, |D_t| <= r1, |D_s| <= r2, R in
    (1/2)(tt [0, r1^2] + 2 ts [-r1 r2, r1 r2] + ss [0, r2^2]) with the Hessian enclosed over the box. The affine part
    is PD on the box iff PD at its 4 corners (convexity of the PD cone), each checked with R by interval Cholesky."""
    box = build2(cert, AD2.var(tlo, thi, 0), AD2.var(slo, shi, 1))
    tc, sc = (tlo + thi) / 2, (slo + shi) / 2
    r1 = up(np.maximum(up(thi - tc), up(tc - tlo))); r2 = up(np.maximum(up(shi - sc), up(sc - slo)))
    cen = build2(cert, AD2.var(tc, tc, 0), AD2.var(sc, sc, 1))
    T2, S2, TS = I(0.0, up(r1 * r1)), I(0.0, up(r2 * r2)), I(-up(r1 * r2), up(r1 * r2))
    ok = np.ones(len(tlo), bool)
    for (k, l, Mb), (_, _, Mc) in zip(box, cen):
        n = len(Mb)
        if n == 0: continue
        R = [[None] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                b = AD2.c(Mb[i][j]); R[i][j] = (b.tt * T2 + 2.0 * (b.ts * TS) + b.ss * S2) * 0.5
        for st in (-1.0, 1.0):
            for ss_ in (-1.0, 1.0):
                E = [[None] * n for _ in range(n)]
                for i in range(n):
                    for j in range(n):
                        c = AD2.c(Mc[i][j]); E[i][j] = c.v + c.t * (st * r1) + c.s * (ss_ * r2) + R[i][j]
                ok &= chol_ok(E)
    return ok

def run2(cert, s0, maxboxes=5_000_000, TMAX=1e7, batch=5000, verbose=True, ns0=8):
    t0 = time.time()
    edges = np.concatenate([[0.0], np.geomspace(1e-4, TMAX, 3600)]); se = np.linspace(0.0, s0, ns0 + 1)
    tl, sl = np.meshgrid(edges[:-1], se[:-1], indexing="ij"); th, sh = np.meshgrid(edges[1:], se[1:], indexing="ij")
    Q = [(tl.ravel(), th.ravel(), sl.ravel(), sh.ravel())]
    nb = 0; done = 0
    while Q:
        tlo, thi, slo, shi = Q.pop()
        if len(tlo) > batch:
            Q.append((tlo[batch:], thi[batch:], slo[batch:], shi[batch:])); tlo, thi, slo, shi = tlo[:batch], thi[:batch], slo[:batch], shi[:batch]
        nb += len(tlo); assert nb <= maxboxes, "box budget exhausted"
        ok = ok2(cert, tlo, thi, slo, shi); done += ok.sum()
        bad = ~ok
        if bad.any():
            tl, th, sl, sh = tlo[bad], thi[bad], slo[bad], shi[bad]
            i = np.argmin(np.maximum(th - tl, sh - sl))
            assert np.maximum(th - tl, sh - sl).min() > 1e-10, ("box width underflow", tl[i], th[i], sl[i], sh[i])
            fl = (sh - sl) > (th - tl)
            tm = (tl + th) / 2; sm = (sl + sh) / 2
            Q.append((np.concatenate([tl[~fl], tm[~fl], tl[fl], tl[fl]]), np.concatenate([tm[~fl], th[~fl], th[fl], th[fl]]),
                      np.concatenate([sl[~fl], sl[~fl], sl[fl], sm[fl]]), np.concatenate([sh[~fl], sh[~fl], sm[fl], sh[fl]])))
        if verbose and (nb // batch) % 40 == 0: print("boxes %d verified %d queue %d  %.0fs" % (nb, done, sum(len(q[0]) for q in Q), time.time() - t0), flush=True)
    ns = 1
    while True:
        se = np.linspace(0, s0, ns + 1); ok = np.ones(ns, bool)
        for k, l, E in cond_enclosures(cert, np.full(ns, TMAX), np.full(ns, np.inf), se[:-1], se[1:], tail=True):
            if len(E): ok &= chol_ok(E)
        if ok.all(): break
        ns *= 4; assert ns < 10 ** 6, "tail fails"
    print("VERIFIED (2nd order): all conditions PD on tau in [0, inf], s in [0, %g]; %d boxes + %d tail boxes, %.0fs" % (s0, nb, ns, time.time() - t0), flush=True)
    return True

if __name__ == "__main__":
    from fractions import Fraction as Fr
    args = [a for i, a in enumerate(sys.argv[1:], 1) if not a.startswith("--") and sys.argv[i - 1] != "--tamper"]
    cert = json.load(open(args[0]))
    s0 = float(args[1]) if len(args) > 1 else cert["s0"]
    mb = int(args[2]) if len(args) > 2 else 5_000_000
    if "--tamper" in sys.argv:                      # negative control: raise the bound by d, the check must fail
        dd = float(sys.argv[sys.argv.index("--tamper") + 1]); cert["X"][0][0] += dd; cert.pop("lb_exact", None)
    assert all(float(x) == x for row in cert["X"] for x in row)
    lb = sum(Fr(x) for x in cert["X"][0]) + 2 * sum(Fr(x) for x in cert["X"][1]) + sum(Fr(x) for x in cert["X"][2])
    if "lb_exact" in cert: assert Fr(cert["lb_exact"]) == lb
    print("bound (sum of the l = 0 entries of F(0)) = %s = %.9f, lam = %s" % (lb, float(lb), Fr(cert["lam1"])), flush=True)
    run2(cert, s0, mb)
    print("PASS: every N >= %d has max_k sqrt(k/N) E_k >= %.6f" % (int(np.ceil(1 / s0 ** 2)), np.floor(float(lb) * 1e6) / 1e6))
