"""Computer-assisted proof: the free-flow equilibrium x^e of the continuous-time FIFO model on the 5-link
single-diverge network of cex1div.py (README, Theorem 4) (parameters taken as exact reals) is not globally attractive.
See CERT1.md.

A box B in the section {x_b1 = TH} is cut into sub-boxes.  From each sub-box a time-indexed family of boxes
box(t) = [lo(t), hi(t)], piecewise quadratic in t, is built and verified segment by segment with outward-rounded
interval arithmetic:
  (N)  F_i(x) <= hi_i'(t) on the face x_i = hi_i(t) of box(t), and F_i(x) >= lo_i'(t) on the face x_i = lo_i(t),
so no solution leaves the tube.  Each tube ends in a window in which every solution crosses {x_b1 = TH} inside B
(a full return, no symmetry is used).  The union of the tubes is then a compact forward-invariant set, and it
stays away from x^e.

Run: python certify1.py                  (1 core; prints PASS)
     python certify1.py try <MA> <MB> <5 centre coordinates> <5 half-widths>
                                         (exploration, no proof: prints the hulls for another box)
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"; os.environ["NUMBA_NUM_THREADS"] = "1"
import sys, time, math, random
import numpy as np
from numba import njit
from mpmath import iv, mp

INF = np.inf
@njit(cache=False)
def dn(x): return np.nextafter(x, -INF)
@njit(cache=False)
def up(x): return np.nextafter(x, INF)

# ---- interval "duals" (a, b, da, db): value in [a, b] on a time segment, a.e. time derivative in [da, db] -----
@njit(cache=False)
def imul(a, b, c, d):
    p0, p1, p2, p3 = a * c, a * d, b * c, b * d
    return dn(min(p0, p1, p2, p3)), up(max(p0, p1, p2, p3))
@njit(cache=False)
def add(u, v): return (dn(u[0] + v[0]), up(u[1] + v[1]), dn(u[2] + v[2]), up(u[3] + v[3]))
@njit(cache=False)
def sub(u, v): return (dn(u[0] - v[1]), up(u[1] - v[0]), dn(u[2] - v[3]), up(u[3] - v[2]))
@njit(cache=False)
def mul(u, v):
    a, b = imul(u[0], u[1], v[0], v[1]); c, d = imul(u[2], u[3], v[0], v[1]); e, f = imul(u[0], u[1], v[2], v[3])
    return (a, b, dn(c + e), up(d + f))
@njit(cache=False)
def inv(v):                                                        # 1/v, v > 0;  (1/v)' = -v'/v^2
    assert v[0] > 0
    a, b = dn(1 / v[1]), up(1 / v[0]); s0, s1 = imul(a, b, a, b); c, d = imul(-v[3], -v[2], s0, s1)
    return (a, b, c, d)
@njit(cache=False)
def mn(u, v):
    """min of two Lipschitz functions of t: its a.e. derivative is the derivative of one of them."""
    if u[1] < v[0]: return u
    if v[1] < u[0]: return v
    return (min(u[0], v[0]), min(u[1], v[1]), min(u[2], v[2]), max(u[3], v[3]))
@njit(cache=False)
def exp_pt(x):
    """Enclosure (lo, hi) of exp(x) for a float x <= 0, from +, *, / only (no library exp).
    x < -40: 0 < exp(x) < exp(-40) < 2^-57.   -2^-60 < x <= 0: 1 + x <= exp(x) <= 1.
    Otherwise r = x/64 (exact), |r| <= 0.625, exp(r) = 1 + r/1 (1 + r/2 (... (1 + r/18 th))) with th in [0, 1]
    (Taylor with Lagrange remainder r^18/18! exp(xi), xi in [r, 0]), evaluated in intervals; then 6 squarings."""
    assert x <= 0.0
    if x < -40.0: return 0.0, 2.0 ** -57
    if x > -2.0 ** -60: return dn(1.0), 1.0
    r = x / 64.0
    lo, hi = 0.0, 1.0
    for k in range(18, 0, -1):
        q0, q1 = dn(r / k), min(up(r / k), 0.0)
        lo, hi = imul(q0, q1, lo, hi)
        lo, hi = dn(1.0 + lo), up(1.0 + hi)
    assert lo > 0.0
    for _ in range(6): lo, hi = dn(lo * lo), up(hi * hi)
    return lo, hi
@njit(cache=False)
def iexp(a, b): return exp_pt(a)[0], exp_pt(b)[1]                 # exp is increasing

# ---- the model: exact parameters (decimal strings), enclosed in intervals ----------------------------------------
m_ = iv.mpf
iv.prec = 200                                                      # parameters (logs) at 200 bits, then widened
def con(x): return (float(np.nextafter(float(x.a), -INF)), float(np.nextafter(float(x.b), INF)), 0.0, 0.0)
one = m_(1)
n = 5                                                              # e a b1 b2 c
E_, A_, B1, B2, C_ = range(5)
NAME = ["e", "a", "b1", "b2", "c"]
TAIL = [None, "u", "u", "p", "v"]                                   # only used to derive the sign pattern
HEAD = ["u", "v", "p", "v", "s"]
JUN = ["u", "p", "v"]
INS = {v: [i for i in range(n) if HEAD[i] == v] for v in JUN}
OUTS = {v: [i for i in range(n) if TAIL[i] == v] for v in JUN}
BA = m_('0.02')
S_ = dict(KAPPA=['5', '2.3', '3', '16', '1.05'], RHO=['2', '1.03', '1.6', '1.45', '1.15'],
          V=['0.5', '600', '0.007', '0.2', '12'], W=['0.15', '0.022', '0.24', '0.6', '0.058'])
P_ = {k: [m_(s) for s in v] for k, v in S_.items()}
P_["FE"] = [one, BA, 1 - BA, 1 - BA, one]
P_["CAP"] = [P_["KAPPA"][i] * P_["FE"][i] for i in range(n)]
P_["G"] = [P_["RHO"][i] * P_["CAP"][i] for i in range(n)]
P_["XB"] = [-iv.log(1 - 1 / P_["RHO"][i]) / P_["V"][i] + P_["CAP"][i] / P_["W"][i] for i in range(n)]
G, V, W, XB, FE = (tuple(con(x) for x in P_[k]) for k in ("G", "V", "W", "XB", "FE"))
GV = tuple(mul(G[i], V[i]) for i in range(n))
BETA_A, BETA_B1 = con(BA), con(1 - BA)                              # splits at u: beta_b1 = 1 - beta_a
ONE = con(one)                                                      # demand 1 on the entry

@njit(cache=False)
def phi(i, x):                                                     # G (1 - exp(-V x)),  derivative G V exp(-V x) x'
    a, b = imul(-V[i][1], -V[i][0], x[0], x[1]); el, eh = iexp(a, b)
    v0, v1 = imul(G[i][0], G[i][1], dn(1 - eh), up(1 - el))
    g0, g1 = imul(GV[i][0], GV[i][1], el, eh); d0, d1 = imul(g0, g1, x[2], x[3])
    return (v0, v1, d0, d1)
@njit(cache=False)
def sup(i, x): return mul(W[i], sub(XB[i], x))                     # W (XB - x)
@njit(cache=False)
def dual(X, j): return (X[j, 0], X[j, 1], X[j, 2], X[j, 3])
@njit(cache=False)
def out_merge(p, D, m):                                            # out = phi_i min(1, m/D) = phi_i y / D
    assert D[0] > 0 and m[0] >= 0 and p[0] >= 0
    return mul(p, mn(ONE, mul(m, inv(D))))
@njit(cache=False)
def Fi(i, PH, SU):
    """Enclosure of F_i = in_i - out_i (and of its time derivative); PH[j], SU[j] = duals of phi_j(x_j), s_j(x_j).
    The model:
       y_u = min(phi_e, s_a/beta_a, s_b1/beta_b1),  y_p = min(phi_b1, s_b2),  y_v = min(phi_a + phi_b2, s_c),
       F_e = min(d, s_e) - phi_e y_u/phi_e,   F_a = beta_a y_u - phi_a y_v/(phi_a + phi_b2),
       F_b1 = beta_b1 y_u - phi_b1 y_p/phi_b1,   F_b2 = y_p - phi_b2 y_v/(phi_a + phi_b2),   F_c = y_v - phi_c."""
    if i == E_ or i == A_ or i == B1:
        mu = mn(mul(dual(SU, A_), inv(BETA_A)), mul(dual(SU, B1), inv(BETA_B1)))
        pe = dual(PH, E_)
        if i == E_: return sub(mn(ONE, dual(SU, E_)), out_merge(pe, pe, mu))
        yu = mn(pe, mu)
        if i == A_: return sub(mul(BETA_A, yu), out_merge(dual(PH, A_), add(dual(PH, A_), dual(PH, B2)), dual(SU, C_)))
        return sub(mul(BETA_B1, yu), out_merge(dual(PH, B1), dual(PH, B1), dual(SU, B2)))
    if i == B2:
        yp = mn(dual(PH, B1), dual(SU, B2))
        return sub(yp, out_merge(dual(PH, B2), add(dual(PH, B2), dual(PH, A_)), dual(SU, C_)))
    return sub(mn(add(dual(PH, A_), dual(PH, B2)), dual(SU, C_)), dual(PH, C_))   # sink link: out = phi

# sign of dF_i/dx_j, j != i (Lemma 1 of CERT1.md): +1 nondecreasing, -1 nonincreasing, 0 no dependence
SGL = [[0] * n for _ in range(n)]
for i in range(n):
    plus = (INS[TAIL[i]] if TAIL[i] else []) + ([j for j in INS[HEAD[i]] + OUTS[HEAD[i]]] if HEAD[i] in INS else [])
    minus = [l for l in OUTS[TAIL[i]] if l != i] if TAIL[i] else []
    plus = [j for j in plus if j != i]
    assert not set(plus) & set(minus) and i not in minus          # the sign pattern is well defined
    for j in plus: SGL[i][j] = 1
    for j in minus: SGL[i][j] = -1
assert SGL == [[0, 1, 1, 0, 0],       # e : a, b1 leave its head u
               [1, 0, -1, 1, 1],      # a : e enters its tail; b1 sibling; b2 enters, c leaves its head v
               [1, -1, 0, 1, 0],      # b1: e enters its tail; a sibling; b2 leaves its head p
               [0, 1, 1, 0, 1],       # b2: b1 enters its tail; a enters, c leaves its head v
               [0, 1, 0, 1, 0]]       # c : a, b2 enter its tail v                    (the table of CERT1.md)
SG = np.array(SGL)

# ---- hypotheses of the model and the location of x^e -------------------------------------------------------------
def pts(x): return np.array([[v, v, 0.0, 0.0] for v in x])
fl = lambda x: float(x.a)                                          # a float near an interval (choices only, not used in the proof)
XE_F = [-math.log(1 - fl(P_["FE"][i]) / fl(P_["G"][i])) / fl(P_["V"][i]) for i in range(n)]
XE_LO = np.array([x * (1 - 1e-9) for x in XE_F]); XE_UP = np.array([x * (1 + 1e-9) for x in XE_F])
XBLO = np.array([XB[i][0] for i in range(n)])
for i in range(n):
    assert G[i][0] > 0 and V[i][0] > 0 and W[i][0] > 0             # phi increasing, s decreasing, Lipschitz
    xc = fl(P_["XB"][i]) - fl(P_["CAP"][i]) / fl(P_["W"][i])        # near the critical density
    p1 = lambda x: (x, x, 0.0, 0.0)
    assert FE[i][1] < min(phi(i, p1(xc))[0], sup(i, p1(xc))[0]), i  # strict feasibility: f^e < min(phi, s)(xc)
    assert phi(i, p1(XE_LO[i]))[1] < FE[i][0] and FE[i][1] < phi(i, p1(XE_UP[i]))[0]   # x^e_i in (XE_LO, XE_UP)
    assert 0 < XE_LO[i] and XE_UP[i] < xc                           # ... and it is the free-flow equilibrium
assert BETA_A[0] > 0 and BETA_B1[0] > 0

# ---- the tube ----------------------------------------------------------------------------------------------------
SEC, TH = B1, 37.0                                                  # section {x_b1 = TH}, crossed upwards
OTH = [j for j in range(n) if j != SEC]
LO0 = [18.2627, 0.64482125, TH, 0.37201593, 0.16973902]                # the box B in the section, order e a b1 b2 c
HI0 = [18.4027, 0.64782125, TH, 0.38201593, 0.16974102]
MA, MB = 24, 24                                                       # B is cut into MA x MB sub-boxes (coordinates a, b2)
TOL, HMAX, HWIN, ZONE = 5e-6, 0.03, 2e-4, 0.01                      # widening rate, largest step, step near the return
DELTA = 8.0                                                         # asserted sup-distance to x^e

@njit(cache=False)
def path(x, a, q, h):
    """Dual of x + a t + q t^2/2 on [0, h]."""
    l, u = imul(q, q, 0.0, h); d0, d1 = min(a, dn(a + l)), max(a, up(a + u))
    return (dn(x + min(0.0, dn(h * d0))), up(x + max(0.0, up(h * d1))), d0, d1)

@njit(cache=False)
def enclose(lo, hi, A, B, Q, P, h, Lo, Hi, RU, RL):
    """Duals Lo, Hi of the face paths on [0, h]; RU[i], RL[i] = duals of F_i at the corners c^{i,+}, c^{i,-}."""
    PL = np.empty((n, 4)); PU = np.empty((n, 4)); SL = np.empty((n, 4)); SU = np.empty((n, 4))
    PX = np.empty((n, 4)); SX = np.empty((n, 4))
    for j in range(n):
        Lo[j] = path(lo[j], B[j], P[j], h); Hi[j] = path(hi[j], A[j], Q[j], h)
        PL[j] = phi(j, dual(Lo, j)); PU[j] = phi(j, dual(Hi, j)); SL[j] = sup(j, dual(Lo, j)); SU[j] = sup(j, dual(Hi, j))
    for i in range(n):
        for j in range(n):
            if j == i or SG[i, j] >= 0: PX[j] = PU[j]; SX[j] = SU[j]
            else: PX[j] = PL[j]; SX[j] = SL[j]
        RU[i] = Fi(i, PX, SX)
        for j in range(n):
            if j == i or SG[i, j] >= 0: PX[j] = PL[j]; SX[j] = SL[j]
            else: PX[j] = PU[j]; SX[j] = SU[j]
        RL[i] = Fi(i, PX, SX)

@njit(cache=False)
def segment(lo, hi, h, tol):
    """One verified segment of length <= h.  Returns (h used, new lo, new hi, hull lo, hull hi, rate)."""
    z = np.zeros(n); Lo = np.empty((n, 4)); Hi = np.empty((n, 4)); R = np.empty((n, 4)); S = np.empty((n, 4))
    R0 = np.empty((n, 4)); S0 = np.empty((n, 4))
    enclose(lo, hi, z, z, z, z, 0.0, Lo, Hi, R, S)
    A = R[:, 1].copy(); B = S[:, 0].copy()                          # (N) holds at t = 0
    for j in range(n):                                              # keep a collapsing box (link c at its saturated
        if hi[j] - lo[j] < 1e-9: A[j] += 1e-9; B[j] -= 1e-9         # state) from rounding to an empty one: (N) allows it
    enclose(lo, hi, A, B, z, z, 0.0, Lo, Hi, R0, S0)
    Q = np.empty(n); P = np.empty(n); rate = 0.0
    while True:
        assert h > 1e-10                                            # step size underflow
        for i in range(n): Q[i] = up(R0[i, 3]); P[i] = dn(S0[i, 2])
        ok = False
        for _ in range(6):
            enclose(lo, hi, A, B, Q, P, h, Lo, Hi, R, S)
            ok = True
            for i in range(n):
                if R[i, 3] > Q[i]: Q[i] = R[i, 3] + 1e-3 * abs(R[i, 3] - Q[i]) + 1e-13; ok = False
                if S[i, 2] < P[i]: P[i] = S[i, 2] - 1e-3 * abs(S[i, 2] - P[i]) - 1e-13; ok = False
            if ok: break
        # if ok: on [0, h], d/dt F_i(corner(t)) <= Q_i a.e. and F_i(corner(0)) <= A_i, hence (N) for the upper
        # faces, and the same with >=, P, B for the lower faces
        rate = 0.0
        for i in range(n): rate = max(rate, h * (Q[i] - R[i, 2]) / 2, h * (S[i, 3] - P[i]) / 2)
        for j in range(n):                                          # the box stays non-empty: hi - lo >= 0 on [0, h],
            b = dn(A[j] - B[j]); m1 = dn(b + dn(dn(Q[j] - P[j]) * (h / 2)))   # hi - lo = w + t (b + c t/2), t in [0, h]
            w = 0.0 if hi[j] == lo[j] else dn(hi[j] - lo[j]); mm = min(0.0, b, m1)   # exact zeros are not widened
            if mm < 0.0 and dn(w + dn(h * mm)) < 0.0: ok = False
        if ok and rate <= tol: break
        h /= 2
    nlo = np.empty(n); nhi = np.empty(n)
    for j in range(n):
        assert 0 < Lo[j, 0] and Hi[j, 1] < XBLO[j]                  # inside the state space
        nhi[j] = up(hi[j] + up(h * up(A[j] + up(Q[j] * (h / 2)))))  # >= hi + h (A + Q h/2), the end of the face path
        nlo[j] = dn(lo[j] + dn(h * dn(B[j] + dn(P[j] * (h / 2)))))
    return h, nlo, nhi, Lo[:, 0].copy(), Hi[:, 1].copy(), rate

@njit(cache=False)
def tube(LO, HI, tol, hmax, hwin, zone, delta):
    """Verified tube from the box [LO, HI] in {x_SEC = TH} to the return window.
    Returns (window hull lo, hi, T1, T2, dist, steps, largest widths, sampled box centres)."""
    lo, hi, t, h, steps = LO.copy(), HI.copy(), 0.0, 1e-3, 0
    assert lo[SEC] == TH and hi[SEC] == TH
    for j in range(n): assert lo[j] <= hi[j]
    dist, armed, T1 = INF, False, 0.0
    wl = np.full(n, INF); wh = np.full(n, -INF); wmax = np.zeros(n); samp = np.empty((400, n)); ns = 0
    while True:
        if hi[SEC] < TH:                                            # all solutions have x_SEC < TH at time t
            armed, T1 = True, t; wl[:] = INF; wh[:] = -INF
        if armed and lo[SEC] > TH: break                            # all solutions now have x_SEC > TH
        if steps % 200 == 0 and ns < 400: samp[ns] = (lo + hi) / 2; ns += 1
        h, lo, hi, hl, hh, rate = segment(lo, hi, min(h, hwin if armed and TH - hi[SEC] < zone else hmax), tol)
        t += h; steps += 1
        d = -INF
        for i in range(n):
            if armed: wl[i] = min(wl[i], hl[i]); wh[i] = max(wh[i], hh[i])
            d = max(d, hl[i] - XE_UP[i], XE_LO[i] - hh[i])          # sup-distance of the segment hull to x^e
            wmax[i] = max(wmax[i], hh[i] - hl[i])
        assert d > delta
        dist = min(dist, d)
        h *= min(1.5, 0.9 * (tol / rate) ** 0.5) if rate > 0 else 1.5
    return wl, wh, T1, t, dist, steps, wmax, samp[:ns]

def phisup(X): return (np.array([phi(j, tuple(X[j])) for j in range(n)]), np.array([sup(j, tuple(X[j])) for j in range(n)]))
def Fpt(x):
    PH, SU = phisup(pts(x)); return [Fi(i, PH, SU) for i in range(n)]

def selfcheck(cex):
    """exp_pt against 60-digit mpmath; compiled code against the same code run by the Python interpreter (bitwise)."""
    rnd = random.Random(0); mp.dps = 60
    for k in range(4000):
        x = -rnd.uniform(0, 45) if k % 2 else -10 ** rnd.uniform(-20, 1.7)
        lo, hi = exp_pt(x); e = mp.exp(mp.mpf(x))
        assert mp.mpf(lo) < e < mp.mpf(hi) and (hi - lo <= 1e-12 * hi or hi <= 2.0 ** -57), x
        assert (lo, hi) == exp_pt.py_func(x)
    def py(f):                                                      # f with all callees uncompiled
        g = dict(f.py_func.__globals__)
        for k, v in list(g.items()):
            if hasattr(v, "py_func"): g[k] = v.py_func
        for k, v in list(g.items()):
            if hasattr(v, "__code__") and v.__module__ == __name__: g[k] = type(v)(v.__code__, g, k, v.__defaults__)
        return g[f.py_func.__name__]
    Fi_py, phi_py, sup_py = py(Fi), py(phi), py(sup)
    for k in range(300):
        c = [rnd.uniform(0.01, 0.99) * XBLO[i] for i in range(n)]; w = 10 ** rnd.uniform(-9, -2)
        X = np.array([[c[i] * (1 - w), c[i] * (1 + w) if k % 3 else c[i] * (1 - w), -rnd.random(), rnd.random()] for i in range(n)])
        PH, SU = phisup(X)
        for i in range(n):
            assert tuple(PH[i]) == phi_py(i, tuple(X[i])) and tuple(SU[i]) == sup_py(i, tuple(X[i])), (k, i)
            assert Fi(i, PH, SU) == Fi_py(i, PH, SU), (k, i)
        if cex:                                                     # the model: enclosure of F against cex1div.F
            f = cex.F(c); r = Fpt(c)
            for i in range(n): assert r[i][0] - 1e-11 <= f[i] <= r[i][1] + 1e-11 and r[i][1] - r[i][0] < 1e-11

def run(LO, HI, ma, mb, cex, check=True, verbose=True):
    """Tubes from the ma x mb sub-boxes of B = [LO, HI].  Returns the hull of all return windows."""
    ea = [LO[A_] + (HI[A_] - LO[A_]) * k / ma for k in range(ma)] + [HI[A_]]
    eb = [LO[B2] + (HI[B2] - LO[B2]) * k / mb for k in range(mb)] + [HI[B2]]
    assert all(x < y for x, y in zip(ea, ea[1:])) and all(x < y for x, y in zip(eb, eb[1:]))   # the sub-boxes cover B
    ul, uh, um = [INF] * n, [-INF] * n, [0.0] * n; dist, Ta, Tb, tot, t0 = INF, INF, -INF, 0, time.time()
    for ka in range(ma):
        for kb in range(mb):
            lo, hi = np.array(LO, dtype=float), np.array(HI, dtype=float)
            lo[A_], hi[A_], lo[B2], hi[B2] = ea[ka], ea[ka + 1], eb[kb], eb[kb + 1]
            wl, wh, T1, T2, d, steps, wmax, samp = tube(lo, hi, TOL, HMAX, HWIN, ZONE, DELTA)
            # every solution from the sub-box has x_SEC(T1) < TH < x_SEC(T2), so it crosses {x_SEC = TH} at some
            # time in (T1, T2); there its other coordinates lie in the window hull [wl, wh]
            if check:
                assert T1 > 0 and d > DELTA
                for j in OTH: assert LO[j] <= wl[j] and wh[j] <= HI[j], (ka, kb, j)
            if cex:
                for c in samp[::8]:
                    f = cex.F(list(c)); r = Fpt(c)
                    for i in range(n): assert r[i][0] - 1e-11 <= f[i] <= r[i][1] + 1e-11 and r[i][1] - r[i][0] < 1e-11
            ul = [min(a, b) for a, b in zip(ul, wl)]; uh = [max(a, b) for a, b in zip(uh, wh)]
            um = [max(a, b) for a, b in zip(um, wmax)]
            dist, Ta, Tb, tot = min(dist, d), min(Ta, T1), max(Tb, T2), tot + steps
        if verbose and (ka + 1) % max(1, ma // 10) == 0:
            print(f"  {(ka + 1) * mb}/{ma * mb} sub-boxes, {tot} segments, {time.time() - t0:.0f} s", flush=True)
    return ul, uh, um, dist, Ta, Tb, tot

if __name__ == "__main__":
    t0 = time.time()
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    try: import cex1div as cex
    except ImportError: cex = None; print("cex1div.py not found: cross-check skipped")
    selfcheck(cex)
    print(f"self-checks done ({time.time() - t0:.0f} s)", flush=True)
    if sys.argv[1:2] == ["try"]:                                    # exploration, no proof: try <ma> <mb> <5 centre> <5 half-widths>
        ma, mb = int(sys.argv[2]), int(sys.argv[3]); c = [float(v) for v in sys.argv[4:9]]; r = [float(v) for v in sys.argv[9:14]]
        LO0, HI0 = [c[i] - r[i] for i in range(n)], [c[i] + r[i] for i in range(n)]; LO0[SEC] = HI0[SEC] = TH
        MA, MB = ma, mb
    ul, uh, um, dist, Ta, Tb, tot = run(LO0, HI0, MA, MB, cex, check=sys.argv[1:2] != ["try"])
    print(f"{MA} x {MB} sub-boxes, {tot} segments; return times in [{Ta:.4f}, {Tb:.4f}]")
    for j in OTH:
        print(f"  x_{NAME[j]}: hull of all return windows [{ul[j]:.9f}, {uh[j]:.9f}]  inside B [{LO0[j]:.9f}, {HI0[j]:.9f}]"
              f"  width ratio {(uh[j] - ul[j]) / (HI0[j] - LO0[j]):.3f}")
    print("largest box widths on the tubes: " + " ".join(f"{w:.1e}" for w in um))
    print(f"sup-distance to x^e >= {math.floor(dist * 1000) / 1000:.3f}")
    if sys.argv[1:2] == ["try"]: sys.exit("exploration only, nothing proved")
    for j in OTH: assert LO0[j] <= ul[j] and uh[j] <= HI0[j]
    assert dist > DELTA
    print(f"PASS  ({time.time() - t0:.0f} s)")
