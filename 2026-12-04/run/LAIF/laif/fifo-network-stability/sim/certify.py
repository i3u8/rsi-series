"""Computer-assisted proof: the free-flow equilibrium x^e of the continuous-time FIFO model on the butterfly DAG
(parameters of cex.py, taken as exact reals) is not globally attractive.  See CERT.md.

A time-indexed family of boxes box(t) = [lo(t), hi(t)], piecewise quadratic in t, is built from a box in the
section {x_e1 = TH} and verified segment by segment with outward-rounded interval arithmetic:
  (N)  F_i(x) <= hi_i'(t) on the face x_i = hi_i(t) of box(t), and F_i(x) >= lo_i'(t) on the face x_i = lo_i(t),
so no solution leaves the tube.  The tube ends in a window in which every solution crosses {x_e2 = TH} inside
the mirror image of the start box.  With the symmetry 1 <-> 2 the union of the tube and its mirror image is a
compact forward-invariant set, and it stays away from x^e.

Run: python certify.py        (1 core; prints PASS)
"""
import os, sys, time
from math import nextafter, inf
from fractions import Fraction as Fr
from mpmath import iv
from mpmath.libmp import mpi_exp, from_float, to_float

def dn(x): return nextafter(x, -inf)
def up(x): return nextafter(x, inf)

# ---- interval "duals" (a, b, da, db): value in [a, b] on a time segment, a.e. time derivative in [da, db] -----
def con(x): return (dn(float(x.a)), up(float(x.b)), 0.0, 0.0)    # mpmath interval -> constant, widened by 1 ulp
def imul(a, b, c, d):
    p = (a * c, a * d, b * c, b * d)
    return dn(min(p)), up(max(p))
def add(u, v): return (dn(u[0] + v[0]), up(u[1] + v[1]), dn(u[2] + v[2]), up(u[3] + v[3]))
def sub(u, v): return (dn(u[0] - v[1]), up(u[1] - v[0]), dn(u[2] - v[3]), up(u[3] - v[2]))
def mul(u, v):
    a, b = imul(u[0], u[1], v[0], v[1]); c, d = imul(u[2], u[3], v[0], v[1]); e, f = imul(u[0], u[1], v[2], v[3])
    return (a, b, dn(c + e), up(d + f))
def inv(v):                                                        # 1/v, v > 0;  (1/v)' = -v'/v^2
    assert v[0] > 0
    a, b = dn(1 / v[1]), up(1 / v[0]); s = imul(a, b, a, b); c, d = imul(-v[3], -v[2], s[0], s[1])
    return (a, b, c, d)
def mn(u, v):
    """min of two Lipschitz functions of t: its a.e. derivative is the derivative of one of them."""
    if u[1] < v[0]: return u
    if v[1] < u[0]: return v
    return (min(u[0], v[0]), min(u[1], v[1]), min(u[2], v[2]), max(u[3], v[3]))
def iexp(a, b):                                                    # enclosure of exp on [a, b]
    lo, hi = mpi_exp((from_float(a), from_float(b)), 53)
    return dn(to_float(lo)), up(to_float(hi))                      # widened: mpi_exp may miss by < 1 ulp

# ---- the model: exact parameters, enclosed in intervals --------------------------------------------------------
m_ = iv.mpf
iv.prec = 200                                                      # parameters (logs) at 200 bits, then widened
FA, KA, KC = m_('0.1'), m_('1.15'), m_('1.05')
ga = m_('1.13') * FA * KA; xba = -iv.log(1 - 1 / m_('1.13')) / 3 + KA; xbc = -iv.log(1 - KC / 3) + KC
one = m_(1)
n = 8                                                              # e1 e2 a1 b1 a2 b2 c1 c2
TAIL = [None, None, "u1", "u1", "u2", "u2", "v1", "v2"]
HEAD = ["u1", "u2", "v1", "v2", "v2", "v1", "s1", "s2"]
JUN = ["u1", "u2", "v1", "v2"]
INS = {v: [i for i in range(n) if HEAD[i] == v] for v in JUN}
OUTS = {v: [i for i in range(n) if TAIL[i] == v] for v in JUN}
P_ = dict(BETA=[one, one, FA, 1 - FA, FA, 1 - FA, one, one], G=[m_(6), m_(6), ga, m_(14), ga, m_(14), m_(3), m_(3)],
          V=[one, one, m_(3), one, m_(3), one, one, one], W=[one, one, FA, m_(2), FA, m_(2), one, one],
          XB=[m_(8), m_(8), xba, m_(8), xba, m_(8), xbc, xbc], FE=[one, one, FA, 1 - FA, FA, 1 - FA, one, one])
BETA, G, V, W, XB, FE = ([con(x) for x in P_[k]] for k in ("BETA", "G", "V", "W", "XB", "FE"))
GV = [mul(G[i], V[i]) for i in range(n)]
ONE = con(one); DEM = ONE                                          # demand 1 on both entries

def phi(i, x):                                                     # G (1 - exp(-V x)),  derivative G V exp(-V x) x'
    a, b = imul(-V[i][1], -V[i][0], x[0], x[1]); el, eh = iexp(a, b)
    val = imul(G[i][0], G[i][1], dn(1 - eh), up(1 - el))
    ge = imul(GV[i][0], GV[i][1], el, eh); der = imul(ge[0], ge[1], x[2], x[3])
    return (val[0], val[1], der[0], der[1])
def sup(i, x): return mul(W[i], sub(XB[i], x))                     # W (XB - x)
def Fi(i, X):
    """Enclosure of F_i = in_i - out_i (and of its time derivative) for X = list of duals."""
    v, u = TAIL[i], HEAD[i]
    if v is None: fin = mn(DEM, sup(i, X[i]))
    else:
        D = phi(INS[v][0], X[INS[v][0]])
        for k in INS[v][1:]: D = add(D, phi(k, X[k]))
        y = D
        for l in OUTS[v]: y = mn(y, mul(sup(l, X[l]), inv(BETA[l])))
        fin = mul(BETA[i], y)
    p = phi(i, X[i])
    if u not in INS: return sub(fin, p)                            # sink link: out = phi
    D = p; m = None
    for k in INS[u]:
        if k != i: D = add(D, phi(k, X[k]))
    for l in OUTS[u]:
        s = mul(sup(l, X[l]), inv(BETA[l])); m = s if m is None else mn(m, s)
    assert D[0] > 0 and m[0] >= 0 and p[0] >= 0
    return sub(fin, mul(p, mn(ONE, mul(m, inv(D)))))               # out = phi_i min(1, m/D) = phi_i y_u / D

# sign of dF_i/dx_j, j != i (Lemma 1 of CERT.md): +1 nondecreasing, -1 nonincreasing, 0 no dependence
SG = [[0] * n for _ in range(n)]
for i in range(n):
    plus = (INS[TAIL[i]] if TAIL[i] else []) + ([j for j in INS[HEAD[i]] + OUTS[HEAD[i]]] if HEAD[i] in INS else [])
    minus = [l for l in OUTS[TAIL[i]] if l != i] if TAIL[i] else []
    plus = [j for j in plus if j != i]
    assert not set(plus) & set(minus) and i not in minus          # the sign pattern is well defined
    for j in plus: SG[i][j] = 1
    for j in minus: SG[i][j] = -1

# ---- hypotheses of the model, the symmetry, and the location of x^e ---------------------------------------------
SIG = [1, 0, 4, 5, 2, 3, 7, 6]                                      # sigma: e1<->e2, a1<->a2, b1<->b2, c1<->c2
SJ = {"u1": "u2", "u2": "u1", "v1": "v2", "v2": "v1", "s1": "s2", "s2": "s1", None: None}
for i in range(n):
    assert TAIL[SIG[i]] == SJ[TAIL[i]] and HEAD[SIG[i]] == SJ[HEAD[i]]
    assert all(c[SIG[i]] == c[i] for c in (BETA, G, V, W, XB))     # F(sigma x) = sigma F(x)
    assert G[i][0] > 0 and V[i][0] > 0 and W[i][0] > 0 and BETA[i][0] > 0   # phi increasing, s decreasing, Lipschitz
pt = lambda x: (x, x, 0.0, 0.0)
for i, xc in enumerate([1.7, 1.7, 0.72, 2.0, 0.72, 2.0, 0.43, 0.43]):   # strict feasibility: f^e < min(phi, s)(xc)
    assert FE[i][1] < min(phi(i, pt(xc))[0], sup(i, pt(xc))[0]), i
XE_E_UP = 0.1824
assert phi(0, pt(XE_E_UP))[0] > 1 and G[0] == G[1] and V[0] == V[1]   # phi_e(x^e_e) = 1, so x^e_e1 = x^e_e2 < 0.1824

# ---- the tube ----------------------------------------------------------------------------------------------------
TH = 0.4                                                            # section {x_e1 = TH}
LO0 = [TH, 7.73477, 0.720880, 0.58300, 1.61050, 0.016740, 0.123700, 0.430770]   # start box in the section
HI0 = [TH, 7.73717, 0.720940, 0.58690, 1.61275, 0.016910, 0.124530, 0.430800]
TOL, HMAX = 2e-6, 0.02                                              # allowed widening rate, largest step

def corners(Lo, Hi):
    for i in range(n):
        yield i, [Hi[j] if (j == i or SG[i][j] >= 0) else Lo[j] for j in range(n)], \
                 [Lo[j] if (j == i or SG[i][j] >= 0) else Hi[j] for j in range(n)]

def path(x, a, q, h):
    """Dual of x + a t + q t^2/2 on [0, h]."""
    l, u = imul(q, q, 0.0, h); d0, d1 = min(a, dn(a + l)), max(a, up(a + u))
    return (dn(x + min(0.0, dn(h * d0))), up(x + max(0.0, up(h * d1))), d0, d1)

def enclose(lo, hi, A, B, Q, P, h):
    Lo = [path(lo[j], B[j], P[j], h) for j in range(n)]; Hi = [path(hi[j], A[j], Q[j], h) for j in range(n)]
    R = [(Fi(i, cu), Fi(i, cl)) for i, cu, cl in corners(Lo, Hi)]
    return Lo, Hi, R

def segment(lo, hi, h):
    """One verified segment of length <= h.  Returns (h used, new lo, new hi, hull lo, hull hi)."""
    z = [0.0] * n
    _, _, R = enclose(lo, hi, z, z, z, z, 0.0)
    A = [R[i][0][1] for i in range(n)]; B = [R[i][1][0] for i in range(n)]      # (N) holds at t = 0
    _, _, R0 = enclose(lo, hi, A, B, z, z, 0.0)
    while True:
        assert h > 1e-10, "step size underflow"
        Q = [up(R0[i][0][3]) for i in range(n)]; P = [dn(R0[i][1][2]) for i in range(n)]
        ok = False
        for _ in range(6):
            Lo, Hi, R = enclose(lo, hi, A, B, Q, P, h)
            if all(R[i][0][3] <= Q[i] and R[i][1][2] >= P[i] for i in range(n)): ok = True; break
            for i in range(n):
                if R[i][0][3] > Q[i]: Q[i] = R[i][0][3] + 1e-3 * abs(R[i][0][3] - Q[i]) + 1e-13
                if R[i][1][2] < P[i]: P[i] = R[i][1][2] - 1e-3 * abs(R[i][1][2] - P[i]) - 1e-13
        rate = max(max(h * (Q[i] - R[i][0][2]), h * (R[i][1][3] - P[i])) for i in range(n)) / 2
        if ok and rate <= TOL: break
        h /= 2
    # verified: on [0, h], d/dt F_i(corner(t)) <= Q_i a.e. and F_i(corner(0)) <= A_i, hence (N) for the upper
    # faces, and the same with >=, P, B for the lower faces
    H = Fr(h)
    for j in range(n):                                              # the box stays non-empty: hi - lo >= 0 on [0, h]
        w, b, c = Fr(hi[j]) - Fr(lo[j]), Fr(A[j]) - Fr(B[j]), Fr(Q[j]) - Fr(P[j])
        assert w >= 0 and w + H * (b + c * H / 2) >= 0 and (c <= 0 or b >= 0 or -b >= c * H or w - b * b / (2 * c) >= 0)
    assert all(0 < Lo[j][0] and Hi[j][1] < XB[j][0] for j in range(n))   # inside the state space
    nhi = [up(float(Fr(hi[j]) + H * (Fr(A[j]) + Fr(Q[j]) * H / 2))) for j in range(n)]
    nlo = [dn(float(Fr(lo[j]) + H * (Fr(B[j]) + Fr(P[j]) * H / 2))) for j in range(n)]
    return h, nlo, nhi, [Lo[j][0] for j in range(n)], [Hi[j][1] for j in range(n)], rate

if __name__ == "__main__":
    t0 = time.time()
    # self-check of the enclosure of F against the scalar code of cex.py
    def cross(lo, hi):
        mid = [(a + b) / 2 for a, b in zip(lo, hi)]; f = cex.F(mid)
        for i in range(n):
            r = Fi(i, [pt(v) for v in mid]); assert r[0] - 1e-12 <= f[i] <= r[1] + 1e-12 and r[1] - r[0] < 1e-12
    try:
        sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import cex
    except ImportError:
        cex = None; print("cex.py not found: cross-check skipped")
    lo, hi, t, h, steps = LO0[:], HI0[:], 0.0, 1e-3, 0
    assert lo[0] == hi[0] == TH and lo[1] > TH
    dist = inf
    while True:
        if lo[1] > TH: wl, wh, T1 = [inf] * n, [-inf] * n, t       # all solutions still have x_e2 > TH
        if hi[1] < TH: break                                        # all solutions now have x_e2 < TH
        if cex and steps % 200 == 0: cross(lo, hi)
        h, lo, hi, hl, hh, rate = segment(lo, hi, min(h, HMAX if lo[1] > TH + 0.05 else 0.002))
        t += h; steps += 1
        wl = [min(a, b) for a, b in zip(wl, hl)]; wh = [max(a, b) for a, b in zip(wh, hh)]
        assert max(hl[0], hl[1]) > 1.0                              # x^e is outside: x^e_e1 = x^e_e2 < 0.1824
        dist = min(dist, max(hl[0], hl[1]) - XE_E_UP)
        h *= min(1.5, 0.9 * (TOL / rate) ** 0.5) if rate > 0 else 1.5
        if steps % 2000 == 0:
            print(f"t={t:.3f} steps={steps} h={h:.2g} widths " + " ".join(f"{b - a:.1e}" for a, b in zip(lo, hi)), flush=True)
    # every solution crosses {x_e2 = TH} at some time in (T1, t); there its other coordinates lie in the hull
    print(f"window [{T1:.4f}, {t:.4f}], steps {steps}")
    for j in range(n):
        if j != 1:
            print(f"  coord {j}: window hull [{wl[j]:.7f}, {wh[j]:.7f}]  must be inside mirror start"
                  f" [{LO0[SIG[j]]:.7f}, {HI0[SIG[j]]:.7f}]")
    for j in range(n):
        if j != 1: assert LO0[SIG[j]] <= wl[j] and wh[j] <= HI0[SIG[j]], j
    print(f"sup-distance of the invariant set to x^e >= {dist:.3f};  half period in [{T1:.3f}, {t:.3f}]")
    print(f"PASS  ({time.time() - t0:.0f} s)")
