"""Checks of Theorem E of the README: the 1/T correction c_1 of the large-period limit, the critical curve
near m = m* (Figs. 3 and 5 of [1], the corner case, the system of Proposition 23 of [1]), the m = infinity
end of system (33) (Proposition 2) and the prefactor of the curve near the origin.
Convention as in proof_common: M[j, i] = to j, from i. Run time: a few seconds, one core."""
import numpy as np
from scipy.optimize import brentq
from proof_common import Lam

SIG2 = [0.5, 0.5]

def sys33(a1, b1, a2, b2, m):
    return [np.array([[a1 - m, 0.0], [m, b1]]), np.array([[b2, m], [0.0, a2 - m]])]

def sys37(a1, b1, a2, b2, m):
    return [np.array([[a1, m], [0.0, b1 - m]]), np.array([[b2 - m, 0.0], [m, a2]])]

def sys23(a, b, eps, m):
    return [np.array([[a - m, eps*m], [m, b - eps*m]]), np.array([[b - eps*m, m], [eps*m, a - m]])]

def perron(A):                       # dominant eigenvalue, right and left eigenvectors with u.v = 1, gap
    w, V = np.linalg.eig(A); k = np.argmax(w.real); v = V[:, k].real
    w2, U = np.linalg.eig(A.T); k2 = np.argmax(w2.real); u = U[:, k2].real
    v = v*np.sign(v.sum()); u = u*np.sign(u.sum())
    gap = w.real[k] - np.delete(w.real, k).max()
    return w.real[k], v, u/(u @ v), gap

def mu_c1(As, sig):                  # mu = sum sigma_k lambda_k, c_1 = log prod u_{k+1}.v_k (cyclic), min gap
    P = [perron(A) for A in As]; K = len(As)
    p = np.prod([P[(k + 1) % K][2] @ P[k][1] for k in range(K)])
    return sum(s*q[0] for s, q in zip(sig, P)), np.log(p), min(q[3] for q in P)

def Tc(make, m, lo, hi):             # zero of T -> Lambda(m, T) in [lo, hi]
    f = lambda T: Lam(make(m), SIG2, T)
    assert f(lo)*f(hi) < 0, (m, lo, hi, f(lo), f(hi))
    return brentq(f, lo, hi, xtol=1e-12, rtol=1e-13)

# ---------- Theorem F1: T (Lambda - mu) -> c_1, exponentially fast --------------------------------------------
rng = np.random.default_rng(7)
worst = 0.0; cnt = 0; pos = 0
for trial in range(60):
    n = int(rng.integers(2, 5)); K = int(rng.integers(2, 4))
    sig = rng.dirichlet(np.ones(K)*4)
    As = []
    for k in range(K):
        L = rng.uniform(0.3, 1.5, (n, n)); np.fill_diagonal(L, 0); L -= np.diag(L.sum(0))
        As.append(np.diag(rng.uniform(-1, 1, n)) + rng.uniform(0.3, 2)*L)      # irreducible seasons
    mu, c1, gap = mu_c1(As, sig)
    T = 60/(gap*sig.min())                                   # exp(-gap sigma_min T) = e^-60
    err = abs(T*(Lam(As, sig, T) - mu) - c1)
    worst = max(worst, err); cnt += 1; pos = pos + (c1 > 0)
print("F1 random irreducible: max |T(Lam - mu) - c_1| =", worst, "on", cnt, "systems;", pos, "with c_1 > 0")
assert worst < 1e-8

# exponential rate on one system: error at T, 2T
As = [np.array([[0.3, 0.4, 0.1], [0.2, -0.5, 0.3], [0.5, 0.1, -0.2]]), np.array([[-0.6, 0.2, 0.7], [0.3, 0.4, 0.1], [0.2, 0.6, -0.1]])]
mu, c1, gap = mu_c1(As, SIG2)
e = [abs(T*(Lam(As, SIG2, T) - mu) - c1) for T in (5, 10, 20)]
print("F1 decay of the error at T = 5, 10, 20:", e, "gap", gap)
assert e[0] > 10*e[1] > 100*e[2] > 0

# closed forms of c_1 for the reducible systems (33), (37) and Proposition 23
def g33(a1, b1, a2, b2, m): return m*m/((a1 - b1 - m)*(a2 - b2 - m))
def h33(a1, b1, a2, b2, m): return 1 + m*m/((m - (a1 - b1))*(a2 - b2 - m))
def g37(a1, b1, a2, b2, m): return m*m/((a1 - b1 + m)*(a2 - b2 + m))
for _ in range(200):
    a1, a2 = rng.uniform(0, 2, 2); d1, d2 = np.sort(rng.uniform(0.5, 3, 2)); b1, b2 = a1 - d1, a2 - d2
    m = rng.uniform(0.05, 0.95)*d1                           # regime m < a1 - b1
    mu, c1, gap = mu_c1(sys33(a1, b1, a2, b2, m), SIG2)
    assert abs(mu - ((a1 + a2)/2 - m)) < 1e-12 and abs(c1 - np.log(g33(a1, b1, a2, b2, m))) < 1e-9
    T = 50/gap; assert abs(T*(Lam(sys33(a1, b1, a2, b2, m), SIG2, T) - mu) - c1) < 1e-7
    m = d1 + rng.uniform(0.05, 0.95)*(d2 - d1)               # regime a1 - b1 < m < a2 - b2
    mu, c1, gap = mu_c1(sys33(a1, b1, a2, b2, m), SIG2)
    assert abs(mu - (a2 + b1 - m)/2) < 1e-12 and abs(c1 - np.log(h33(a1, b1, a2, b2, m))) < 1e-9
    T = 50/gap; assert abs(T*(Lam(sys33(a1, b1, a2, b2, m), SIG2, T) - mu) - c1) < 1e-7
    m = d2 + rng.uniform(0.05, 3)                            # regime m > a2 - b2
    mu, c1, gap = mu_c1(sys33(a1, b1, a2, b2, m), SIG2)
    assert abs(mu - (b1 + b2)/2) < 1e-12 and abs(c1 - np.log(m*m/((m - d1)*(m - d2)))) < 1e-9
    T = 50/gap; assert abs(T*(Lam(sys33(a1, b1, a2, b2, m), SIG2, T) - mu) - c1) < 1e-7
    m = rng.uniform(0.05, 4)                                 # system (37), all m
    mu, c1, gap = mu_c1(sys37(a1, b1, a2, b2, m), SIG2)
    assert abs(mu - (a1 + a2)/2) < 1e-12 and abs(c1 - np.log(g37(a1, b1, a2, b2, m))) < 1e-9
    T = 50/gap; assert abs(T*(Lam(sys37(a1, b1, a2, b2, m), SIG2, T) - mu) - c1) < 1e-7
    a, b, eps, m = rng.uniform(0.5, 3), rng.uniform(-2, 0), rng.uniform(0.05, 1), rng.uniform(0.1, 4)
    mu, c1, gap = mu_c1(sys23(a, b, eps, m), SIG2)           # Proposition 23, closed form of F6
    lam = ((a + b - (1 + eps)*m) + np.sqrt((a - b - (1 - eps)*m)**2 + 4*eps*m*m))/2
    z = lam - (a - m)
    assert (c1 > 0) == (min(eps*m, m) < z < max(eps*m, m))  # sign of c_1
    assert abs(mu - lam) < 1e-12 and abs(c1 - 2*np.log((1 + eps)*m*z/(eps*m*m + z*z))) < 1e-9
print("F1 closed forms for (33), (37), Prop. 23: ok")

# ---------- Corollary F2 / Propositions F3, F6: T_c (m - m*) -> C ---------------------------------------------
def check_mstar(name, make, mstar, side, etas=(1e-1, 1e-2, 1e-3, 1e-4), eps_d=1e-6):
    mu0, c10, _ = mu_c1(make(mstar), SIG2)
    assert abs(mu0) < 1e-12, mu0
    dmu = (mu_c1(make(mstar + eps_d), SIG2)[0] - mu_c1(make(mstar - eps_d), SIG2)[0])/(2*eps_d)
    C = -c10/dmu                                             # T_c (m - m*) -> C; C has the sign of `side`
    if side == 0: side = int(np.sign(C))
    assert C*side > 0, (name, C, side)
    out = []
    for eta in etas:
        m = mstar + side*eta
        mu, c1, _ = mu_c1(make(m), SIG2)
        Tref = -c1/mu                                        # refined law -c_1(m)/mu(m)
        T = Tc(make, m, Tref/2, 2*Tref)
        out.append((eta, T, T*(m - mstar)/C, T/Tref - 1))
        assert abs(T*(m - mstar)/C - 1) < 6*eta + 1e-6, (name, out[-1])
        if eta <= 1e-2: assert abs(T/Tref - 1) < 1e-8, (name, out[-1])
        # opposite side: no sign change of Lambda for large T
        mo = mstar - side*eta; s0 = np.sign(mu_c1(make(mo), SIG2)[0])
        assert all(np.sign(Lam(make(mo), SIG2, Tq)) == s0 for Tq in abs(C)/eta*np.array([0.3, 1, 3, 10]))
    print(name, "m* =", mstar, " C =", C, "\n   (eta, T_c, T_c*(m-m*)/C, T_c/(-c1/mu) - 1):", out)
    return C

fig5 = lambda m: sys33(1, -0.5, 1.5, -0.5, m)
C5 = check_mstar("Fig. 5 (33)", fig5, 1.25, +1)
assert abs(C5 - np.log(25/3)) < 1e-6
fig3 = lambda m: sys33(0.5, -1, 0.5, -1.5, m)
C3 = check_mstar("Fig. 3 (33)", fig3, 0.5, -1)
assert abs(C3 + np.log(6)) < 1e-6                            # T_c ~ log 6 / (m* - m)
mid = lambda m: sys33(1, -1, 4, -1, m)                       # m* = a2 + b1 = 3 in (a1 - b1, a2 - b2) = (2, 5)
Cm = check_mstar("(33), middle regime", mid, 3.0, +1)
assert abs(Cm - 2*np.log(5.5)) < 1e-6
for eps in (0.2, 0.35, 0.4):                                 # Fig. 6: a = 2, b = -1
    a, b = 2.0, -1.0; ms = a*b/(a*eps + b)
    C = check_mstar("Prop. 23, eps = %g" % eps, lambda m: sys23(a, b, eps, m), ms, 0, etas=(1e-1, 1e-2, 1e-3))
    tr = a + b - (1 + eps)*ms; z = ms - a                    # closed form of F6
    Ccl = 2*np.log((1 + eps)*ms*z/(eps*ms*ms + z*z))*tr/(a*eps + b)
    assert abs(C - Ccl) < 1e-5*abs(C), (C, Ccl)
    Cf = 2*(eps*a*a + b*b)/(a*eps + b)**2*np.log((1 + eps)*a*abs(b)/(b*b + eps*a*a))
    assert abs(C - Cf) < 1e-5*abs(C), (C, Cf)
# Fig. 5: no zero of Lambda(m*, .) and Lambda > 0 below the curve (grid check, supports uniqueness of T_c)
assert all(Lam(fig5(1.25), SIG2, T) > 0 for T in np.geomspace(1e-3, 1e5, 400))
T0 = Tc(fig5, 1.26, 100, 400)
assert all(Lam(fig5(1.26), SIG2, T) > 0 for T in np.geomspace(1e-3, T0*0.999, 300))
assert all(Lam(fig5(1.26), SIG2, T) < 0 for T in np.geomspace(T0*1.001, 1e5, 100))

# ---------- Proposition F4: corner m* = chi = a1 - b1 --------------------------------------------------------
a1, b1, a2, b2 = 1.0, -0.5, 2.0, -0.5; ms = 1.5              # chi = 3/2 = a1 - b1 < a2 - b2 = 5/2
corner = lambda m: sys33(a1, b1, a2, b2, m)
res = []
for T in (1e2, 1e3, 1e4, 1e5):
    t = T/2
    assert Lam(corner(ms), SIG2, T) > 0
    mc = brentq(lambda m: Lam(corner(m), SIG2, T), ms, ms + 8*np.log(t)/t, xtol=1e-15)
    x = t*(mc - ms); G = mc*mc/(a2 - b2 - mc)
    res.append((T, mc - ms, x/np.log(t), x - np.log(G*t/x)))
print("F4 corner: (T, m_c - m*, x/log t, x - log(G t/x)):", res)
assert all(abs(r[3]) < 1e-9 for r in res)                    # x e^x = G(m_c) t, x = W(G t): Lambert law
assert all(0.8 < r[2] < 1 for r in res)                      # x / log t -> 1 only logarithmically

# ---------- Proposition F5: prefactor near the origin, m_c ~ sqrt((a1-b1)(a2-b2)) e^{-chi T/2} --------------
for name, make, pars in (("Fig. 3 (33)", sys33, (0.5, -1, 0.5, -1.5)), ("Fig. 4 (37)", sys37, (0.5, -1, 0.5, -1.5))):
    a1, b1, a2, b2 = pars; chi = (a1 + a2)/2; pref = np.sqrt((a1 - b1)*(a2 - b2)); out = []
    for T in (40, 80, 160):
        f = lambda lm: Lam(make(a1, b1, a2, b2, np.exp(lm)), SIG2, T)
        lm = brentq(f, np.log(pref) - chi*T/2 - 1, np.log(pref) - chi*T/2 + 1, xtol=1e-13)
        out.append(np.exp(lm + chi*T/2))
    print("F5", name, "m_c e^{chi T/2} at T = 40, 80, 160:", out, " limit", pref)
    assert abs(out[1] - pref) < 1e-3 and abs(out[2] - pref) < 1e-6

# ---------- Proposition F7: m = infinity end of system (33), m T_c -> s* -------------------------------------
def c33(a1, b1, a2, b2, s):          # c(s) of Theorem E6 for system (33)
    th = np.tanh(s/4)/(s/2); return (b1 + b2)/2 + ((a1 + a2)/2 - (b1 + b2)/2)*th
worst = 0.0
for _ in range(100):
    a1, a2 = rng.uniform(0, 2, 2); b1, b2 = a1 - rng.uniform(0.5, 3), a2 - rng.uniform(0.5, 3)
    s = rng.uniform(0.2, 20); T = 1e-3
    worst = max(worst, abs(Lam(sys33(a1, b1, a2, b2, s/T), SIG2, T) - c33(a1, b1, a2, b2, s)))
print("F7: max |Lam(s/T, T) - c(s)| at T = 1e-3:", worst)
assert worst < 1e-2
y = brentq(lambda y: np.tanh(y)/y - 4/7, 0.1, 10); sstar = 4*y
assert abs(c33(1, -0.5, 1.5, -0.5, sstar)) < 1e-12
prod = [m*Tc(fig5, m, 0.5*sstar/m, 2*sstar/m) for m in (1e2, 1e3, 1e4)]
print("F7 Fig. 5: s* =", sstar, " m T_c(m) at m = 1e2, 1e3, 1e4:", prod)
assert abs(prod[1] - sstar) < 2e-2 and abs(prod[2] - sstar) < 2e-3
print("all asserts passed")
