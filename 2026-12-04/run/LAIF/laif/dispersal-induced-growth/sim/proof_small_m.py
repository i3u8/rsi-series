"""Checks of Theorem D of the README: exponentially small dispersal m = exp(-kappa T) (the limit mu(V^kappa)),
the critical exponent kappa* (closed forms, two-patch formula) and of Proposition 2, the fast-migration scaling
m T = s. A season is (r, L): rates r and a Metzler L with L[j, i] = rate from i to j; A = diag(r) + m L.
Everything at small m runs in the log domain with log m as input, so m = exp(-2500) is no problem."""
import itertools
import numpy as np
from scipy.linalg import expm
from scipy.optimize import brentq
from proof_common import lmm, mp, cycle_mean, NEG

def lexpm_l(r, L, logm, s):          # log exp(s (diag(r) + m L)), m = exp(logm); as proof_common.lexpm, in logs
    n = len(r); m = np.exp(logm); d = r + m*L.diagonal(); c = max(0.0, -d.min())
    with np.errstate(divide="ignore"):
        LB = logm + np.log(np.where(np.eye(n, dtype=bool), 0.0, L))
        LB[np.diag_indices(n)] = np.log(d + c)
        I = np.log(np.eye(n))
    q = max(0, int(np.ceil(np.log2(max(s*np.exp(LB).sum(0).max(), 1e-300)))))
    s0 = s/2**q; E = I.copy(); term = I.copy()
    for k in range(1, 40):
        term = lmm(term, LB + np.log(s0)) - np.log(k); E = np.logaddexp(E, term)
    E = E - c*s0
    for _ in range(q):
        E = lmm(E, E)
    return E

def Lam_l(seasons, sig, T, logm, squarings=40):
    n = len(seasons[0][0])
    with np.errstate(divide="ignore"):
        P = np.log(np.eye(n))
    for (r, L), s in zip(seasons, sig):
        P = lmm(lexpm_l(r, L, logm, s*T), P)
    for _ in range(squarings):
        P = lmm(P, P)
    return P.max()/(2.0**squarings*T)

def dist(L):                         # d[j, i] = fewest jumps from i to j in the graph of L (inf if none)
    n = len(L); d = np.where(L > 0, 1.0, np.inf); d[np.diag_indices(n)] = 0
    for l in range(n):
        d = np.minimum(d, d[:, [l]] + d[[l], :])
    return d

def Vk(r, L, s, kappa):              # V[j, i] = max_l s r_l - kappa (d(i, l) + d(l, j))
    D = dist(L); D = D[:, :, None] + D[None, :, :]            # D[j, l, i] = d(i, l) + d(l, j)
    return np.where(np.isfinite(D), s*r[None, :, None] - kappa*np.where(np.isfinite(D), D, 0), NEG).max(axis=1)

def Vk_walks(r, L, s, kappa):        # same by enumeration of all walks with at most 2n jumps
    n = len(r); V = np.full((n, n), NEG)
    for i in range(n):
        states = {(i, r[i])}
        for J in range(2*n + 1):
            for (v, best) in states:
                V[v, i] = max(V[v, i], s*best - kappa*J)
            states = {(w, max(best, r[w])) for (v, best) in states for w in range(n) if w != v and L[w, v] > 0}
    return V

def mu_k(seasons, sig, kappa):
    V = None
    for (r, L), s in zip(seasons, sig):
        W = Vk(r, L, s, kappa); V = W if V is None else mp(W, V)
    return cycle_mean(V)

def kstar(seasons, sig):             # root of mu(V^kappa) = 0 (needs mu(0) > 0 > mu(inf))
    return brentq(lambda k: mu_k(seasons, sig, k), 0.0, 1e3, xtol=1e-14)

def mk(rs, edges):                   # seasons from rate vectors and lists of (from, to, rate) with 1-based patches
    out = []
    for r, es in zip(rs, edges):
        n = len(r); L = np.zeros((n, n))
        for (i, j, w) in es:
            L[j-1, i-1] += w; L[i-1, i-1] -= w
        out.append((np.array(r, float), L))
    return out
s37 = lambda a1, b1, a2, b2: mk([[a1, b1], [b2, a2]], [[(2, 1, 1)], [(1, 2, 1)]])   # to the favourable patch
s33 = lambda a1, b1, a2, b2: mk([[a1, b1], [b2, a2]], [[(1, 2, 1)], [(2, 1, 1)]])   # away from it
s38 = lambda a, b: mk([[a, b, b], [b, a, b], [b, b, a]],
                      [[(2, 3, 1), (3, 2, 1)], [(1, 3, 1), (3, 1, 1)], [(1, 2, 1), (2, 1, 1)]])
s39 = lambda a, b: mk([[a, b, b], [b, b, a], [b, a, b]], [[(1, 2, 1)], [(3, 1, 1)], [(2, 3, 1)]])
s41 = lambda a, b: mk([[a, b, b], [b, a, b], [b, b, a]], [[(1, 2, 1)], [(2, 3, 1)], [(3, 1, 1)]])
H2, S3 = [0.5, 0.5], [1/3]*3
rng = np.random.default_rng(7)

def rand_system():
    n, K = rng.integers(2, 5), rng.integers(2, 5); sig = rng.dirichlet(np.ones(K)*3); rs, es = [], []
    for _ in range(K):
        rs.append(rng.uniform(-2, 2, n))
        es.append([(i+1, j+1, np.exp(rng.uniform(-1.5, 1.5))) for i in range(n) for j in range(n)
                   if i != j and rng.random() < 0.4])
    return mk(rs, es), sig

# 0. log-domain code against the direct computation at moderate m, T
for _ in range(100):
    seasons, sig = rand_system(); m, T = np.exp(rng.uniform(-3, 1)), rng.uniform(0.2, 5); P = np.eye(len(seasons[0][0]))
    for (r, L), s in zip(seasons, sig):
        P = expm(s*T*(np.diag(r) + m*L)) @ P
    assert abs(Lam_l(seasons, sig, T, np.log(m)) - np.log(max(abs(np.linalg.eigvals(P))))/T) < 1e-9

# 1. Theorem D (scaling limit) on random systems (reducible graphs included), uniformly down to m = 1/T; V^kappa by two routes;
#    mu(V^kappa) convex and nonincreasing in kappa
errs = {1e3: 0.0, 1e4: 0.0}; nsys = 0
for _ in range(150):
    seasons, sig = rand_system(); nsys += 1
    for kappa in list(rng.uniform(0.0, 1.5, 2)) + [None]:
        for T in (1e3, 1e4):
            k = np.log(T)/T if kappa is None else max(kappa, np.log(T)/T)        # None: the edge m = 1/T
            e = abs(Lam_l(seasons, sig, T, -k*T) - mu_k(seasons, sig, k)); errs[T] = max(errs[T], e)
            assert e < 12*np.log(T)/T, (T, k, e)
    k = rng.uniform(0, 1.5)
    for (r, L), s in zip(seasons, sig):
        assert np.allclose(Vk(r, L, s, k), Vk_walks(r, L, s, k), rtol=0, atol=1e-12)
    g = np.array([mu_k(seasons, sig, x) for x in np.linspace(0, 3, 61)])
    assert np.all(np.diff(g) <= 1e-12) and np.all(g[:-2] + g[2:] - 2*g[1:-1] >= -1e-12)
    rbar = sum(s*r for (r, L), s in zip(seasons, sig)).max()
    assert abs(mu_k(seasons, sig, 1e6) - rbar) < 1e-9                          # kappa -> inf: best single patch
print(f"E1 {nsys} random systems: max |Lambda(e^-kT, T) - mu(V^k)| = {errs[1e3]:.2e} (T=1e3), {errs[1e4]:.2e} (T=1e4)")

# 2. closed forms of kappa*
for _ in range(300):
    a1, a2 = rng.uniform(0, 2, 2); b1, b2 = -rng.uniform(0, 3, 2)
    r1, r2, chi = (a1 + b2)/2, (b1 + a2)/2, (a1 + a2)/2
    for f in (s37, s33):
        k = rng.uniform(0, 2)
        assert abs(mu_k(f(a1, b1, a2, b2), H2, k) - max(r1, r2, chi - 2*k)) < 1e-12
        if max(r1, r2) < -1e-3: assert abs(kstar(f(a1, b1, a2, b2), H2) - chi/2) < 1e-9
    a, b, k = rng.uniform(0, 2), -rng.uniform(0, 2), rng.uniform(0, 1)
    assert abs(mu_k(s38(a, b), S3, k) - max((a + 2*b)/3, (a + b)/2 - 1.5*k)) < 1e-12
    assert abs(mu_k(s39(a, b), S3, k) - max((a + 2*b)/3, (a + b)/2 - 1.5*k)) < 1e-12
    assert abs(mu_k(s41(a, b), S3, k) - max((a + 2*b)/3, a - 3*k)) < 1e-12
assert abs(kstar(s37(.5, -1, .5, -1.5), H2) - 0.25) < 1e-12 and abs(kstar(s33(.5, -1, .5, -1.5), H2) - 0.25) < 1e-12
assert abs(kstar(s38(1, -.8), S3) - 1/15) < 1e-12 and abs(kstar(s39(1, -.6), S3) - 2/15) < 1e-12
assert abs(kstar(s41(1, -.6), S3) - 1/3) < 1e-12
print("E4 closed forms: (33), (37) kappa* = (a1+a2)/4; (38), (39) (a+b)/3; (41) a/3")

# two patches, two seasons, any rates, any migration graph
def kstar_2x2(rs, E, sig):           # E[k] = set of directed edges (i, j) of season k, patches 0, 1
    g = [sig[k]*max(rs[k]) for k in range(2)]; rho = [[sig[k]*rs[k][p] for p in range(2)] for k in range(2)]
    c = []
    if ((0, 1) in E[0] and (1, 0) in E[1]) or ((1, 0) in E[0] and (0, 1) in E[1]): c.append((g[0] + g[1])/2)
    for k in range(2):
        if len(E[k]) == 2:
            c += [(g[k] + rho[1-k][p])/2 for p in range(2)] + [g[k] + (rho[1-k][0] + rho[1-k][1])/2]
    return max(c) if c else NEG
cnt = 0
for _ in range(6000):
    sig = rng.dirichlet([3, 3]); rs = rng.uniform(-2, 2, (2, 2))
    E = [{e for e in ((0, 1), (1, 0)) if rng.random() < 0.6} for _ in range(2)]
    seasons = mk(rs, [[(i+1, j+1, np.exp(rng.uniform(-1, 1))) for (i, j) in E[k]] for k in range(2)])
    if max(sig @ rs) < -1e-3 and mu_k(seasons, sig, 0) > 1e-3:
        cnt += 1; assert abs(kstar(seasons, sig) - kstar_2x2(rs, E, sig)) < 1e-9, (rs, E, sig)
assert cnt > 100, cnt
print(f"E5 two patches, two seasons: closed form equals the root of mu on {cnt} random systems")

# 3. Theorem D: critical curve, -(1/T) log m_c(T) -> kappa*
def kc(seasons, sig, T):             # zero of kappa -> Lambda(e^{-kappa T}, T) between m = 1/T and kappa = 5
    f = lambda k: Lam_l(seasons, sig, T, -k*T)
    lo = np.log(T)/T; assert f(lo) > 0 > f(5.0)
    return brentq(f, lo, 5.0, xtol=1e-13)
for name, seasons, sig, ks in (("(37) Fig. 4", s37(.5, -1, .5, -1.5), H2, 0.25), ("(33) Fig. 3", s33(.5, -1, .5, -1.5), H2, 0.25),
                               ("(38) a=1 b=-.8", s38(1, -.8), S3, 1/15), ("(39) a=1 b=-.6", s39(1, -.6), S3, 2/15),
                               ("(41) a=1 b=-.6", s41(1, -.6), S3, 1/3)):
    Ts = (100, 300, 1000, 3000, 10000); v = [kc(seasons, sig, T) for T in Ts]; d = [abs(x - ks) for x in v]
    assert all(d[i+1] < d[i] for i in range(len(d)-1)) and d[-1] < 2.5e-3 and all(x < 6*np.log(T)/T for x, T in zip(d, Ts))
    print(f"E2 {name}: kappa* = {ks:.5f}; -log(m_c)/T at T = 100..1e4:", " ".join(f"{x:.5f}" for x in v))

# 4. Proposition 2: m = s/T, T -> 0
def c_of_s(seasons, sig, s):         # sum_k sig_k int_0^1 <r_k, exp(u sig_k s L_k) pi_k> du, pi = periodic law
    n = len(seasons[0][0]); P = np.eye(n)
    for (r, L), sg in zip(seasons, sig): P = expm(sg*s*L) @ P
    w, X = np.linalg.eig(P); o = np.argsort(-abs(w))
    if n > 1 and abs(w[o[1]]) > 1 - 1e-6: return None
    pi = X[:, o[0]].real; pi = pi/pi.sum(); x, wt = np.polynomial.legendre.leggauss(30); tot = 0.0
    for (r, L), sg in zip(seasons, sig):
        tot += sg*sum(wi/2*(r @ expm((xi + 1)/2*sg*s*L) @ pi) for xi, wi in zip(x, wt)); pi = expm(sg*s*L) @ pi
    return tot
c37 = lambda a1, b1, a2, b2, s: (a1 + a2)/2 - np.tanh(s/4)/(s/2)*((a1 + a2) - (b1 + b2))/2
worst = 0.0; used = 0
for _ in range(80):
    seasons, sig = rand_system(); s = np.exp(rng.uniform(-1, 2)); c = c_of_s(seasons, sig, s)
    if c is None: continue
    used += 1; e = [abs(Lam_l(seasons, sig, T, np.log(s/T)) - c) for T in (1e-2, 1e-3)]
    assert e[1] < 2e-2 and e[1] < e[0] + 1e-9, (s, e); worst = max(worst, e[1])
for _ in range(50):
    a1, a2 = rng.uniform(0, 2, 2); b1, b2 = -rng.uniform(0, 3, 2); s = np.exp(rng.uniform(-2, 3))
    assert abs(c_of_s(s37(a1, b1, a2, b2), H2, s) - c37(a1, b1, a2, b2, s)) < 1e-10
sstar = brentq(lambda s: c37(.5, -1, .5, -1.5, s), 1, 50)
prod = []
for m in (1e2, 1e3, 1e4):
    Tc = brentq(lambda T: Lam_l(s37(.5, -1, .5, -1.5), H2, T, np.log(m)), 1e-6, 5.0, xtol=1e-15); prod.append(m*Tc)
assert abs(prod[-1] - sstar) < 1e-2 and abs(prod[-1] - sstar) < abs(prod[0] - sstar)
print(f"E6 {used} random systems: max |Lambda(s/T, T) - c(s)| at T = 1e-3: {worst:.2e}; (37) Fig. 4: s* = {sstar:.5f},",
      "m T_c(m) at m = 1e2, 1e3, 1e4:", " ".join(f"{p:.5f}" for p in prod))
print("all asserts passed")
