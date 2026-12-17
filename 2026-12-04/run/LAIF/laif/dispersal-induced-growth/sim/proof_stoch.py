"""Checks of Theorem F of the README (Markov-switching environments, slow regime T -> infinity).
One core, about 20 s. Convention M[j, i] = to j, from i. Fixed seeds; all comparisons of Lambda^T with
gamma use the same sojourn sequence (common random numbers), so the tolerance is the bound of Theorem F,
not the Monte Carlo error; comparisons with closed forms use the Monte Carlo error of a long product."""
import sys, time
import numpy as np
from scipy.special import logsumexp
from proof_common import lexpm, reach, season_weights, NEG
t00 = time.time()

def m38(a, b, m):
    return [np.array([[a, 0, 0], [0, b - m, m], [0, m, b - m]]),
            np.array([[b - m, 0, m], [0, a, 0], [m, 0, b - m]]),
            np.array([[b - m, m, 0], [m, b - m, 0], [0, 0, a]])]
def m39(a, b, m):
    return [np.array([[a - m, 0, 0], [m, b, 0], [0, 0, b]]),
            np.array([[b, 0, m], [0, b, 0], [0, 0, a - m]]),
            np.array([[b, 0, 0], [0, a - m, 0], [0, m, b]])]

def stationary(Q):                    # Q[k, k'] = rate k -> k', zero diagonal; returns pi (time), nu (jump chain), q
    q = Q.sum(1); G = Q - np.diag(q); K = len(Q)
    pi = np.linalg.lstsq(np.vstack([G.T, np.ones(K)]), np.r_[np.zeros(K), 1.0], rcond=None)[0]
    nu = pi*q/(pi*q).sum()
    return pi, nu, q

def path(Q, N, rng):                  # jump chain k_1..k_N and sojourns tau_1..tau_N of the unslowed chain
    q = Q.sum(1); P = Q/q[:, None]; K = len(Q); ks = np.empty(N, int); k = rng.integers(K)
    cum = P.cumsum(1); u = rng.random(N)
    for l in range(N):
        ks[l] = k; k = min(int(np.searchsorted(cum[k], u[l])), K - 1)
    return ks, rng.exponential(1.0, N)/q[ks]

def lam_T(As, ks, taus, T):           # (1/t) log |x(t)| at t = T S_N, x(0) = 1, exact exponential per sojourn
    x = np.zeros(len(As[0])); acc = 0.0
    for k, tau in zip(ks, taus):
        x = logsumexp(lexpm(As[k], T*tau) + x[None, :], axis=1)
        c = x.max(); acc += c; x = x - c          # normalize the vector each step
    return acc/(T*taus.sum())

def gamma_N(Ws, ks, taus):            # (1/S_N) max_{i,j} (tau_N W_{k_N} (x) ... (x) tau_1 W_{k_1})(j, i)
    y = np.zeros(len(Ws[0]))
    for k, tau in zip(ks, taus):
        y = (tau*Ws[k] + y[None, :]).max(axis=1)
    return y.max()/taus.sum()

def rand_system(rng, n, K, dens):     # random Metzler A_k = R_k + L_k, L_k with zero column sums, often reducible
    while True:
        As = []
        for _ in range(K):
            N_ = rng.uniform(0.2, 1.5, (n, n))*(rng.random((n, n)) < dens); np.fill_diagonal(N_, 0)
            As.append(np.diag(rng.uniform(-2, 2, n)) + N_ - np.diag(N_.sum(0)))
        Q = rng.uniform(0.5, 2, (K, K))*(rng.random((K, K)) < 0.8); np.fill_diagonal(Q, 0)
        if K == 1: return As, Q
        if reach(Q).all():
            pi, nu, q = stationary(Q)
            if reach(sum(p*A for p, A in zip(pi, As))).all():      # time average irreducible
                return As, Q

def structure(A, tol=1e-9):
    """lam = lambda_max, top classes, final top classes, F = nodes reachable from the final top classes,
    Tset = nodes from which a top class is reachable."""
    n = len(A); R = reach(A); cls = {}
    for l in range(n):
        C = tuple(np.where(R[l] & R[:, l])[0]); cls[C] = np.linalg.eigvals(A[np.ix_(C, C)]).real.max()
    lam = max(cls.values()); top = [C for C, v in cls.items() if v > lam - tol]
    final = [C for C in top if not any(D != C and R[D[0], C[0]] for D in top)]
    F = np.zeros(n, bool); Tset = np.zeros(n, bool)
    for C in final: F |= R[:, C[0]]
    for C in top: Tset |= R[C[0], :]
    gaps = sorted(cls.values()); mingap = min([y - x for x, y in zip(gaps, gaps[1:])], default=9.0)
    return lam, top, final, F, Tset, mingap

def h3(As, Q):                        # combinatorial form (a) + (b') of Hypothesis 3, the hypothesis
    st = [structure(A) for A in As]
    if any(len(s[2]) != 1 for s in st): return False
    return all((st[k][3] & st[kk][4]).any() for k in range(len(As)) for kk in range(len(As)) if Q[k, kk] > 0)

irred = lambda A: reach(A).all()

# ---- 1. Lemma F1: |log exp(sA)(j,i) - s w(j,i)| <= a0 + (n-1)(log(1+s) + log^-(s)) for all s > 0 -------------
rng = np.random.default_rng(11); worst = 0.0
for _ in range(40):
    As, Q = rand_system(rng, int(rng.integers(3, 5)), 1, 0.35)
    A = As[0]; n = len(A); W = season_weights(A); fin = np.isfinite(W)
    for s in [1e-6, 1e-3, 0.1, 1, 3, 30, 300, 3000]:
        L = lexpm(A, s)
        assert (np.isfinite(L) == fin).all()                       # same support
        e = np.abs(L[fin] - s*W[fin]).max() - (n - 1)*(np.log1p(s) + max(0.0, -np.log(s)))
        worst = max(worst, e)
assert worst < 6.0, worst
print(f"1 Lemma F1: sup over 40 reducible A, s in [1e-6, 3e3] of |log exp(sA) - s w| - (n-1)(log(1+s)+log^- s) = {worst:.2f}")

# ---- 2. Theorem F on random systems (most with reducible environments) --------------------------------------
rng = np.random.default_rng(2); Ts = [10.0, 100.0, 1000.0]; N = 1500; nred = 0; maxd = {T: 0.0 for T in Ts}
for trial in range(6):
    As, Q = rand_system(rng, 3 + trial % 2, 2 + trial % 2, 0.3)
    nred += sum(not irred(A) for A in As) > 0
    ks, taus = path(Q, N, rng); g = gamma_N([season_weights(A) for A in As], ks, taus)
    tbar = taus.mean()
    for T in Ts:
        d = abs(lam_T(As, ks, taus, T) - g); maxd[T] = max(maxd[T], d*tbar)   # in units of 1/(mean sojourn)
        assert d*tbar <= 6.0*(1 + np.log(T))/T, (trial, T, d)
assert nred >= 4 and maxd[1000.0] < 0.03 and maxd[1000.0] < maxd[100.0] < maxd[10.0]
print(f"2 Theorem G: {nred}/6 systems with a reducible environment; max |Lam^T - gamma|*taubar at T=10,100,1000:",
      " ".join(f"{maxd[T]:.4f}" for T in Ts), f"({time.time()-t00:.0f} s)")

# ---- 3. the hypothesis of Theorem F: Hypothesis 3 gives gamma = sum_k pi_k lambda_max(A_k) -----------------
rng = np.random.default_rng(3); nh = nh_red = nfail = nstrict = ndyn = 0
for trial in range(400):
    As, Q = rand_system(rng, 3 + trial % 2, 2 + trial % 2, 0.3); K = len(As)
    st = [structure(A) for A in As]; ok = h3(As, Q)
    ks, taus = path(Q, 1500, rng)
    g = gamma_N([season_weights(A) for A in As], ks, taus); top = sum(t*st[k][0] for k, t in zip(ks, taus))/taus.sum()
    assert g <= top + 1e-9                                         # gamma <= sum pi lambda_max always
    if ok:
        nh += 1; nh_red += any(not irred(A) for A in As)
        assert abs(g - top) < 1e-9, (trial, g, top)                # equality path by path
    else:
        nfail += 1; nstrict += g < top - 1e-6
    # dynamic form: the projected flow of A_k' started at v_k converges to v_k' iff supp(v_k) meets T_k'
    if all(len(s[2]) == 1 and s[5] > 0.25 for s in st) and ndyn < 60:
        ndyn += 1; vs = []
        for A, s in zip(As, st):
            ev, V = np.linalg.eig(A); v = V[:, ev.real.argmax()].real; v = v/v.sum()
            assert (v > -1e-9).all() and ((v > 1e-9) == s[3]).all()       # supp v_k = reach(C*_k)
            vs.append(np.clip(v, 0, None))
        for k in range(K):
            for kk in range(K):
                if k != kk:
                    with np.errstate(divide="ignore"):
                        th = logsumexp(lexpm(As[kk], 300.0) + np.log(vs[k])[None, :], axis=1)
                    th = np.exp(th - logsumexp(th))
                    conv = np.abs(th - vs[kk]).sum() < 1e-6
                    assert conv == bool((st[k][3] & st[kk][4]).any()), (trial, k, kk)
assert nh >= 40 and nh_red >= 15 and nstrict >= 20 and ndyn >= 30
print(f"3 Hypothesis 3 (combinatorial form) holds in {nh}/400 random systems ({nh_red} with a reducible environment):"
      f" gamma_N = sum tau lambda_max / S_N to 1e-9 in all; fails in {nfail}, gamma < sum pi lambda_max in {nstrict};"
      f" flow criterion checked on {ndyn} systems")
# irreducible environments are the special case of [2, Proposition 5]; a reducible Hypothesis-3 system at T = 1000:
rng = np.random.default_rng(31)
while True:
    As, Q = rand_system(rng, 3, 2, 0.3)
    if h3(As, Q) and all(not irred(A) for A in As): break
ks, taus = path(Q, 1500, rng); top = sum(t*structure(As[k])[0] for k, t in zip(ks, taus))/taus.sum()
d = abs(lam_T(As, ks, taus, 1000.0) - top)*taus.mean()
assert d < 0.03, d
print(f"  reducible Hypothesis-3 system, T = 1000: |Lam^T - sum tau lambda_max/S_N|*taubar = {d:.4f}")

# ---- 4. Theorem F (system 38): system (38) with random seasons ------------------------------------------------------
def p38(Q):                           # exact formula: gamma = b + (a - b) sum_k pi_k p_k
    pi, nu, q = stationary(Q); P = Q/q[:, None]; K = len(Q)
    Ph = (nu[None, :]*P.T)/nu[:, None]                             # reversed jump chain Ph[k, j] = nu_j P_jk / nu_k
    M = np.eye(K) + Ph*q[:, None]/(q[None, :] + q[:, None])
    p = np.linalg.solve(M, np.ones(K))
    return pi, p
a, b, m = 1.0, -0.8, 0.7; As = m38(a, b, m); Ws = [season_weights(A) for A in As]
for k in range(3):                    # season matrix of (38): a at (k,k), b on the other 2x2 block
    Wk = np.full((3, 3), NEG); o = [l for l in range(3) if l != k]; Wk[np.ix_(o, o)] = b; Wk[k, k] = a
    assert np.allclose(Ws[k], Wk)
rng = np.random.default_rng(4); N = 400000
Qs = {"uniform, q = 1": np.ones((3, 3)) - np.eye(3),
      "cyclic, q = 2.5": 2.5*np.roll(np.eye(3), 1, axis=1),
      "unequal rates": np.array([[0, 0.3, 1.2], [2.0, 0, 0.5], [0.4, 3.0, 0]])}
for name, Q in Qs.items():
    pi, p = p38(Q); gex = b + (a - b)*(pi*p).sum()
    if "unequal" not in name:
        assert np.allclose(p, 2/3) and abs(gex - (2*a + b)/3) < 1e-12
    assert not h3(As, Q) and irred(sum(x*A for x, A in zip(pi, As)))
    ks, taus = path(Q, N, rng); g = gamma_N(Ws, ks, taus)
    # independent recursion D_n = (tau_n - D_{n-1})^+ on the same path: deterministic identity
    D = 0.0; f = 0.0
    for t in taus[:20000]:
        D = max(0.0, t - D); f += D
    assert abs(gamma_N(Ws, ks[:20000], taus[:20000]) - (b + (a - b)*f/taus[:20000].sum())) < 1e-9
    assert abs(g - gex) < 6/np.sqrt(N), (name, g, gex)            # Monte Carlo: sd per sojourn < 1, 6 sigma
    assert gex < a - 0.3                                           # differs from sum pi lambda_max = a
    ks, taus = ks[:1200], taus[:1200]; gN = gamma_N(Ws, ks, taus); out = []
    for T in Ts:
        d = abs(lam_T(As, ks, taus, T) - gN)*taus.mean(); out.append(d)
        assert d <= 6.0*(1 + np.log(T))/T
    assert out[2] < 0.03 and out[2] < out[1] < out[0]
    print(f"4 (38), {name}: gamma exact {gex:.5f}, long product {g:.5f} (N = {N}), sum pi lambda_max = {a};"
          f" |Lam^T - gamma_N|*taubar at T=10,100,1000: " + " ".join(f"{x:.4f}" for x in out))
print(f"  ({time.time()-t00:.0f} s)")

# ---- 5. Environments of (39)/(41) ---------------------------------------------------------------------------
a, b = 1.0, -0.6; rng = np.random.default_rng(5)
for m in [0.5, 2.0]:
    As = m39(a, b, m); Ws = [season_weights(A) for A in As]; c = max(a - m, b)
    Qcyc = np.zeros((3, 3)); Qcyc[0, 2] = 1.0; Qcyc[2, 1] = 2.0; Qcyc[1, 0] = 0.7   # order 1, 3, 2 as in (41)
    Quni = np.ones((3, 3)) - np.eye(3)
    ks, taus = path(Qcyc, 1200, rng); g = gamma_N(Ws, ks, taus)
    assert abs(g - c) < 1e-9                                       # (41) with random season lengths: gamma = max(a-m, b)
    assert h3(As, Qcyc) == (m < a - b)
    d41 = abs(lam_T(As, ks, taus, 1000.0) - c)*taus.mean(); assert d41 < 0.03
    ks, taus = path(Quni, 200000, rng); g = gamma_N(Ws, ks, taus)
    if m < a - b:
        assert not h3(As, Quni) and b + 0.05 < g < c - 0.05        # random order: strictly between
    else:
        assert abs(g - b) < 1e-9
    print(f"5 (39)/(41) environments, m = {m}: cyclic order 1,3,2 gamma = max(a-m,b) = {c} exactly,"
          f" |Lam^1000 - gamma|*taubar = {d41:.4f}; uniform switching gamma = {g:.4f}")

# ---- 6. Theorem F (small m): m = exp(-kappa T) ------------------------------------------------------------------------
def dist(Lm):                         # d[l, i] = fewest edges from i to l in the graph of L
    n = len(Lm); d = np.where(Lm > 0, 1.0, np.inf); np.fill_diagonal(d, 0)
    for l in range(n):
        d = np.minimum(d, d[:, [l]] + d[[l], :])
    return d

def gamma_kappa(rs, ds, ks, taus, kappa):   # season matrix V(j,i) = max_l [tau r_l - kappa (d(i,l) + d(l,j))]
    y = np.zeros(len(rs[0]))
    for k, tau in zip(ks, taus):
        d = ds[k]
        J = d[None, :, :] + d[:, :, None]                        # [j, l, i]: d(i, l) + d(l, j)
        V = np.where(np.isfinite(J), tau*rs[k][None, :, None] - kappa*np.where(np.isfinite(J), J, 0), NEG).max(axis=1)
        y = (V + y[None, :]).max(axis=1)
    return y.max()/taus.sum()

rng = np.random.default_rng(6); out = {}; gs = []
for trial in range(3):
    kappa = 0.3
    while True:
        if trial == 0:
            Rs = [np.array(r, float) for r in ([1, -.8, -.8], [-.8, 1, -.8], [-.8, -.8, 1])]
            Ls = [A - np.diag(r) for A, r in zip(m38(1, -.8, 1.0), Rs)]; Q = np.ones((3, 3)) - np.eye(3)
        else:
            As, Q = rand_system(rng, 3, 2, 0.5)
            Ls = [A - np.diag(np.diag(A)) for A in As]; Ls = [L - np.diag(L.sum(0)) for L in Ls]
            Rs = [np.diag(A) - np.diag(L) for A, L in zip(As, Ls)]
        ds = [dist(L) for L in Ls]; ks, taus = path(Q, 800, rng)
        ginf, g, g0 = [gamma_kappa(Rs, ds, ks, taus, x) for x in (50.0, kappa, 0.0)]
        assert ginf - 1e-12 <= g <= g0 + 1e-12                      # nonincreasing in kappa
        if ginf + 0.03 < g < g0 - 0.03: break                       # keep systems where kappa = 0.3 matters
    gs.append((ginf, g, g0))
    for T in [30.0, 100.0, 300.0]:
        mm = np.exp(-kappa*T); assert mm <= 1/T
        d = abs(lam_T([np.diag(r) + mm*L for r, L in zip(Rs, Ls)], ks, taus, T) - g)*taus.mean()
        out[T] = max(out.get(T, 0.0), d)
        assert d <= 6.0*(1 + np.log(T))/T, (trial, T, d)
assert out[300.0] < 0.01 and out[300.0] < 0.5*out[100.0] < 0.25*out[30.0]
print("6 Theorem F (small m) (m = e^{-0.3 T}): max |Lam^T - gamma(kappa)|*taubar at T=30,100,300:",
      " ".join(f"{out[T]:.4f}" for T in [30.0, 100.0, 300.0]),
      "; (gamma(50), gamma(0.3), gamma(0)) per system:", " ".join("(%.3f, %.3f, %.3f)" % x for x in gs))
print(f"all asserts pass ({time.time()-t00:.0f} s)")
