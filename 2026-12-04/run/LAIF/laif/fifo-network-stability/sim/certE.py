"""Theorem 2 of ../PROOFS.md: junction-local Lyapunov certificate.
Prices p_k = P_v(r_k), v = head(k), r_k = demand_k / fe_k, P_v a step function: -a_v on r<1, c^v_0 on (1, h_(1)),
c^v_i after the i-th smallest heavy ratio h_l (l into v), h_l = demand_l(xi_l)/fe_l, supply_l(xi_l) = fe_l.
The linear system (E-i),(E-ii),(E-iii) in the levels is solved exactly as an LP (no sampling).
If feasible, L = sum_k int P(r_k) dx_k satisfies dL/dt <= 0; this is then spot-checked on random states (assert).
Run: python certE.py <nets> <seed> [poly]"""
import os, sys
os.environ["OMP_NUM_THREADS"] = "1"
import numpy as np
from scipy.optimize import linprog
from major import Net, randnet


def certificate(N):
    m = N.m; xi = N.xbar - N.fe / N.w; h = N.dem(xi) / N.fe
    nodes = sorted(set(N.head))
    into = {v: sorted(np.nonzero(N.head == v)[0], key=lambda k: h[k]) for v in nodes}
    outof = {v: np.nonzero(N.tail == v)[0] for v in nodes}
    idx = {k: i + 1 for v in nodes for i, k in enumerate(into[v])}          # level index just above h_k
    var = {}; 
    for v in nodes:
        var[("a", v)] = len(var)
        for i in range(len(into[v]) + 1): var[("c", v, i)] = len(var)
    nv = len(var); A = []; 
    def row(terms):                                                            # sum coef*var >= 1
        r = np.zeros(nv)
        for key, cf in terms: r[var[key]] += cf
        A.append(-r)
    for v in nodes:
        for i in range(len(into[v])): row([(("c", v, i + 1), 1), (("c", v, i), -1)])
        o = outof[v]
        if len(o) == 0: continue
        row([(("c", v, 0), 1)] + [(("c", N.head[l], idx[l] - 1), -N.beta[l]) for l in o])                  # (E-i)
        row([(("a", v), 1)] + [(("a", N.head[l]), -N.beta[l]) for l in o])                                 # (E-ii)
        for l in o:                                                                                         # (E-iii)
            row([(("c", N.head[l], idx[l]), N.beta[l]), (("c", v, len(into[v])), -1)] +
                [(("a", N.head[j]), -N.beta[j]) for j in o if j != l])
    A = np.array(A); A[np.abs(A) < 1e-15] = 0
    r = linprog(np.ones(nv), A_ub=A, b_ub=-np.ones(len(A)), bounds=[(1, None)] * nv, method="highs-ds")
    if r.status != 0: return None
    z = r.x
    # exact check: round the levels to rationals and verify every strict inequality in rational arithmetic,
    # with the coefficients taken exactly from the floating-point data
    from fractions import Fraction as Fr
    zq = [Fr(float(t)).limit_denominator(10 ** 9) for t in z]
    for row_ in A:
        assert sum(Fr(float(c)) * zq[j] for j, c in enumerate(row_) if c != 0) < 0, "certificate fails exactly"
    z = np.array([float(t) for t in zq])
    lev = {v: (z[var[("a", v)]], np.array([z[var[("c", v, i)]] for i in range(len(into[v]) + 1)]),
               np.array([h[k] for k in into[v]])) for v in nodes}
    return lev


def prices(N, lev, x):
    r = N.dem(x) / N.fe; p = np.zeros(N.m)
    for k in range(N.m):
        a, c, hs = lev[N.head[k]]
        p[k] = -a if r[k] < 1 else c[np.searchsorted(hs, r[k], side="right")]
    return p


def check(N, lev, rng, ns=4000):
    worst = -np.inf; m = N.m; xi = N.xbar - N.fe / N.w
    for s in range(ns):
        t = s % 4
        if t == 0: x = rng.uniform(0, 1, m) * N.xbar
        elif t == 1: x = np.where(rng.random(m) < 0.5, rng.uniform(0.9, 1, m), rng.uniform(0, 0.1, m)) * N.xbar
        elif t == 2: x = np.clip(np.where(rng.random(m) < 0.5, xi, N.xe) * rng.uniform(0.97, 1.03, m), 0, N.xbar)
        else: x = np.clip(np.where(rng.random(m) < 0.5, N.xcrit, N.xbar * rng.random(m)) * rng.uniform(0.9, 1.1, m), 0, N.xbar)
        F = N.F(x); p = prices(N, lev, x)
        worst = max(worst, (p @ F) / (np.abs(p) @ np.abs(F) + 1e-300))
    assert worst <= 1e-9, worst
    return worst


def polytree(rng):
    n = int(rng.integers(3, 8)); E = []
    for v in range(1, n):
        u = int(rng.integers(0, v)); E.append((u, v) if rng.random() < 0.6 else (v, u))
    hasin = {e[1] for e in E}; hasout = {e[0] for e in E}
    L = [(-1, v) for v in range(n) if v not in hasin or rng.random() < 0.2] + E + [(v, n + v) for v in range(n) if v not in hasout]
    return L


def build(L, rng):
    m = len(L); tail = np.array([l[0] for l in L]); head = np.array([l[1] for l in L]); beta = np.zeros(m)
    for u in set(tail[tail >= 0]):
        o = np.nonzero(tail == u)[0]; wts = np.exp(rng.uniform(-2, 0, len(o))); beta[o] = wts / wts.sum()
    g = np.exp(rng.uniform(-1, 3, m)); v = np.exp(rng.uniform(-1, 1.5, m)); w = np.exp(rng.uniform(-1, 1, m)); xbar = rng.uniform(2, 10, m)
    N0 = Net(tail, head, beta, g, v, w, xbar, 0.0)
    d = np.where(tail < 0, rng.uniform(0.2, 1.0, m), 0.0)
    Bm = np.zeros((m, m))
    for l in range(m):
        if tail[l] >= 0: Bm[l, head == tail[l]] = beta[l]
    fe = np.linalg.solve(np.eye(m) - Bm, d)
    d *= rng.uniform(0.5, 0.99) * (N0.cap / np.maximum(fe, 1e-12)).min()
    return Net(tail, head, beta, g, v, w, xbar, d)


if __name__ == "__main__":
    nets, seed = int(sys.argv[1]), int(sys.argv[2]); poly = len(sys.argv) > 3
    rng = np.random.default_rng(seed); ok = 0; worst = -np.inf
    for it in range(nets):
        N = build(polytree(rng), rng) if poly else randnet(rng)
        lev = certificate(N)
        if lev is not None:
            ok += 1; worst = max(worst, check(N, lev, rng))
    print(f"{'polytrees' if poly else 'random DAGs'}: {nets} networks, certificate found for {ok}, max normalised dL/dt on samples {worst:.2e}")
