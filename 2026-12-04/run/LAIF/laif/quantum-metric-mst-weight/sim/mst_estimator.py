"""Classical simulation of the quantum metric MST estimator (README.md, Theorem 1).

Quantum subroutines are replaced by their guarantees:
  * approximate counting      -> exact count times a random factor in [1-zeta, 1+zeta]
  * Grover search in traversal -> a uniformly random marked element (exact)
  * variable-time amplitude est. -> exact padded mean times a random factor in [1-zeta, 1+zeta]
Checks (asserts): structural lemmas 1-4 and the final error bound, on random and hard metrics.
Prints cost proxies (T_max, T_2, VTAE cost) next to the classical n-scale.
Run: .conda/bin/python -I sim/mst_estimator.py
"""
import math
import random

import numpy as np


# ---------- metrics ----------
def euclid(n, rng, dim=2):
    P = rng.random((n, dim))
    return np.sqrt(((P[:, None, :] - P[None, :, :]) ** 2).sum(-1))


def two_clusters(n, rng):
    P = rng.random((n, 2))
    P[n // 2:, 0] += 1e4
    return np.sqrt(((P[:, None, :] - P[None, :, :]) ** 2).sum(-1))


def line_geometric(n, rng):
    gaps = 1.5 ** rng.integers(0, 25, n - 1)  # aspect ratio ~1e4..1e5
    x = np.concatenate([[0.0], np.cumsum(gaps)])
    return np.abs(x[:, None] - x[None, :])


def hidden_far(n, rng, k=3, D=None):
    D = D or n * n
    x = np.zeros(n, bool)
    x[rng.choice(n, k, replace=False)] = True
    d = np.where(x[:, None] | x[None, :], float(D), 1.0)
    np.fill_diagonal(d, 0)
    return d


def tree_metric(n, rng):
    adj = [[] for _ in range(n)]
    for v in range(1, n):
        u = int(rng.integers(0, v))
        w = float(rng.exponential()) * (100 if rng.random() < 0.05 else 1)
        adj[u].append((v, w)); adj[v].append((u, w))
    d = np.zeros((n, n))
    for s in range(n):
        seen = {s: 0.0}; st = [s]
        while st:
            u = st.pop()
            for v, w in adj[u]:
                if v not in seen:
                    seen[v] = seen[u] + w; st.append(v)
        d[s] = [seen[v] for v in range(n)]
    return d


def one_two(n, rng, p=0.05):
    a = rng.random((n, n)) < p
    a = np.triu(a, 1); a = a | a.T
    d = np.where(a, 1.0, 2.0); np.fill_diagonal(d, 0)
    return d


def dense_clusters(n, rng):
    """many tight clusters (large balls, many twins) at mixed scales"""
    c = rng.random((max(2, n // 20), 2)) * 1000
    lab = rng.integers(0, len(c), n)
    P = c[lab] + rng.random((n, 2)) * 1e-3
    return np.sqrt(((P[:, None, :] - P[None, :, :]) ** 2).sum(-1))


GENS = dict(euclid=euclid, two_clusters=two_clusters, line_geometric=line_geometric,
            hidden_far=hidden_far, tree_metric=tree_metric, one_two=one_two,
            dense_clusters=dense_clusters)


# ---------- exact helpers ----------
def mst_weight(d):
    n = len(d); inT = np.zeros(n, bool); key = d[0].copy(); inT[0] = True; w = 0.0
    key[0] = np.inf
    for _ in range(n - 1):
        k = np.where(inT, np.inf, key); v = int(np.argmin(k)); w += k[v]; inT[v] = True
        key = np.minimum(key, d[v])
    return w


def components(d, t):
    n = len(d); lab = -np.ones(n, int); c = 0
    for s in range(n):
        if lab[s] >= 0:
            continue
        lab[s] = c; st = [s]
        while st:
            u = st.pop()
            for v in np.nonzero((d[u] <= t) & (lab < 0))[0]:
                lab[v] = c; st.append(v)
        c += 1
    return c, lab


def greedy_separated(d, delta, rng, subset=None):
    idx = list(range(len(d)) if subset is None else subset); rng.shuffle(idx); S = []
    for v in idx:
        if all(d[v, s] >= delta for s in S):
            S.append(v)
    return S


# ---------- the sampler's deterministic core (traversal) ----------
def traverse(d, p, t, eps, K, rng):
    """returns (R, E-mask, truncated). New rep: eps*t <= min_r d(q,r) <= (1+eps)*t."""
    R = [p]; mind = d[p].copy()
    while True:
        cand = np.nonzero((mind >= eps * t) & (mind <= (1 + eps) * t))[0]
        if len(cand) == 0:
            return R, mind < eps * t, False
        q = int(rng.choice(cand)); R.append(q); mind = np.minimum(mind, d[q])
        if len(R) > K:
            return R, None, True


def run(d, eps, rng, check=True):
    n = len(d); mst = mst_weight(d)
    Wt = d[0].max()                       # quantum max-finding: Wt in [Delta/2, Delta]
    I = math.ceil(math.log(2 * n / eps) / math.log1p(eps))
    zeta = eps / (5 * I)
    K = math.ceil(1 / zeta)
    G = mst * rng.uniform(0.5, 3.0)       # guess from the halving search: mst/2 < G <= 3 mst
    t0 = eps * Wt / n
    M = 0.0; bound = (2 * eps + 2 * eps ** 2) * mst
    cost_rows = []
    for i in range(I):
        t = t0 * (1 + eps) ** i
        if t > 2 * Wt:
            break
        c_t, lab_t = components(d, t)
        c_t1, lab_t1 = components(d, (1 + eps) * t)
        L = 1 + 2 * mst / (eps * t)
        f = np.zeros(n); trunc_comp = set(); T2 = 0.0; Tmax = 0.0
        deg = (d <= t).sum(1) - 1
        for p in range(n):
            R, E, tr = traverse(d, p, t, eps, K, rng)
            if check:
                assert all(d[a, b] >= eps * t for a in R for b in R if a != b)      # Lemma 2(ii)
                assert len({lab_t1[r] for r in R}) == 1                              # reps in one (1+eps)t-comp
            if tr:
                trunc_comp.add(lab_t1[p])
                f[p] = 0.0
                Tp_trav = math.sqrt(n) * sum(range(1, K + 2))
            else:
                if check:
                    Ct = lab_t == lab_t[p]; Ct1 = lab_t1 == lab_t1[p]
                    assert np.all(E[Ct]) and not np.any(E & ~Ct1)                    # Lemma 2(i) sandwich
                size = E.sum()
                est = max(1.0, size * (1 + zeta * rng.uniform(-1, 1)))             # approx counting
                f[p] = 1.0 / est
                Tp_trav = math.sqrt(n) * sum(range(1, len(R) + 1)) + math.sqrt(n / size) * len(R) / zeta
            # cost model: deg test sqrt(n/(deg+1)); traversal only if deg <= 8X (prob ~ min(1, 8X/..))
            Tdeg = math.sqrt(n / (deg[p] + 1))
            # Pr[pass] = Pr[X >= deg/8] = min(1, 8/(deg+1)) (X = 1/U)
            ppass = min(1.0, 8.0 / max(1, deg[p]))
            T2 += (Tdeg ** 2 + ppass * Tp_trav ** 2) / n
            Tmax = max(Tmax, Tdeg + Tp_trav)
        # Lemma 3: separated-set bound
        if check:
            for delta in (eps * t, eps * t / 2):
                S = greedy_separated(d, delta, rng)
                assert len(S) <= 1 + 2 * mst / delta + 1e-9
            assert (1.0 / (deg + 1)).sum() <= 1 + 4 * mst / (eps * t) + 1e-9         # Lemma 4(a)
            for a in (0, 1, 4, 16):
                assert (deg <= a).sum() <= (a + 1) * L + 1e-9                        # Lemma 4(b)
        loss_comp = len(trunc_comp)
        if check:
            assert loss_comp * (K + 1) <= L + 1e-9                                   # Lemma 2(iii)
            assert f.sum() <= c_t / (1 - zeta) + 1e-9
            assert f.sum() >= (c_t1 - loss_comp) / (1 + zeta) - 1e-9
        # padded VTAE emulation
        Lh = 1 + 4 * G / (eps * t); lam = min(1.0, Lh / n)
        mu_pad = (f.sum() / n + lam) / 2
        mu_hat = mu_pad * (1 + zeta * rng.uniform(-1, 1))
        c_hat = n * (2 * mu_hat - lam)
        err_i = zeta * (2 * c_t / (1 - zeta) + 2 * Lh) + L / (K + 1) + 3 * zeta * c_t
        M += eps * t * (c_hat - 1)
        bound += eps * t * err_i
        cost_rows.append((Tmax, math.sqrt(T2), (Tmax + math.sqrt(T2) / math.sqrt(mu_pad)) / zeta,
                          math.sqrt(T2 / mu_pad) / (math.sqrt(n) * (K * K / 2 + K / zeta))))
    if check:
        assert abs(M - mst) <= bound, (M, mst, bound)
    return mst, M, bound, cost_rows


def main():
    rng = np.random.default_rng(1)
    random.seed(1)
    eps = 0.25
    print(f"eps={eps}")
    for name, gen in GENS.items():
        for n in (40, 80):
            d = gen(n, rng)
            # triangle inequality check
            tri = (d[:, :, None] <= d[:, None, :] + d[None, :, :] + 1e-6 * (1 + d.max()))
            assert tri.all(), name
            mst, M, B, rows = run(d, eps, rng)
            Tm = max(r[0] for r in rows); T2 = max(r[1] for r in rows)
            print(f"{name:15s} n={n:3d} mst={mst:12.3f} M/mst={M / mst:.4f} bound/mst={B / mst:.3f} "
                  f"Tmax/sqrt(n)={Tm / math.sqrt(n):.3g} maxT2={T2:.3g}")
    # empirical accuracy with a smaller eps on two families (bound is loose; report error only)
    for name in ("euclid", "tree_metric", "dense_clusters"):
        d = GENS[name](120, rng)
        for e in (0.2, 0.1):
            mst, M, B, _ = run(d, e, rng, check=False)
            assert abs(M - mst) <= B
            print(f"{name:15s} n=120 eps={e} |M-mst|/mst={abs(M - mst) / mst:.4f} (proved bound {B / mst:.3f})")
    print("all asserts passed")


def scaling():
    """Lemma 5 check: T_2 / sqrt(mu_pad) <= C * sqrt(n) * (K^2/2 + K/zeta), C an absolute constant
    (T_max <= sqrt(n)(K^2/2 + K/zeta) holds by construction). Printed: max over levels of the ratio."""
    rng = np.random.default_rng(7)
    eps = 0.5
    for name in GENS:
        out = []
        for n in (50, 100, 200, 400):
            d = GENS[name](n, rng)
            _, _, _, rows = run(d, eps, rng, check=False)
            out.append(max(r[3] for r in rows))
        print(f"{name:15s} max-level T2/sqrt(mu_pad) / (sqrt(n)(K^2/2+K/zeta)), n=50..400: "
              + " ".join(f"{v:.3g}" for v in out))
        assert max(out) <= 12, name    # proved constant 11.7 (Lemma 5; cost model of the sim is smaller)
    print("scaling asserts passed")


if __name__ == "__main__":
    main()
    scaling()
