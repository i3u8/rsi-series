"""Checks for the Omega(n^{3/2}) hard family (README.md, Theorem 1).

n = 2K. Men 0..K-1 are main men m_i, men K+s are default men d_s.
Women 0..K-1 are t_s, women K+j are f_j.
Input (sigma, p): sigma a permutation of [K], p in [K]^K.
Man m_i: base list (t_0..t_{K-1}, f_0..f_{K-1}) with positions p_i and K+sigma(i) swapped.
d_s: t_s first; every woman: d_0 > ... > d_{K-1} > m_0 > ... > m_{K-1} (a master list).
Asserts: (1) the stable matching is unique and equals {d_s t_s} + {m_i f_sigma(i)};
(2) every list/rank query to m_i depends only on [p_i = s] (row s) or [sigma(i) = c] (column c),
plus the other coordinate when it hits; (3) the spectral adversary ratio is >= K sqrt(K-1)/2.
"""
import itertools, math, sys
import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import eigsh


def build(K, sigma, p):
    men, women = [], []
    for i in range(K):
        L = list(range(2 * K))
        a, b = p[i], K + sigma[i]
        L[a], L[b] = L[b], L[a]
        men.append(L)
    for s in range(K):
        men.append([s] + [w for w in range(2 * K) if w != s])
    master = list(range(K, 2 * K)) + list(range(K))  # d_0 > ... > d_{K-1} > m_0 > ... > m_{K-1}
    women = [master[:] for _ in range(2 * K)]
    return men, women


def ranks(lists):
    R = []
    for L in lists:
        r = [0] * len(L)
        for pos, x in enumerate(L):
            r[x] = pos
        R.append(r)
    return R


def da(men, women):
    """Man-proposing deferred acceptance; returns man -> woman."""
    n = len(men)
    rw = ranks(women)
    nxt, hold, free = [0] * n, [None] * n, list(range(n))
    while free:
        m = free.pop()
        w = men[m][nxt[m]]; nxt[m] += 1
        h = hold[w]
        if h is None:
            hold[w] = m
        elif rw[w][m] < rw[w][h]:
            hold[w] = m; free.append(h)
        else:
            free.append(m)
    mu = [None] * n
    for w, m in enumerate(hold):
        mu[m] = w
    return mu


def stable(men, women, mu):
    n = len(men)
    rm, rw = ranks(men), ranks(women)
    inv = [None] * n
    for m, w in enumerate(mu):
        inv[w] = m
    return not any(rm[m][w] < rm[m][mu[m]] and rw[w][m] < rw[w][inv[w]]
                   for m in range(n) for w in range(n))


def expected(K, sigma):
    return [K + sigma[i] for i in range(K)] + list(range(K))


def check_unique(K, brute):
    n = 2 * K
    for sigma in itertools.permutations(range(K)):
        for p in itertools.product(range(K), repeat=K):
            men, women = build(K, sigma, p)
            mu = da(men, women)
            assert mu == expected(K, sigma)
            # woman-optimal = man-optimal  <=>  unique stable matching
            muw = da(women, men)
            inv = [None] * n
            for w, m in enumerate(muw):
                inv[m] = w
            assert inv == mu
            if brute:
                st = [list(q) for q in itertools.permutations(range(n)) if stable(men, women, list(q))]
                assert st == [mu], (sigma, p, st)


def queries(K):
    """All queries to main men: ('L', i, pos) and ('R', i, woman)."""
    return [(t, i, a) for i in range(K) for t in "LR" for a in range(2 * K)]


def answer(men, q):
    t, i, a = q
    return men[i][a] if t == "L" else men[i].index(a)


def check_locality(K):
    seen = {}
    for sigma in itertools.permutations(range(K)):
        for p in itertools.product(range(K), repeat=K):
            men, _ = build(K, sigma, p)
            for q in queries(K):
                t, i, a = q
                # row s for positions s < K and for rank of t_s; column c for K+c / rank of f_c
                kind, idx = ("row", a) if a < K else ("col", a - K)
                hit = (p[i] == idx) if kind == "row" else (sigma[i] == idx)
                key = (q, hit, (sigma[i] if kind == "row" else p[i]) if hit else None)
                assert seen.setdefault(key, answer(men, q)) == answer(men, q)


def check_adversary(K):
    inputs = [(s, p) for s in itertools.permutations(range(K)) for p in itertools.product(range(K), repeat=K)]
    idx = {x: k for k, x in enumerate(inputs)}
    ans = np.array([[answer(build(K, s, p)[0], q) for q in queries(K)] for s, p in inputs])
    rows, cols = [], []
    for k, (s, p) in enumerate(inputs):
        for i, j in itertools.combinations(range(K), 2):
            s2 = list(s); s2[i], s2[j] = s2[j], s2[i]
            for a in range(K):
                for b in range(K):
                    if a != p[i] and b != p[j]:
                        p2 = list(p); p2[i], p2[j] = a, b
                        rows.append(k); cols.append(idx[(tuple(s2), tuple(p2))])
    N = len(inputs)
    G = sp.csr_matrix((np.ones(len(rows)), (rows, cols)), shape=(N, N))
    assert (G != G.T).nnz == 0
    m = math.comb(K, 2) * (K - 1) ** 2
    assert np.all(np.asarray(G.sum(axis=1)).ravel() == m)
    norm = m  # regular graph
    worst = 0.0
    r, c = np.array(rows), np.array(cols)
    for qi in range(ans.shape[1]):
        keep = ans[r, qi] != ans[c, qi]
        if keep.any():
            Gq = sp.csr_matrix((np.ones(keep.sum()), (r[keep], c[keep])), shape=(N, N))
            worst = max(worst, abs(eigsh(Gq, k=1, which="LA", return_eigenvectors=False)[0]))
    ratio = norm / worst
    bound = K * math.sqrt(K - 1) / 2
    print(f"K={K}: inputs={N}, m={m}, max ||G_q||={worst:.4f} (claim <= {(K-1)**2.5:.4f}), "
          f"ADV >= {ratio:.4f}, claimed {bound:.4f}")
    assert worst <= (K - 1) ** 2.5 + 1e-9 and ratio >= bound - 1e-9


if __name__ == "__main__":
    for K in (2, 3):
        check_unique(K, brute=True); check_locality(K)
    for K in (4, 5):
        check_unique(K, brute=False)
    check_locality(4)
    for K in (2, 3, 4):
        check_adversary(K)
    print("lb_family: all asserts passed")
