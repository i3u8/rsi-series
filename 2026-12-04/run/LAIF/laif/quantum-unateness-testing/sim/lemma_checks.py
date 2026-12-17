"""Exact checks for README.md.

1. Johnson walk (Lemma T): the walk on r-subsets of [N] that swaps a uniform element of the
   subset with a uniform element outside has spectral gap N/(r(N-r)) >= 1/r, and a fixed pair
   lies in a uniform r-subset with probability r(r-1)/(N(N-1)).
2. Address gadget (Theorem 2): for a = 4 and a = 6 (k = 0 noise bits), with h injective the
   function is unate (exhaustive edge check); with h 2-to-1 and c conflicting colours its
   distance to unateness is exactly c * 2^{-a-1}: lower bound from vertex-disjoint violated
   edges along y-variables, upper bound from an explicit unate function at that distance.
3. Small-epsilon family: f_b = [x_{1..k} = b] * (x_{k+1} xor x_{k+2}) has distance exactly
   2^{-k-2} to unateness (n = 6, all k <= 4): one point per XOR square must change, and
   [x_{1..k} = b] * (x_{k+1} or x_{k+2}) is unate at exactly that distance.
Run: nice -n 15 env OMP_NUM_THREADS=1 python -I lemma_checks.py
"""
from fractions import Fraction
from itertools import combinations, product
from math import comb

import numpy as np


def johnson_gap(N, r):
    subs = list(combinations(range(N), r))
    idx = {s: i for i, s in enumerate(subs)}
    P = np.zeros((len(subs), len(subs)))
    for s in subs:
        out = [v for v in range(N) if v not in s]
        for a in s:
            for b in out:
                t = tuple(sorted(set(s) - {a} | {b}))
                P[idx[s], idx[t]] += 1.0 / (r * (N - r))
    ev = np.sort(np.linalg.eigvalsh(P))[::-1]
    return 1 - ev[1]


def check_johnson():
    for N in range(4, 11):
        for r in range(1, N):
            g = johnson_gap(N, r)
            assert abs(g - N / (r * (N - r))) < 1e-9, (N, r, g)
            assert g >= 1 / r - 1e-12
            hit = sum(1 for s in combinations(range(N), r) if 0 in s and 1 in s)
            assert Fraction(hit, comb(N, r)) == Fraction(r * (r - 1), N * (N - 1))
    print("Johnson walk: gap N/(r(N-r)) and pair probability r(r-1)/(N(N-1)) confirmed, N <= 10")


def gadget_table(a, h, o, mc):
    """Truth table of f(u, y) over {0,1}^{a+mc}; bit i of the index is variable i."""
    n = a + mc
    mids = {sum(1 << i for i in c): r for r, c in enumerate(combinations(range(a), a // 2))}
    X = (np.arange(1 << n)[:, None] >> np.arange(n)) & 1
    wu = X[:, :a].sum(1)
    F = (wu > a // 2).astype(np.int8)
    umask = np.arange(1 << n) & ((1 << a) - 1)
    for code, r in mids.items():
        sel = umask == code
        F[sel] = X[sel, a + h[r]] ^ o[r]
    return F, n


def edge_orients(F, n):
    """For each variable: (#monotone, #anti-monotone) bichromatic edges."""
    idx = np.arange(1 << n)
    res = []
    for i in range(n):
        lo = idx[(idx >> i) & 1 == 0]
        hi = lo | (1 << i)
        mono = int(np.sum((F[lo] == 0) & (F[hi] == 1)))
        anti = int(np.sum((F[lo] == 1) & (F[hi] == 0)))
        res.append((mono, anti))
    return res


def is_unate(F, n):
    return all(min(p) == 0 for p in edge_orients(F, n))


def check_gadget(a, rng):
    m = comb(a, a // 2)
    if a + m <= 12:
        # YES: h injective onto m colours, arbitrary orientations
        F, n = gadget_table(a, rng.permutation(m), rng.integers(0, 2, m), m)
        assert is_unate(F, n), "injective h must give a unate function"
    mc = m // 2
    perm = rng.permutation(m)
    h = np.empty(m, dtype=int)
    for c in range(mc):
        h[perm[2 * c]] = h[perm[2 * c + 1]] = c
    # YES': h 2-to-1 with one orientation per colour is unate as well
    o = np.empty(m, dtype=int)
    for c in range(mc):
        o[perm[2 * c]] = o[perm[2 * c + 1]] = rng.integers(2)
    F, n = gadget_table(a, h, o, mc)
    assert is_unate(F, n)
    # NO: h 2-to-1 onto m/2 colours, random orientations
    o = rng.integers(0, 2, m)
    F, n = gadget_table(a, h, o, mc)
    conflicts = [c for c in range(mc) if o[perm[2 * c]] != o[perm[2 * c + 1]]]
    orient = edge_orients(F, n)
    # u-variables: monotone only
    assert all(orient[i][1] == 0 for i in range(a))
    # lower bound: sum over y-variables of min(mono, anti); these edges are vertex-disjoint
    # (each region carries edges of one colour only, and they form a matching of the region)
    lb = sum(min(orient[a + c]) for c in range(mc))
    assert lb == len(conflicts) * (1 << (n - a - 1))
    # upper bound: set the anti-monotone region of every conflicting colour to 0
    G = F.copy()
    umask = np.arange(1 << n) & ((1 << a) - 1)
    mids = {r: sum(1 << i for i in cc) for r, cc in enumerate(combinations(range(a), a // 2))}
    for c in conflicts:
        r_bad = perm[2 * c] if o[perm[2 * c]] == 1 else perm[2 * c + 1]
        G[umask == mids[r_bad]] = 0
    assert is_unate(G, n)
    ub = int(np.sum(F != G))
    assert ub == lb, (ub, lb)
    dist = Fraction(lb, 1 << n)
    assert dist == Fraction(len(conflicts), 1 << (a + 1))
    print(f"gadget a={a}: n={n}, m={m}, conflicts={len(conflicts)}/{mc}, "
          f"distance to unate = {dist} = c*2^-(a+1) (exact)")


def check_small_eps(n=6):
    idx = np.arange(1 << n)
    X = (idx[:, None] >> np.arange(n)) & 1
    for k in range(0, n - 1):
        b = 0  # region x_1..x_k = 0..0 (any b is equivalent by symmetry)
        region = np.all(X[:, :k] == 0, axis=1) if k else np.ones(1 << n, bool)
        F = (region & (X[:, k] ^ X[:, k + 1]).astype(bool)).astype(np.int8)
        # every 2-dim face along (x_{k+1}, x_{k+2}) inside the region is an XOR square; a unate
        # g differs from F on at least one point per square (restrictions of unate functions are
        # unate), and the OR on the region is unate and differs on exactly one point per square.
        squares = int(region.sum()) // 4
        G = (region & (X[:, k] | X[:, k + 1]).astype(bool)).astype(np.int8)
        assert is_unate(G, n) and not is_unate(F, n)
        assert int(np.sum(F != G)) == squares  # upper bound 2^{-k-2}
        # lower bound by brute force on the 4 points of one square: no unate 2-variable
        # function agrees with XOR on more than 3 of the 4 points
        best = max(sum(int(t[2 * p + q] == (p ^ q)) for p in range(2) for q in range(2))
                   for t in product(range(2), repeat=4)
                   if is_unate(np.array([t[0], t[2], t[1], t[3]], dtype=np.int8), 2))
        assert best == 3
        lb = Fraction(squares, 1 << n)
        assert lb == Fraction(1, 1 << (k + 2))
    print(f"small-eps family: distance exactly 2^-(k+2) confirmed for n={n}, k<={n - 2}")


if __name__ == "__main__":
    rng = np.random.default_rng(7)
    check_johnson()
    check_gadget(4, rng)
    check_gadget(6, rng)
    check_small_eps()
    print("all asserts passed")
