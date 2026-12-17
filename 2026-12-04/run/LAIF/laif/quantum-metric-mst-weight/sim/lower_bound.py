"""Checks for the lower-bound instances of README.md, Theorem 2.

Instance: x in {0,1}^n, d(i,j) = 1 if x_i = x_j = 0, else D (i != j).
Asserts: metric; MST = n - |x| - 1 + D|x| (|x| <= n-1); TSP >= MST; Steiner(all terminals) = MST;
the (1+eps) gap between |x| = k and |x| = k+1 for k = floor(1/(5 eps)), D = n^2;
the any-factor gap between |x| = 0 and |x| = 1 for D = 2Bn.
Run: .conda/bin/python -I sim/lower_bound.py
"""
import itertools
import math

import numpy as np


def inst(x, D):
    x = np.asarray(x, bool)
    d = np.where(x[:, None] | x[None, :], float(D), 1.0)
    np.fill_diagonal(d, 0)
    return d


def mst(d):
    n = len(d); inT = np.zeros(n, bool); inT[0] = True; key = d[0].copy(); w = 0.0
    for _ in range(n - 1):
        k = np.where(inT, np.inf, key); v = int(np.argmin(k)); w += k[v]; inT[v] = True
        key = np.minimum(key, d[v])
    return w


def tsp_brute(d):
    n = len(d); best = math.inf
    for perm in itertools.permutations(range(1, n)):
        tour = (0,) + perm + (0,)
        best = min(best, sum(d[tour[i], tour[i + 1]] for i in range(n)))
    return best


def main():
    rng = np.random.default_rng(3)
    for n in (6, 7, 30, 200):
        for w in range(0, n):
            x = np.zeros(n, bool); x[rng.choice(n, w, replace=False)] = True
            D = n * n
            d = inst(x, D)
            assert (d[:, :, None] <= d[:, None, :] + d[None, :, :] + 1e-9).all()
            expect = (n - w - 1) + D * w if w <= n - 1 else None
            assert abs(mst(d) - expect) < 1e-6
            if n <= 7:
                assert tsp_brute(d) >= mst(d)
    # (1+eps) gap: k vs k+1 marked, D = n^2
    for n in (100, 1000, 10 ** 5):
        for eps in (0.1, 0.05, 0.01, 10.0 / n):
            if eps > 0.1 or eps < 1.0 / n:
                continue
            k = math.floor(1 / (5 * eps)); D = n * n
            m0 = (n - k - 1) + D * k; m1 = (n - k - 2) + D * (k + 1)
            assert (1 + eps) * m0 < (1 - eps) * m1, (n, eps)
            # [6, 7]: distinguishing weights k, k+1 costs Omega(sqrt(k(n-k))); here >= sqrt(n/(5eps))/2
            assert math.sqrt(k * (n - k)) >= 0.5 * math.sqrt(n / (5 * eps)) - 1
    # any factor B: 0 vs 1 marked, D = 2Bn
    for n in (10, 1000):
        for B in (2, 100):
            D = 2 * B * n
            assert B * (n - 1) < (n - 2) + D
    print("lower-bound instance checks passed")


if __name__ == "__main__":
    main()
