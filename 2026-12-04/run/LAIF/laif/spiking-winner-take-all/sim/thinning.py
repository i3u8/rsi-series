"""Binomial thinning X_0 = K, X_{j+1} ~ Bin(X_j, q): probability h(K) that the chain visits exactly 1.
h(0) = 0, h(1) = 1, h(k) = sum_i P[Bin(k, q) = i] h(i) for k >= 2 (the term i = k is moved to the left).
Prints, for several q, the minimum and maximum of h over K in [K0, K0 / q] (one full phase), and sqrt(q)."""
import numpy as np
from scipy.stats import binom


def h_table(q, kmax):
    h = np.zeros(kmax + 1); h[1] = 1.0
    for k in range(2, kmax + 1):
        p = binom.pmf(np.arange(k + 1), k, q)
        h[k] = (p[:k] @ h[:k]) / (1.0 - p[k])
    return h


if __name__ == "__main__":
    for q in (0.5, 0.25, 0.1, 0.04, 0.01, 0.0025):
        k0 = 200
        kmax = int(k0 / q) if q >= 0.04 else 4000
        h = h_table(q, kmax)
        lo = k0 if q >= 0.04 else int(4000 * q ** 0.5)
        seg = h[lo:kmax + 1]
        print(f"q={q:<7} K in [{lo},{kmax}]  min h={seg.min():.4f} at K={lo + seg.argmin()}  max h={seg.max():.4f}  sqrt(q)={q ** 0.5:.4f}")
