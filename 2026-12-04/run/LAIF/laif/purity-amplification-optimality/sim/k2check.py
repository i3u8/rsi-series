"""Validation: reproduce the k=2 edge case of the source (Sec. II.C): spectrum p=(1-l, 4l/5, l/5),
the sector-wise optimum removes a row-1 box instead of the overhang (row-2) box exactly for
5(7-sqrt7)/42 < l < 5/9 (in some sector)."""
import numpy as np
from qpa import coeffs, interlace_mu, evalpoly
from scan import partitions

def overhang_k(s, m, k):
    d = len(s); ss = list(s) + [-10**9]
    istar = min(i for i in range(k, d + 1) if ss[k - 1] - ss[i] > m)
    return tuple(s[i] if i + 1 < k else (ss[i + 1] if i + 1 < istar else (s[k - 1] - m if i + 1 == istar else s[i])) for i in range(d))

def gap(s, lam, m=1, k=2):
    p = [1 - lam, 4 * lam / 5, lam / 5]; q = [p[0], p[2], p[1]]  # target p2 -> coordinate 3
    ms_ = overhang_k(s, m, k)
    v = {mu: evalpoly(coeffs(s, mu, m, 'all')[0], q) for mu in interlace_mu(s, m)}
    best = max(v, key=v.get)
    return ms_, best, v[best] - v[ms_]

lo, hi = 5 * (7 - np.sqrt(7)) / 42, 5 / 9
found = {}
for n in range(1, 9):
    for s in partitions(n, 3):
        for lam in np.linspace(0.3, 0.7, 81):
            ms_, best, g = gap(s, lam)
            if g > 1e-12:
                found.setdefault(s, []).append(round(lam, 4))
for s, ls in found.items():
    print(s, min(ls), max(ls))
print("source window", lo, hi)
