"""Idealized symmetric two-inhibitor network: with k >= 2 firing outputs every step thins them by q; k = 1 is
the goal; from k = 0 a restart costs 2 steps and all m outputs with active input fire again.
E[k] = a_k + b_k * R with R = E[0] = 2 + E[m]. Prints, for each q, the worst expected time over m <= n and the
ratio to ln n, together with the bound 0.079 ln n of the notes."""
import numpy as np
from scipy.stats import binom


def worst_time(q, n):
    a, b = np.zeros(n + 1), np.zeros(n + 1)
    b[0] = 1.0                                   # E[0] = R, E[1] = 0
    for k in range(2, n + 1):
        p = binom.pmf(np.arange(k + 1), k, q)
        s = 1.0 - p[k]
        a[k] = (1.0 + p[:k] @ a[:k]) / s
        b[k] = (p[:k] @ b[:k]) / s
    ms = np.arange(2, n + 1)
    t = a[ms] + b[ms] * (2.0 + a[ms]) / (1.0 - b[ms])   # E[m] with R = (2 + a_m) / (1 - b_m)
    return float(t.max()), int(ms[t.argmax()])


if __name__ == "__main__":
    for n in (100, 1000, 4000):
        row = []
        for q in (0.75, 0.5, 0.25, 0.1, 0.01, 0.001):
            t, m = worst_time(q, n)
            row.append(f"q={q}: {t:.1f} ({t / np.log(n):.2f} ln n, m={m})")
        print(f"n={n}: " + "; ".join(row))
