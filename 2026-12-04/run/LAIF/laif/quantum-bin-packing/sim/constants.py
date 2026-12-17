"""Recomputes the constants of Theorem 1 of README.md from the fixed schedule, re-optimizes the schedule as a check,
and recomputes the arithmetic of Corollary 2 of README.md.
Exponent (log2 of time / n): max(H(k0), 1/2 + e_D) with e_0 = 0,
e_i = (k_i/2) H(k_{i-1}/k_i) + max(e_{i-1}, (k_i - k_{i-1})/2), and k_i - k_{i-1} <= k0 (segments inside the table)."""
from fractions import Fraction as Fr
import math
import numpy as np
from scipy.optimize import differential_evolution

def H(x):
    return 0.0 if x <= 0 or x >= 1 else -x * math.log2(x) - (1 - x) * math.log2(1 - x)

def exponent(ks, seg=lambda d: d / 2, table_segments=True):
    e = 0.0
    for i in range(1, len(ks)):
        d = ks[i] - ks[i - 1]
        assert 0 < d and (d <= ks[0] or not table_segments), "segment must lie inside the table range"
        e = 0.5 * ks[i] * H(ks[i - 1] / ks[i]) + max(e, seg(d))
    return max(H(ks[0]), 0.5 + e), H(ks[0]), 0.5 + e

SCHED = [Fr(26704, 100000), Fr(26739, 100000), Fr(27156, 100000), Fr(30683, 100000), Fr(1, 2)]
C_CLAIM = 1.7866

if __name__ == "__main__":
    ks = [float(k) for k in SCHED]
    ex, pre, q = exponent(ks)
    print(f"schedule {ks}: precompute 2^{pre:.6f} = {2**pre:.6f}, quantum 2^{q:.6f} = {2**q:.6f}, base {2**ex:.6f}")
    assert 2 ** ex < C_CLAIM, 2 ** ex
    assert 2 ** q <= 1.78659 and 2 ** pre <= 1.78657, (2 ** q, 2 ** pre)   # time and table size as stated
    # Corollary: point S = 2^0.515617, P_S <= 2^0.638624 of the cited set-system bound
    sS, sP = 0.515617, 0.638624
    assert 2 ** sS <= 1.430 and 2 ** (sS + sP / 2) <= 1.784, (2 ** sS, 2 ** (sS + sP / 2))
    print(f"corollary: space 2^{sS} = {2**sS:.5f}, time 2^{sS + sP/2:.6f} = {2**(sS + sP/2):.5f}")
    # per-level check of the segment cost: max_f (d/2) H(f/d) = d/2 (all 2^d choices of F)
    for d in (0.01, 0.1, 0.2):
        assert abs(max(0.5 * d * H(f / 1000) for f in range(1001)) - d / 2) < 1e-9
    # re-optimization over depth D (sanity: no better schedule of this family by more than 1e-4)
    def sched(x):
        w = np.abs(x[1:]) + 1e-12
        return np.r_[x[0], x[0] + np.cumsum(w) / w.sum() * (0.5 - x[0])]
    def f(x):
        ks = sched(x)
        if np.any(np.diff(ks) > ks[0]): return 9.0
        return exponent(list(ks))[0]
    for D in (1, 2, 3, 4, 5):
        r = differential_evolution(f, [(0.2, 0.33)] + [(0.001, 1)] * D, seed=0, tol=1e-14, maxiter=4000, popsize=40)
        print(f"D={D}: best base {2**r.fun:.6f}")
        assert 2 ** r.fun > 2 ** ex - 2e-4
    # comparison: classical segment extension (cost 2^d) in the same chain, merge at n/2
    r = differential_evolution(lambda x: (lambda ks: 9.0 if np.any(np.diff(ks) > 1) else exponent(list(ks), seg=lambda d: d, table_segments=False)[0])(sched(x)),
                               [(0.2, 0.33)] + [(0.001, 1)] * 4, seed=0, tol=1e-14, maxiter=4000, popsize=40)
    print(f"same chain with classical segments (2^d): base {2**r.fun:.5f}")
    assert 2 ** r.fun > 1.82
    print("ok")
