"""Constants of the section "Related problems" of README.md.
The exponents of Theorems 4 and 5 are those of Theorems 1 and 3 (the load model adds only polynomial factors in n
and K), recomputed here from constants.py and sharp_verify.py. Then:
- the comparison with Grover search over the m^n assignments (base m^{1/2}, [12]);
- the bound implied by [11] for N bin states: classical table N * C(n, <= (1 - alpha) n / 4), quantum part
  sqrt(C(n, n/2) C(n/2, n/4) C(n/4, alpha n / 4)) as in [3], Section 5. With N = 2^{nu n}, alpha is rebalanced for
  each nu, and the break-even nu against Theorems 4 and 5 is found by bisection. The thresholds are rounded up."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import constants as c1, sharp_verify as c3
from math import log2

H = c1.H
ex4 = c1.exponent([float(k) for k in c1.SCHED])[0]
ex5 = c3.check(verbose=False)
B4, B5 = 2 ** ex4, 2 ** ex5
print(f"Theorem 4 (QRACM): {B4:.6f}   Theorem 5 (writable QRAM): {B5:.6f}")
assert B4 <= 1.78659 and B5 <= 1.74685

# Grover over all m^n assignments: faster than Theorem 4 and Theorem 5 exactly for m <= 3
assert all((m ** 0.5 < B5) == (m <= 3) and (m ** 0.5 < B4) == (m <= 3) for m in range(1, 100))

def classical(nu, a): return nu + H((1 - a) / 4)          # table: N states times C(n, <= (1 - a) n / 4)
def quantum(a): return 0.5 * (1.5 + H(a) / 4)            # no factor N: junction states are computed values

def base(nu):
    """min over alpha of max(classical, quantum): classical decreases and quantum increases in alpha."""
    lo, hi = 1e-9, 0.5
    for _ in range(200):
        a = (lo + hi) / 2
        if classical(nu, a) > quantum(a): lo = a
        else: hi = a
    return max(classical(nu, a), quantum(a)), a

b0, a0 = base(0.0)
print(f"N = poly(n): alpha = {a0:.6f}, base 2^{b0:.6f} = {2 ** b0:.6f}")
assert abs(b0 - 0.788595) < 1e-5 and 2 ** b0 < 1.72740

def breakeven(target):
    lo, hi = 0.0, 0.3
    for _ in range(100):
        m = (lo + hi) / 2
        if base(m)[0] < target: lo = m
        else: hi = m
    return lo

for name, ex, claim in (("Theorem 4", ex4, 1.0789), ("Theorem 5", ex5, 1.0220)):
    nu = breakeven(ex); _, a = base(nu)
    print(f"{name}: the bound implied by [11] is faster iff N < 2^({nu:.6f} n) = {2 ** nu:.6f}^n (alpha = {a:.4f})")
    assert 2 ** nu <= claim and 2 ** nu > claim - 2e-4, (2 ** nu, claim)   # stated threshold rounds up
# the same rebalancing for Bin Packing itself (N = n(C + 1)), as stated for Theorems 1 and 3
assert 2 ** breakeven(ex4) <= 1.079 and 2 ** breakeven(ex5) <= 1.022
print("ok")
