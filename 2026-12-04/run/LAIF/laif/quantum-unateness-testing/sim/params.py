"""Parameter algebra of Theorem 2 with padding: for every 12 <= n < 2*10^5 (step 7) take the
largest even a with a + ceil(3m/2) <= n, m = C(a, a/2), and assert that the guaranteed distance
m * 2^{-a-4} (at least m/8 conflicting colours) is at least 1/(32 sqrt(log2 n)). Also prints the
least ratio m/n, which bounds the loss in Omega(m^{1/3}) = Omega(n^{1/3}).
Run: python -I params.py
"""
from math import comb, log2, sqrt, ceil
worst = 9
for n in range(12, 200000, 7):
    a = max(a for a in range(2, 40, 2) if a + ceil(3*comb(a, a//2)/2) <= n)
    m = comb(a, a//2)
    d = m * 2.0**(-a-4)               # distance guaranteed when C >= m/8
    assert d >= 1/(32*sqrt(log2(n))), (n, a, d)
    worst = min(worst, m / n)
print("dist >= 1/(32 sqrt(log2 n)) holds for 12 <= n < 2e5 with padding; min m/n =", round(worst, 4))
