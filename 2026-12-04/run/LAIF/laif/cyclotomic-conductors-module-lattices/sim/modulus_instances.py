"""Moduli for Theorem 10(d) of the README, d = m = 2 (k = 4), sigma = B = 1.

For each conductor c it takes the least prime q, coprime to lcm(2, c), above the two sufficient bounds for m = d, and
checks the two conditions of Theorem 10(d) exactly, with the factor tau_c/(nu_c nu'_c), q <= 2^n, and that the
failure bound 8 e^(2w) (3/2)^k ln(2q) exp(-n/10) is below 1 (here w = 0).  tau_c/nu_c is constant along each family
(the Gram matrix of the power basis is block diagonal), so it is computed at a small member.
Run: python -I modulus_instances.py (one core, seconds; numpy, sympy).
"""
import math
import numpy as np
from sympy import totient, primefactors, nextprime

def nu(c): return math.sqrt(math.prod(p ** (1 - 1 / (p - 1)) / (p - 1) for p in primefactors(c)))
def tau(c):
    n = int(totient(c)); units = [g for g in range(1, c + 1) if math.gcd(g, c) == 1]
    T = {t: sum(math.cos(2 * math.pi * g * t / c) for g in units) / n for t in range(-n + 1, n)}
    return math.sqrt(np.linalg.eigvalsh(np.array([[T[i - j] for j in range(n)] for i in range(n)])).max())

for fam in [[3, 9, 27, 81], [36, 72, 144], [60, 120, 240]]:
    v = [tau(c) / nu(c) for c in fam]
    assert max(v) - min(v) < 1e-9, fam

k, d, m = 4, 2, 2
for c, small, theorem1 in [(3 ** 9, 27, False), (3 ** 12, 27, False), (9 * 2 ** 12, 144, True), (15 * 2 ** 12, 240, True)]:
    n = int(totient(c))
    f = tau(small) / nu(small) / (1 if theorem1 else nu(small))     # tau_c / (nu_c nu'_c)
    q = int(nextprime(int(max(4e4 * (math.log(n) + 2) ** 4, 18 * f * f * d * n))))
    while (2 * c) % q == 0: q = int(nextprime(q))
    assert q ** (d * m / k) >= 2 * (10 * (math.log(n) + 2)) ** k
    assert 3 * f * math.sqrt(k * n) <= q ** (m / k)
    assert math.log2(q) <= n
    lnP = math.log(8) + k * math.log(1.5) + math.log(math.log(2 * q)) - n / 10
    assert lnP < 0
    print(f"c={c} n={n} tau/(nu nu')={f:.4f} q={q} log2 q={math.log2(q):.1f} ln(failure bound)={lnP:.1f}")
