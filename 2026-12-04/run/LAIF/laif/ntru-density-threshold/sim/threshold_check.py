"""Checks for the density threshold of Gaussian NTRU keys (README, Theorem 1 and Corollary 2).

1. Closed form: c* = sqrt(2 e^{-psi(2)}) = sqrt(2 e^{gamma - 1}) and the limit of GM/q at c = 1.17.
2. Theorem 1 by Monte Carlo: continuous Gaussian f, g with sigma = c sqrt(q/(2n)); the fraction of keys with
   GM = Nm(f f* + g g*)^{1/n} < q, for c on both sides of c* and growing n.
3. Corollary 2 (Falcon parameters): rounded Gaussians, Falcon's acceptance test
   max(||(g,-f)||, ||(q f*/(f f* + g g*), q g*/(f f* + g g*))||) <= 1.17 sqrt(q), coefficient norms."""
import math, os, sys
os.environ["OMP_NUM_THREADS"] = "1"
import numpy as np
from scipy.special import digamma

q = 12289
c_star = math.sqrt(2 * math.exp(-digamma(2)))
assert abs(c_star - math.sqrt(2 * math.exp(np.euler_gamma - 1))) < 1e-12
assert abs(c_star - 1.1447) < 5e-5
lim = 1.17**2 / 2 * math.exp(digamma(2))
print(f"c* = {c_star:.5f}; limit of GM/q at c = 1.17: {lim:.4f}")
assert abs(lim - 1.0446) < 5e-5

def evals(f, n):
    w = np.exp(1j * math.pi * (2 * np.arange(n) + 1) / (2 * n))      # roots of x^n + 1
    return np.fft.fft(f * w)

rng = np.random.default_rng(2026)
T = int(sys.argv[1]) if len(sys.argv) > 1 else 200
res = {}
for n in (256, 1024, 4096, 16384):
    for c in (1.10, 1.13, 1.16, 1.20):
        s = c * math.sqrt(q / (2 * n)); k = 0
        for _ in range(T):
            X = np.abs(evals(rng.normal(0, s, n), n))**2 + np.abs(evals(rng.normal(0, s, n), n))**2
            k += math.exp(np.mean(np.log(X))) < q
        res[n, c] = k / T
    print(f"n={n:5d}: " + "  ".join(f"c={c}: {res[n, c]:.3f}" for c in (1.10, 1.13, 1.16, 1.20)))
assert res[16384, 1.10] > 0.99 and res[16384, 1.20] < 0.01
assert res[16384, 1.13] > res[256, 1.13] and res[16384, 1.16] < res[256, 1.16]

for n in (512, 1024):
    s = 1.17 * math.sqrt(q / (2 * n)); raw = raw_ok = acc = acc_ok = 0
    for _ in range(3000):
        f = np.rint(rng.normal(0, s, n)); g = np.rint(rng.normal(0, s, n))
        X = np.abs(evals(f, n))**2 + np.abs(evals(g, n))**2
        ok = math.exp(np.mean(np.log(X))) < q
        raw += 1; raw_ok += ok
        if max(np.mean(X), q * q * np.mean(1 / X)) <= 1.17**2 * q:
            acc += 1; acc_ok += ok
    print(f"Falcon n={n}: keys with GM < q: {raw_ok}/{raw}; after the acceptance test: {acc_ok}/{acc}")
print("all checks passed")
