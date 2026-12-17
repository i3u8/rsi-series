"""Checks of the README for the systems (38), (39), (41): Corollary A (Conjecture 1), Corollaries B1-B3
(large-period limits, including the corrected Conjecture 2) and Theorem C (fast migration)."""
import numpy as np
from scipy.linalg import expm
from proof_common import Lam, mu
S3 = [1/3]*3
def m38(a, b, m):
    return [np.array([[a, 0, 0], [0, b - m, m], [0, m, b - m]]),
            np.array([[b - m, 0, m], [0, a, 0], [m, 0, b - m]]),
            np.array([[b - m, m, 0], [m, b - m, 0], [0, 0, a]])]
def m39(a, b, m):
    return [np.array([[a - m, 0, 0], [m, b, 0], [0, 0, b]]),
            np.array([[b, 0, m], [0, b, 0], [0, 0, a - m]]),
            np.array([[b, 0, 0], [0, a - m, 0], [0, m, b]])]
def m41(a, b, m):
    A1, A2, A3 = m39(a, b, m); return [A1, A3, A2]
r38 = lambda a, b: [[a, b, b], [b, a, b], [b, b, a]]
rng = np.random.default_rng(1)

# log-domain Lam agrees with the direct computation at moderate T
for _ in range(50):
    a, b, m, T = rng.uniform(0, 2), -rng.uniform(0, 2), np.exp(rng.uniform(-2, 1)), rng.uniform(0.1, 5)
    for f in (m38, m39, m41):
        As = f(a, b, m); P = np.eye(3)
        for A in As: P = expm(A*T/3) @ P
        assert abs(Lam(As, S3, T) - np.log(max(abs(np.linalg.eigvals(P))))/T) < 1e-9

# Corollary A: Lambda(m, T) <= (a + b)/2 for system (38), all m, T (a >= b); and mu_A = (a + b)/2
worst = -np.inf
for _ in range(1500):
    a = rng.uniform(-3, 3); b = a - rng.uniform(0, 5); m = np.exp(rng.uniform(-6, 5)); T = np.exp(rng.uniform(-4, 7))
    assert abs(mu(m38(a, b, m), S3, r38(a, b)) - (a + b)/2) < 1e-12
    g = Lam(m38(a, b, m), S3, T) - (a + b)/2; worst = max(worst, g)
    assert g <= 1e-9, (a, b, m, T, g)
print("A  (38): max Lambda - (a+b)/2 =", worst)

# Corollaries B: closed forms equal the max-plus cycle mean, and Lambda(m, T) approaches them
for _ in range(300):
    a, b, m = rng.uniform(-2, 2), rng.uniform(-2, 2), np.exp(rng.uniform(-3, 2))
    c = max(a - m, b)
    assert abs(mu(m39(a, b, m), S3) - (c + b)/2) < 1e-12          # = max((a + b - m)/2, b)
    assert abs(mu(m41(a, b, m), S3) - c) < 1e-12                  # = max(a - m, b)
    if a >= b: assert abs(mu(m38(a, b, m), S3) - (a + b)/2) < 1e-12
err = 0
for _ in range(60):
    a, b, m = rng.uniform(0, 2), -rng.uniform(0, 2), np.exp(rng.uniform(-2, 1.5)); c = max(a - m, b)
    for T, tol in ((1e4, 3e-3), (1e6, 5e-5)):
        e = [abs(Lam(m38(a, b, m), S3, T) - (a + b)/2), abs(Lam(m39(a, b, m), S3, T) - (c + b)/2),
             abs(Lam(m41(a, b, m), S3, T) - c)]
        assert max(e) < tol, (a, b, m, T, e)
        if T == 1e6: err = max(err, max(e))
print("B  max |Lambda(m, 1e6) - limit| over (38), (39), (41) =", err)
a, b, m = 1.0, -0.8, 2.5                                           # the case of conj39.py
L = Lam(m39(a, b, m), S3, 1e6)
assert abs(L - b) < 1e-4 and abs(L - (a + b - m)/2) > 0.3
print(f"B  (39) a=1 b=-0.8 m=2.5: Lambda(m, 1e6) = {L:+.5f}, max((a+b-m)/2, b) = {b}, (a+b-m)/2 = {(a+b-m)/2}")

# Theorem C: Lambda(m, T) -> b as m -> infinity for (39), (41), every T
for T in (0.01, 0.3, 1, 7, 30):
    for f in (m39, m41):
        d = [abs(Lam(f(1.0, -0.8, m), S3, T) - (-0.8)) for m in (1e5, 1e7)]
        assert d[1] < 1e-3 and d[1] <= d[0] + 1e-12, (T, d)
print("C  (39), (41): Lambda(1e7, T) = b within 1e-3 for T in 0.01..30")
print("all asserts passed")
