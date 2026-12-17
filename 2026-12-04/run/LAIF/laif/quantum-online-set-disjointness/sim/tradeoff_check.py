"""Checks for the online SetDisjointness tradeoff.
(1) OR embedding: S = {2x + a_x}, T = {2x + 1}, both sorted of size m, intersect iff OR(a) = 1 (exhaustive m <= 10).
(3) The region of [2609.40293, Thm 1.1] (p in [1/2,1), q in [0,1/4], p + 2q < 1) lies inside q < 1 - p.
(4) Heavy/light algorithm: threshold t = N^tau, p = 2 - 1.5 tau, q = tau/2 satisfies p + 3q = 2, and at p = 1/2 gives q = 1/2."""
import itertools
from fractions import Fraction as F

for m in range(1, 11):
    for a in itertools.product((0, 1), repeat=m):
        S = sorted(2 * x + a[x] for x in range(m)); T = [2 * x + 1 for x in range(m)]
        assert len(S) == len(set(S)) == m and (len(set(S) & set(T)) > 0) == any(a)
print("ok: OR embedding, m <= 10")


for p in [F(i, 200) for i in range(100, 200)]:
    for q in [F(j, 200) for j in range(0, 51)]:
        if p + 2 * q < 1:
            assert q < 1 - p
print("ok: region of Thm 1.1 of 2609.40293 lies in q < 1 - p")

for tau in [F(i, 30) for i in range(0, 31)]:
    p, q = 2 - F(3, 2) * tau, tau / 2
    assert p + 3 * q == 2
    if F(1, 2) <= p <= 1:
        assert q >= 1 - p                                  # upper bound never below the lower bound
assert (2 - F(3, 2), F(1, 2)) == (F(1, 2), F(1, 2))
print("ok: heavy/light upper bound p + 3q = 2, tight at p = 1/2")

import random
rng = random.Random(5)
for _ in range(2000):
    N, t = rng.randint(50, 5000), rng.randint(1, 60)
    sizes, left = [], N
    while left > t:                                         # random heavy sizes (> t) with total at most N
        s = rng.randint(t + 1, max(t + 1, min(left, 4 * t + 10)))
        if s > left: break
        sizes.append(s); left -= s
    cost = sum(min(a, b) ** 0.5 for i, a in enumerate(sizes) for b in sizes[i + 1:])
    assert cost <= N ** 2 * t ** -1.5 + 1e-9
print("ok: heavy-pair cost sum sqrt(min) <= N^2 t^(-3/2) on 2000 random families")
