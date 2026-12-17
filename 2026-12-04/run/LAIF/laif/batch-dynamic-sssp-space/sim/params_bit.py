"""Exact recomputation of the parameter choice of Theorems 5 and 6 (one bit per matrix entry, README.md).

X = min(sqrt(n)/2, n/(32(S+1))), l+1 = 2^h = largest power of two <= X, p = floor(n/(4(l+1))), N = 4(S+1)(l+1),
|P| = (p+2)(l+1) - 1, B = b ceil(log2 n), K = ceil(2(l+2)/eps), H = 3K + l + 3.
Asserted: node count <= n, (S+1)|P| <= N p / 2, approximate-variant weights <= n for eps >= 8/sqrt(n),
deterministic bound min(l+1, p/(2h(B+2)))      >= min(sqrt n/(2.5 log2 n (b log2 n+b+2)), n/(64(S+1))),
randomized bound (n >= 2^14) min(l+1, (p/6-1)/(h(B+2))) >= min(sqrt n/(9 log2 n (b log2 n+b+2)), n/(64(S+1))).
Square roots and logs enter only through safe-side rational bounds.
"""
from fractions import Fraction as F
import math

checked = 0
for e in range(8, 61):
    for n in (2 ** e, 3 * 2 ** (e - 1), 2 ** e + 1):
        r = math.isqrt(n)                       # r <= sqrt n < r + 1
        lgL = F(math.floor(math.log2(n) * 2 ** 20), 2 ** 20) - F(1, 2 ** 10)  # lower bound on log2 n
        sq = F(r + 1)                           # upper bound on sqrt n (claimed side must be over-estimated)
        Smax = n // 64 - 1
        for S in sorted({0, 1, e, e * e, r, r * e, n // e, n // 128, Smax}):
            if S < 0 or S > Smax: continue
            X = min(F(r, 2), F(n, 32 * (S + 1)))
            assert X >= 2
            h = X.numerator // X.denominator; h = h.bit_length() - 1   # 2^h <= floor(X)
            l1 = 2 ** h; l = l1 - 1
            assert l1 <= X < 2 * l1 and h >= 1
            p = n // (4 * l1); N = 4 * (S + 1) * l1; P = (p + 2) * l1 - 1
            assert 1 + N + p + P <= n and p >= 7
            assert 2 * (S + 1) * P <= N * p
            sec = F(n, 64 * (S + 1))
            for b in (1, 2, 4):
                B = b * math.ceil(math.log2(n))
                det = min(F(l1), F(p, 2 * h * (B + 2)))
                first = sq / (F(5, 2) * lgL * (b * lgL + b + 2))
                assert det >= min(first, sec), (n, S, b)
                if n >= 2 ** 14:
                    ran = min(F(l1), (F(p, 6) - 1) / (h * (B + 2)))
                    assert ran >= min(sq / (9 * lgL * (b * lgL + b + 2)), sec), (n, S, b)
                checked += 1
            # approximate variant: weights <= n whenever eps >= 8/sqrt n (eps = 8/(r+1) is below every admissible eps)
            eps = F(8, r + 1)   # eps >= 8/sqrt n >= 8/(r+1)
            c = l + 2; K = math.ceil(2 * c / eps); H = 3 * K + l + 3
            assert H <= n and (3 - eps) * (K + c) < 3 * K + c
print('ok', checked, 'parameter sets')
