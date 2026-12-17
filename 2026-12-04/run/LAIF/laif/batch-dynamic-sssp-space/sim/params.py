"""Exact recomputation of the parameter choice of Theorems 1 and 2 (README.md) on a grid of n, S, b.

For each (n, S, b): lam = floor(log2 n), L = lam - 2, W = 2^L, X = min(sqrt(n)/2, n L / (32 (S+1))),
l+1 = 2^h = largest power of two <= X, p = floor(n / (4 (l+1))), N = ceil(4 (S+1)(l+1) / L),
|P| = (p+2)(l+1) - 1, B = b ceil(log2 n).
Asserted: node count <= n, weights <= n, (S+1)|P| <= N p L / 2, hop diameter bound <= log2 n + 7,
deterministic bound  min(l+1, pL/(2h(B+2)))       >= min(sqrt n/(5(b log2 n+b+2)),  n(log2 n-3)/(64(S+1))),
randomized bound     min(l+1, (pL/6-1)/(h(B+2)))  >= min(sqrt n/(18(b log2 n+b+2)), n(log2 n-3)/(64(S+1))),
and the edge count m <= (S+1) n / L + 3n.
"""
from fractions import Fraction as F
import math


def params(n, S, b):
    lam = n.bit_length() - 1
    L = lam - 2
    W = 2 ** L
    X = min(F(math.isqrt(n)) / 2, F(n * L, 32 * (S + 1)))  # isqrt rounds down: safe (smaller X)
    if X < 2:
        return None
    h = int(math.floor(math.log2(X)))
    while 2 ** (h + 1) <= X:
        h += 1
    while 2 ** h > X:
        h -= 1
    l1 = 2 ** h
    p = n // (4 * l1)
    N = -(-4 * (S + 1) * l1 // L)
    P = (p + 2) * l1 - 1
    B = b * math.ceil(math.log2(n))
    return dict(lam=lam, L=L, W=W, h=h, l1=l1, p=p, N=N, P=P, B=B)


checked = 0
for e in range(8, 61):
    for n in (2 ** e, 3 * 2 ** (e - 1), 2 ** e + 1):
        lg = math.log2(n)
        Smax = n * (n.bit_length() - 3) // 64 - 1
        Ss = sorted({0, 1, 2, int(lg), int(lg) ** 2, math.isqrt(n), math.isqrt(n) * int(lg),
                     math.isqrt(n) * int(lg) ** 2, n // int(lg), n // 8, n, Smax})
        for S in Ss:
            if S < 0 or S > Smax:
                continue
            for b in (1, 2, 4):
                q = params(n, S, b)
                assert q is not None, (n, S)
                h, l1, p, N, P, L, B, W = (q[k] for k in ('h', 'l1', 'p', 'N', 'P', 'L', 'B', 'W'))
                l = l1 - 1
                assert h >= 1 and p >= 7 and L >= 6
                nodes = 1 + N + p + P
                assert nodes <= n, (n, S, nodes)
                H = 2 * W + l + 2
                assert H <= n
                assert 2 * (S + 1) * P <= N * p * L  # advice <= half of the private information
                assert 2 * h + 7 <= lg + 7  # hop diameter
                m = N * p + N + p + p * l + p * l1 + (2 * l1 - 2) + (n - nodes)
                assert m <= F((S + 1) * n, L) + 3 * n
                det = min(F(l1), F(p * L, 2 * h * (B + 2)))
                ran = min(F(l1), (F(p * L, 6) - 1) / (h * (B + 2)))
                # claimed closed forms (floats with a safety margin of 1e-9 relative)
                c2 = n * (lg - 3) / (64 * (S + 1))
                det_claim = min(math.sqrt(n) / (5 * (b * lg + b + 2)), c2)
                ran_claim = min(math.sqrt(n) / (18 * (b * lg + b + 2)), c2)
                assert float(det) >= det_claim * (1 - 1e-9), (n, S, b, float(det), det_claim)
                assert float(ran) >= ran_claim * (1 - 1e-9), (n, S, b, float(ran), ran_claim)
                checked += 1
print("checked", checked, "parameter sets ok")
for n, S in [(2 ** 20, 20), (2 ** 20, 2 ** 10), (2 ** 20, 2 ** 14), (2 ** 30, 30), (2 ** 30, 2 ** 20)]:
    q = params(n, S, 1)
    det = min(q['l1'], q['p'] * q['L'] / (2 * q['h'] * (q['B'] + 1)))
    print(f"n=2^{n.bit_length()-1} S={S}: l+1={q['l1']} p={q['p']} N={q['N']} h={q['h']} det bound T>={det:.1f}"
          f" sqrt(n)={math.isqrt(n)} n/S={n // max(S, 1)}")
