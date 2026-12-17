"""Parameter choice of README.md, Theorem 7, in exact integer and rational arithmetic.

lam = floor(log2 n), B = b ceil(log2 n), beta = 2 lam (B + 2), kappa = max(beta, 8(S + 1)).
Y = l + 1 = 2^h: the largest power of two with 8 kappa beta Y^3 <= n and 16 kappa^2 Y^2 <= n (hypothesis: Y = 2
qualifies, i.e. 64 kappa beta <= n and 64 kappa^2 <= n). q: a prime in [kappa Y, 2 kappa Y] (Bertrand), r = beta Y,
N = q^2 points, p = r q lines, |P| = (p + 2)(l + 1) - 1, m0 = N r bits.
Asserted for q anywhere in [kappa Y, 2 kappa Y] (the node count is checked at q = 2 kappa Y, the information
condition at q = kappa Y; both are monotone in q):
  (1) r <= q, h <= lam;
  (2) 1 + N + p + |P| <= n;
  (3) 2 (S + 1) |P| <= m0, so (S + 1)|P| + N T h (B + 2) >= m0 forces T >= r / (2 h (B + 2)) >= Y;
  (4) 8 kappa beta (2Y)^3 > n or 16 kappa^2 (2Y)^2 > n, i.e. Y > (1/2) min((n / (8 kappa beta))^(1/3), sqrt n / (4 kappa));
  (5) weights: with K = ceil(4(l + 2)/eps), H = 5K + l + 3 <= n whenever eps^3 >= 40^3 / n^2 and eps < 4.
"""
from fractions import Fraction


def ilog2(n): return n.bit_length() - 1
def clog2(n): return (n - 1).bit_length()


def check(n, S, b):
    lam = ilog2(n); B = b * clog2(n); beta = 2 * lam * (B + 2); kappa = max(beta, 8 * (S + 1))
    if 64 * kappa * beta > n or 64 * kappa * kappa > n: return False
    Y = 2
    while 8 * kappa * beta * (2 * Y) ** 3 <= n and 16 * kappa ** 2 * (2 * Y) ** 2 <= n: Y *= 2
    h = ilog2(Y); l = Y - 1; r = beta * Y
    assert r <= kappa * Y and 1 <= h <= lam                                       # (1)
    q = 2 * kappa * Y; N = q * q; p = r * q; P = (p + 2) * (l + 1) - 1
    assert 1 + N + p + P <= n, (n, S, b)                                         # (2)
    q = kappa * Y; N = q * q; p = r * q; P = (p + 2) * (l + 1) - 1
    assert 2 * (S + 1) * P <= N * r                                              # (3)
    assert Fraction(N * r - (S + 1) * P, N * h * (B + 2)) >= Y
    assert 8 * kappa * beta * (2 * Y) ** 3 > n or 16 * kappa ** 2 * (2 * Y) ** 2 > n   # (4)
    # (5): eps >= 40 n^(-2/3); worst case eps^3 = 40^3 / n^2, K <= 4(l + 2)/eps + 1
    # H <= 5(4(l + 2)/eps + 1) + l + 3; check 20(l + 2)/eps <= n - l - 8 via cubes: (20(l+2))^3 n^2 <= 40^3 (n-l-8)^3
    assert (20 * (l + 2)) ** 3 * n ** 2 <= 40 ** 3 * (n - l - 8) ** 3
    return True


if __name__ == "__main__":
    runs = 0
    for e in range(16, 62):
        for n in (2 ** e, 2 ** e + 2 ** (e - 1), 2 ** (e + 1) - 1):
            for b in (1, 2, 4):
                S = 0
                while True:
                    if not check(n, S, b): break
                    runs += 1
                    S = 2 * S + 1
    print('ok', runs, 'parameter sets')
