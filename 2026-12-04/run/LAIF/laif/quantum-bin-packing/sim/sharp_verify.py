"""Verifies the constant of Theorem 3 of README.md from integer parameters (units of n/100000).
Every exponent is log2(count)/n. Upper bounds use C(m, k) <= 2^{m H(k/m)}; the coloring probability uses
N >= (1/2) prod_j C(L_j, R_j) (interval lemma), whose hypothesis is that the entropy g(i, j) = rH(i/r) + (1-r)H(j/(1-r))
stays below a constant eta < l on every interval segment of the red/blue count path of A. Since g is concave, its
maximum on a segment is found by golden-section search."""
from math import log2, isfinite
K = 100000
# a, b, c, r, rX, rA (units of n/K); l (exponent); intervals (L_j, R_j) of A
PAR = dict(a=54421, b=11610, c=9379, r=55125, rX=21936, rA=10948, l=0.487016)
IV = [(26269, 514), (5292, 535), (6113, 1370), (6382, 2373), (6388, 3408), (3977, 2748)]
CLAIM = 1.74685

def H(x): return 0.0 if x <= 0 or x >= 1 else -x * log2(x) - (1 - x) * log2(1 - x)
def lC(m, k):
    assert 0 <= k <= m, (m, k)
    return 0.0 if m == 0 else (m / K) * H(k / m)
def g(r, i, j): return (r / K) * H(i / r) + ((K - r) / K) * H(j / (K - r))   # real-valued i, j

def segmax(r, P0, P1):
    f = lambda z: g(r, P0[0] + z * (P1[0] - P0[0]), P0[1] + z * (P1[1] - P0[1]))
    lo, hi = 0.0, 1.0
    for _ in range(200):
        m1, m2 = lo + (hi - lo) * 0.382, hi - (hi - lo) * 0.382
        if f(m1) < f(m2): lo = m1
        else: hi = m2
    return max(f(0.0), f(1.0), f((lo + hi) / 2))

def check(P=PAR, IV=IV, verbose=True):
    a, b, c, r, rX, rA, l = (P[k] for k in ("a", "b", "c", "r", "rX", "rA", "l"))
    d = K - a - b - c
    assert min(a, b, c, d) > 0 and max(b, c, d) < K // 2
    assert sum(L for L, _ in IV) == a and sum(R for _, R in IV) == rA
    assert 0 <= rA <= rX <= r and rX - rA <= b and r - rX <= c + d and a - rA <= a + b - rX <= K - r
    # prefix condition of the interval lemma, with a margin
    I = J = 0; eta = 0.0
    for L, R in IV:
        P1 = (I + R, J + L - R); eta = max(eta, segmax(r, (I, J), P1)); I, J = P1
    assert eta < l - 1e-6, (eta, l)
    logN = sum(lC(L, R) for L, R in IV)
    logp = logN + lC(b, rX - rA) + lC(c + d, r - rX) - lC(K, r)
    NX = lC(r, rX) + lC(K - r, a + b - rX); NA = lC(rX, rA) + lC(a + b - rX, a - rA); NC = lC(K - a - b, c)
    small = lC(K, max(b, c, d))
    T = dict(small=small, build=l - logp / 2, searchA=(NX + NA + b / K) / 2 - logp / 2,
             searchC=(NX + NC + c / K) / 2 - logp / 2)
    ex = max(T.values())
    if verbose:
        print("eta", round(eta, 6), "l", l, "logp", round(logp, 6))
        for k_, v in T.items(): print(f"  {k_:8s} 2^{v:.6f} = {2**v:.6f}")
        print("base", 2 ** ex, "| table", 2 ** small, "| writable QRAM 2^l =", 2 ** l)
    return ex

if __name__ == "__main__":
    ex = check()
    assert 2 ** ex <= CLAIM, 2 ** ex
    assert 2 ** ex < 1.78377            # below the set-system bound (Corollary 2 of README.md)
    assert 2 ** lC(K, max(PAR["b"], PAR["c"], K - PAR["a"] - PAR["b"] - PAR["c"])) <= 1.74681   # QRACM table
    assert 2 ** PAR["l"] <= 1.40155                                                        # writable QRAM
    print("ok")
