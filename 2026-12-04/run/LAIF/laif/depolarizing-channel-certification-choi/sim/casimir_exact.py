"""Exact null law of S = sum_{i<j} SWAP_ij on m copies of I/K: S = content sum c(lambda) with lambda ~ Schur-Weyl
measure P(lambda) = f^lambda s_lambda(1^K) / K^m. Checks the deep tail against the chi^2_{K^2-1} shape
P(S - ES >= m (sqrt t + t/K)) <= e^{-t}, for t up to where the probability is ~1e-300."""
import math, sys
from functools import lru_cache

def partitions(m, K, maxpart=None):
    if maxpart is None: maxpart = m
    if m == 0: yield (); return
    if K == 0: return
    for p in range(min(m, maxpart), 0, -1):
        for rest in partitions(m - p, K - 1, p):
            yield (p,) + rest

def logP_and_content(lam, K, m):
    conj = [sum(1 for x in lam if x > j) for j in range(lam[0])] if lam else []
    lf = math.lgamma(m + 1); ls = 0.0; c = 0
    for i, row in enumerate(lam):
        for j in range(row):
            hook = (row - j - 1) + (conj[j] - i - 1) + 1
            lf -= math.log(hook); ls += math.log(K + j - i) - math.log(hook); c += j - i
    return lf + ls - m * math.log(K), c

def run(K, m):
    data = [logP_and_content(l, K, m) for l in partitions(m, K)]
    tot = math.fsum(math.exp(lp) for lp, _ in data)
    assert abs(tot - 1) < 1e-9, tot
    ES = math.fsum(math.exp(lp) * c for lp, c in data)
    assert abs(ES - m * (m - 1) / (2 * K)) < 1e-6 * m * m
    worst = -1e9
    for t in [1, 2, 4, 8, 16, 32, 64, 128, 256]:
        thr = ES + m * (math.sqrt(t) + t / K)
        lps = [lp for lp, c in data if c >= thr]
        if not lps: break
        mx = max(lps); ltail = mx + math.log(math.fsum(math.exp(x - mx) for x in lps))
        worst = max(worst, ltail + t)
        print(f"K={K} m={m} t={t}: log P = {ltail:.1f}, log P + t = {ltail + t:.2f}")
    return worst

if __name__ == "__main__":
    w = max(run(K, m) for K, m in [(2, 400), (3, 200), (4, 120), (5, 80), (6, 60)])
    print("max over cases of log P + t:", round(w, 3))
    assert w <= 0.0, "tail exceeds e^-t"
    print("ok")
