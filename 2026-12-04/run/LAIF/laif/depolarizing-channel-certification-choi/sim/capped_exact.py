"""Lemma 3 numerics: null tail of CAPPED row statistics of the Schur-Weyl measure (exact enumeration).
lambda~SW_m(uniform on K). Rows clipped to [m/K - y, m/K + y]; S_y = (1/2) sum (lt_i^2 - (2i-1) lt_i) (= content sum when
no clipping). Check P(S_y - E S_y >= C m (sqrt t + t/K)) <= e^{-t} for all t up to the support edge, caps y <= 2m/K + 2 sqrt m."""
import math
from casimir_exact import partitions, logP_and_content

def stat(lam, K, m, y):
    lam = list(lam) + [0] * (K - len(lam))
    lo, hi = m / K - y, m / K + y
    s = 0.0
    for i, x in enumerate(lam, 1):
        x = min(max(x, lo), hi); s += 0.5 * (x * x - (2 * i - 1) * x)
    return s

def run(K, m, C=1.0):
    data = [(logP_and_content(l, K, m)[0], l) for l in partitions(m, K)]
    worst = []
    for y in [math.sqrt(m), 2 * math.sqrt(m), m / K + 2 * math.sqrt(m), 2 * m / K + 2 * math.sqrt(m), 10 * m]:
        vals = [(lp, stat(l, K, m, y)) for lp, l in data]
        E = math.fsum(math.exp(lp) * s for lp, s in vals)
        w = -1e9
        t = 0.5
        while True:
            thr = E + C * m * (math.sqrt(t) + t / K)
            lps = [lp for lp, s in vals if s >= thr]
            if not lps: break
            mx = max(lps); lt = mx + math.log(math.fsum(math.exp(x - mx) for x in lps))
            w = max(w, lt + t); t *= 1.25
        worst.append((round(y, 1), round(w, 2), round(t, 1)))
    print(f"K={K} m={m} C={C}: (cap, max log P + t, t at support edge):", worst)
    return worst

if __name__ == "__main__":
    for K, m in [(4, 120), (8, 40), (8, 64), (12, 36), (16, 20), (16, 32)]:
        run(K, m)
