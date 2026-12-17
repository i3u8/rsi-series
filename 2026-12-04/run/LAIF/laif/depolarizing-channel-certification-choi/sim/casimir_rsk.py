"""Hit-Casimir statistic S = sum_{i<j} SWAP_ij on m i.i.d. copies of a K-dim state rho.
Its law is that of the content sum c(mu) of the RSK shape mu of an i.i.d. word with letter probs spec(rho)
(weak Schur sampling). Checks: (1) null mean C(m,2)/K and martingale identity E[c(b_k)|mu'] = (k-1)/K;
(2) alternative mean C(m,2) tr rho^2; (3) null tail vs the chi^2_{K^2} shape (m/K)(K sqrt(2t) + t)."""
import bisect, numpy as np
rng = np.random.default_rng(7)

def rsk_contents(word):
    rows, cont = [], []
    for x in word:
        r = 0
        while True:
            if r == len(rows):
                rows.append([x]); cont.append(0 - r); break
            row = rows[r]; j = bisect.bisect_right(row, x)
            if j == len(row):
                row.append(x); cont.append(j - r); break
            x, row[j] = row[j], x; r += 1
    return np.array(cont)            # content of the box added at each step

def sample(m, p, reps):
    out = np.empty((reps, m))
    for s in range(reps):
        out[s] = rsk_contents(rng.choice(len(p), size=m, p=p))
    return out

K, m, reps = 6, 60, 4000
null = sample(m, np.ones(K) / K, reps)
k = np.arange(m)
inc_mean = null.mean(0)
assert np.max(np.abs(inc_mean - k / K)) < 4 * np.sqrt(k + 1).max() / np.sqrt(reps) + 0.05, "martingale identity"
S0 = null.sum(1)
print("null mean", S0.mean().round(2), "theory", m * (m - 1) / 2 / K, "sd", S0.std().round(2), "theory ~", round(m / np.sqrt(2), 2))
assert abs(S0.mean() - m * (m - 1) / 2 / K) < 4 * S0.std() / np.sqrt(reps)
eps = 0.5; p = np.ones(K) / K * (1 + eps * np.array([1, -1] * (K // 2)))
alt = sample(m, p, reps).sum(1)
print("alt mean", alt.mean().round(2), "theory", round(m * (m - 1) / 2 * np.sum(p ** 2), 2))
assert abs(alt.mean() - m * (m - 1) / 2 * np.sum(p ** 2)) < 4 * alt.std() / np.sqrt(reps)
for t in (1, 2, 4, 6):
    thr = m * (m - 1) / 2 / K + (m / K) * (K * np.sqrt(2 * t) + t)
    print(f"t={t}: P(S >= thr) = {np.mean(S0 >= thr):.4f}  vs e^-t = {np.exp(-t):.4f}")
    assert np.mean(S0 >= thr) <= 3 * np.exp(-t) + 3 / reps
print("ok")
