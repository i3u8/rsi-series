"""Checks for the bounded-error bound (README, Lemma D and Theorem 4)."""
import os
for v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "RAYON_NUM_THREADS"):
    os.environ[v] = "1"
import numpy as np
from scipy.optimize import minimize_scalar
from analytic import Sys

rng = np.random.default_rng(9)

# 1. Hoelder bound for arcsin: |asin a - asin b| <= pi sqrt(|a-b|/2) on [-1, 1]
for d in np.linspace(1e-6, 2, 2001):
    a = np.linspace(-1, 1 - d, 400)
    assert np.max(np.arcsin(a + d) - np.arcsin(a)) <= np.pi * np.sqrt(d / 2) + 1e-12

# 2. End condition with average error delta: u = sqrt((K-1)/K) (p - s) <= sqrt(delta) (measurement of the block register)
for _ in range(300):
    K, b, J = rng.integers(2, 5), rng.integers(1, 4), 3
    N, dl = K * b, rng.uniform(0, 0.2)
    psi, errs = [], []
    for x in range(N):
        k = x // b
        good = np.zeros((K, J), complex); good[k] = rng.normal(size=J) + 1j * rng.normal(size=J)
        bad = rng.normal(size=(K, J)) + 1j * rng.normal(size=(K, J)); bad[k] = 0
        e = rng.uniform(0, dl); errs.append(e)
        v = np.sqrt(1 - e) * good / np.linalg.norm(good) + np.sqrt(e) * bad / np.linalg.norm(bad)
        psi.append(v.ravel())
    psi = np.array(psi)
    M = psi.conj() @ psi.T
    p2 = M.sum().real / N ** 2
    Sk = sum(M[k * b:(k + 1) * b, k * b:(k + 1) * b].sum().real for k in range(K))
    s2 = (K * Sk / N ** 2 - p2) / (K - 1)
    u = np.sqrt((K - 1) / K) * (np.sqrt(p2) - np.sqrt(max(s2, 0)))
    assert u <= np.sqrt(np.mean(errs)) + 1e-12, (u, np.mean(errs))


# 3. Terminal value bound W(u~, w) <= B(u~) for every w, and the resulting eps(delta)
def B(S, ut):
    c, m = S.c, S.m
    g = lambda t: np.pi * (np.sqrt((t + c * ut) / (2 * m * np.sqrt(1 - ut * ut)))
                           + np.sqrt(ut / (2 * m * np.sqrt(c * c + m * t))))
    assert 0 < ut < m
    hi = m - ut
    r = minimize_scalar(g, bounds=(1e-15, hi), method="bounded", options={"xatol": 1e-14})
    return r.fun


def utilde(K, dl): return np.sqrt(dl)


print("K  delta    u~       eps(delta) = B/(2 sqrt K)")
for K in (2, 3, 4, 8):
    S = Sys(K)
    for ut in (0.3, 0.1, 0.03, 0.01, 1e-3):
        wmax = S.c * ut + np.sqrt((1 - S.c ** 2) * (1 - ut * ut))
        bnd = B(S, ut)
        for w in np.concatenate([np.linspace(ut, wmax, 60)[:-1], wmax - np.logspace(-12, -3, 20)]):
            if S.V2(ut, w) <= 0: continue
            assert S.W(ut, w) <= bnd + 1e-9, (K, ut, w, S.W(ut, w), bnd)
    for dl in (1e-2, 1e-4, 1e-6, 1e-8, 1e-12):
        ut = utilde(K, dl)
        print(f"{K}  {dl:.0e}  {ut:.5f}  {B(S, ut) / (2 * np.sqrt(K)):.5f}")
print("ok")

# 4. (numerical) the actual sup_w W(u~, w)/(2 sqrt K), i.e. the sharpest eps this argument gives
print("K  delta   sup_w W/(2 sqrt K)  [numerical, grid]")
for K in (2, 4):
    S = Sys(K)
    for dl in (1e-4, 1e-8, 1e-12):
        ut = utilde(K, dl)
        wmax = S.c * ut + np.sqrt((1 - S.c ** 2) * (1 - ut * ut))
        ws = np.concatenate([np.linspace(ut, wmax, 400)[:-1], wmax - np.logspace(-14, -3, 40)])
        sup = max(S.W(ut, w) for w in ws if S.V2(ut, w) > 0)
        print(f"{K}  {dl:.0e}  {sup / (2 * np.sqrt(K)):.5f}")
