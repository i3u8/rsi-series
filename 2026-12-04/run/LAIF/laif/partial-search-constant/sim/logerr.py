"""README, Theorem 5: O(log b) error term via the shifted weight f_s = 1/(sqrt(V^2 + s^2) + s).

Lemma A gives speed |p'|, |s'| <= 2 g with g <= r + e (e = b^{-1/2}), i.e. |u'| + |w'| <= 2 sqrt K (V + sig),
sig = 2 sqrt(K-1) e / K. The calibration of Theorem 3 works for every weight h(V^2) with h > 0 decreasing and C^1;
f_s <= 1/(V + sig) is one. Bound: T >= sqrt N Phi_s(u0) / (2 sqrt K), no rescaling, no singular start.
"""
import os, sys
for v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "RAYON_NUM_THREADS"):
    os.environ[v] = "1"
import numpy as np
from scipy.integrate import quad
from scipy.optimize import minimize_scalar
from analytic import Sys
from scan import c_grk

rng = np.random.default_rng(10)


class SysS(Sys):
    def __init__(s, K, sig):
        super().__init__(K); s.sig = sig

    def f(s, u, w): return 1 / (np.sqrt(max(s.V2(u, w), 0) + s.sig ** 2) + s.sig)
    def wleg(s, u, a, b): return quad(lambda y: s.f(u, y), a, b, limit=200, epsabs=1e-13)[0]
    def L(s, u, w): return quad(lambda x: s.f(x, w), 0, u, limit=200, epsabs=1e-13)[0]
    def diag(s, t, t0): return 2 * quad(lambda y: s.f(y, y), t, t0, limit=200, epsabs=1e-13)[0]

    def phi(s):
        g = lambda t: s.diag(t, s.u0) + s.L(t, t)
        hi = min(s.u0, s.m)
        r = minimize_scalar(g, bounds=(0, hi), method="bounded", options={"xatol": 1e-12})
        return min(r.fun, g(0), g(hi))


def tau_grk(K): return np.pi / 4 - c_grk(K) / np.sqrt(K)


def bound(K, N):
    b = N // K; e = 1 / np.sqrt(b); sig = 2 * np.sqrt(K - 1) * e / K
    return np.sqrt(N) * SysS(K, sig).phi() / (2 * np.sqrt(K))


if __name__ == "__main__":
    # 1. sigma -> 0 recovers tau_GRK; weight inequality f_s <= 1/(V + sig)
    for K in (2, 4, 8):
        S = SysS(K, 1e-9)
        assert abs(S.phi() / (2 * np.sqrt(K)) - tau_grk(K)) < 1e-6
        S = SysS(K, 0.05)
        for _ in range(1000):
            u, w = S.rand_point()
            assert S.f(u, w) <= 1 / (np.sqrt(S.V2(u, w)) + S.sig) + 1e-15
    # 2. g <= r + e for every (p, s) in the region (Lemma A's g with exact N, K)
    for _ in range(20000):
        K = int(rng.integers(2, 20)); b = int(rng.integers(1, 10 ** 4)); N = K * b
        p, s_ = rng.uniform(0, 1, 2)
        if p * p + (K - 1) * s_ * s_ > 1: continue
        r = np.sqrt(1 - p * p - (K - 1) * s_ * s_)
        g = (p + (K - 1) * s_) / np.sqrt(N) + np.sqrt(1 - K / N) * r
        assert g <= r + 1 / np.sqrt(b) + 1e-14
    # 3. closure of W_s = min(G, H) with the new weight (numerical spot check, K = 4, sig = 0.03)
    S = SysS(4, 0.03); viol = 0.0
    for _ in range(int(sys.argv[1]) if len(sys.argv) > 1 else 40):
        u, w = S.rand_point(); hh = 2e-3; WY = S.W(u, w)
        for X in ((u, w + hh), (u, w - hh), (u + hh, w), (u - hh, w)):
            if not (0 <= X[0] <= X[1]) or S.V2(*X) <= 0: continue
            seg = S.wleg(u, min(w, X[1]), max(w, X[1])) if X[0] == u else S.L(max(u, X[0]), w) - S.L(min(u, X[0]), w)
            viol = max(viol, S.W(*X) - WY - seg)
    assert viol < 1e-8, viol
    # 5. exact identity g(X) = r(R_a(-beta) X), sin beta = sqrt(K/N) (lever for an O(1) term)
    for _ in range(2000):
        K = int(rng.integers(2, 20)); N = K * int(rng.integers(1, 1000))
        X = rng.normal(size=3); X /= np.linalg.norm(X)
        a = np.array([np.sqrt(K - 1), -1, 0]) / np.sqrt(K); be = np.arcsin(np.sqrt(K / N))
        Rx = X * np.cos(be) + np.cross(a, X) * np.sin(be) + a * (a @ X) * (1 - np.cos(be))   # Rodrigues, angle +be
        e = np.array([1 / np.sqrt(N), np.sqrt((K - 1) / N), np.sqrt(1 - K / N)])
        assert abs(e @ X - Rx[2]) < 1e-12 and abs(a @ Rx - a @ X) < 1e-12
    print(f"closure spot check K=4 sig=0.03: max violation {viol:.1e}")
    # 4. bounds: old Theorem 2/4 form vs new, and the gap sqrt N tau_GRK - new against log b
    print("K N        old(b^1/4)   new(log)   sqrtN*tau_GRK  gap_new  gap/log(b)")
    for K in (2, 4, 8):
        for N in (10 ** 4, 10 ** 6, 10 ** 8, 10 ** 10):
            N -= N % K; b = N // K; e = 1 / np.sqrt(b)
            old = np.pi / 4 * np.sqrt(N) - c_grk(K) * np.sqrt(b) - np.sqrt(N) / 2 * np.sqrt(e + e * e)
            new = bound(K, N); top = np.sqrt(N) * tau_grk(K)
            sig = 2 * np.sqrt(K - 1) * e / K
            assert new <= top + 1e-9 and top - new <= 6 * np.sqrt(K) * np.log(1 + 1 / sig)  # analytic Delta bound
            print(f"{K} {N:.0e}  {old:12.2f} {new:12.2f} {top:14.2f}  {top - new:7.3f}  {(top - new) / np.log(b):.4f}")
