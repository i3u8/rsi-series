"""Checks for the analytic calibration of the README (Theorem 3).

Bipolar coordinates u = a.X, w = l.X, c = (K-2)/K, V^2 = 1 - c^2 - u^2 - w^2 + 2cuw, f = 1/V,
domain D = {0 <= u <= w, V > 0}, target u = 0, cost int (|du| + |dw|) f, time = cost / (2 sqrt K).
Strategies: G(w1): w down to w1 in [u, w], then u down to 0;  H(t): w down to u, diagonal to (t, t), u down to 0.
W = min over both families. All legs are arcsin closed forms.
"""
import os
for v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "RAYON_NUM_THREADS"):
    os.environ[v] = "1"
import numpy as np
from scipy.optimize import minimize_scalar
from scan import c_grk

rng = np.random.default_rng(60)


class Sys:
    def __init__(s, K):
        s.K, s.c = K, (K - 2) / K
        s.m = np.sqrt(1 - s.c ** 2)              # V^2(0, w) >= 0 iff w <= m
        s.u0 = np.sqrt((1 + s.c) / 2)            # start u = w = u0 = sqrt((K-1)/K)
        s.k = np.sqrt(2 * (1 - s.c))

    def V2(s, u, w): return 1 - s.c ** 2 - u * u - w * w + 2 * s.c * u * w
    def f(s, u, w): return 1 / np.sqrt(s.V2(u, w))

    def wleg(s, u, a, b):                       # int_a^b dy / V(u, y), fixed u
        A = np.sqrt((1 - s.c ** 2) * (1 - u * u))
        return np.arcsin(np.clip((b - s.c * u) / A, -1, 1)) - np.arcsin(np.clip((a - s.c * u) / A, -1, 1))

    def L(s, u, w):                             # int_0^u dx / V(x, w): local leg
        A = np.sqrt((1 - s.c ** 2) * (1 - w * w))
        return np.arcsin(np.clip((u - s.c * w) / A, -1, 1)) - np.arcsin(np.clip(-s.c * w / A, -1, 1))

    def diag(s, t, t0):                         # 2 int_t^t0 dy / V(y, y): global Grover along s = 0
        return 2 / s.k * (np.arcsin(min(t0 / s.u0, 1)) - np.arcsin(t / s.u0))

    def F(s, u, w, w1): return s.wleg(u, w1, w) + s.L(u, w1)
    def E(s, u, w, t): return s.wleg(u, u, w) + s.diag(t, u) + s.L(t, t)

    def W(s, u, w):
        best = np.inf
        hi = min(w, s.m)
        if hi > u:
            r = minimize_scalar(lambda y: s.F(u, w, y), bounds=(u, hi), method="bounded", options={"xatol": 1e-13})
            best = min(best, r.fun, s.F(u, w, u), s.F(u, w, hi))
        th = min(u, s.m)
        r = minimize_scalar(lambda t: s.E(u, w, t), bounds=(0, th), method="bounded", options={"xatol": 1e-13})
        return min(best, r.fun, s.E(u, w, 0), s.E(u, w, th))

    def rand_point(s):
        while True:
            u, w = np.sort(rng.uniform(0, s.u0, 2))
            if s.V2(u, w) > 1e-3: return u, w


def tau_grk(K): return np.pi / 4 - c_grk(K) / np.sqrt(K)


if __name__ == "__main__":
    for K in (2, 3, 4, 5, 8, 16, 64, 1000):
        S = Sys(K)
        # 1. coordinates: start, V = 2 sqrt(K-1) r / K, speed bound |du| + |dw| <= 2 sqrt K V
        for _ in range(200):
            p, s_ = rng.uniform(0, 1, 2)
            if p * p + (K - 1) * s_ * s_ >= 1: continue
            r = np.sqrt(1 - p * p - (K - 1) * s_ * s_)
            u, w = np.sqrt((K - 1) / K) * (p - s_), np.sqrt((K - 1) / K) * (p + s_)
            assert abs(np.sqrt(S.V2(u, w)) - 2 * np.sqrt(K - 1) * r / K) < 1e-12
            dp, ds = rng.uniform(-1, 1, 2) * 2 * r
            du, dw = np.sqrt((K - 1) / K) * (dp - ds), np.sqrt((K - 1) / K) * (dp + ds)
            assert abs(du) + abs(dw) <= 2 * np.sqrt(K) * np.sqrt(S.V2(u, w)) + 1e-12
        # 2. W(start) = H family at the start = GRK; time units match tau_GRK
        phi = minimize_scalar(lambda t: S.diag(t, S.u0) + S.L(t, t), bounds=(0, min(S.u0, S.m)),
                              method="bounded", options={"xatol": 1e-14}).fun
        phi = min(phi, S.diag(0, S.u0))
        assert abs(phi / (2 * np.sqrt(K)) - tau_grk(K)) < 1e-9, (K, phi / (2 * np.sqrt(K)), tau_grk(K))
        # Grover leg in time units: diag(u0/rho, u0)/(2 sqrt K) = arccos(1/rho)/2
        for rho in (1.001, 1.1, 1.5):
            assert abs(S.diag(S.u0 / rho, S.u0) / (2 * np.sqrt(K)) - np.arccos(1 / rho) / 2) < 1e-12
        # 3. pointwise lemmas: L increasing in w; |F_u| <= f(u, w) for w1 >= u; |E_u| <= f(u, w)
        h = 1e-7
        worst = 0.0
        for _ in range(3000):
            u, w = S.rand_point()
            if w < S.m:
                w1 = rng.uniform(u, w)
                assert S.L(u, w1) <= S.L(u, w) + 1e-13
                Fu = (S.F(u + h, w, w1) - S.F(u - h, w, w1)) / (2 * h)
                worst = max(worst, abs(Fu) * np.sqrt(S.V2(u, w)) - 1)
            t = rng.uniform(0, min(u, S.m))
            Eu = (S.E(u + h, w, t) - S.E(u - h, w, t)) / (2 * h)
            worst = max(worst, abs(Eu) * np.sqrt(S.V2(u, w)) - 1)
        assert worst < 1e-5, worst
        # 4. Bellman closure (numerical): W(X) <= W(Y) + cost of the axis move X -> Y
        viol = 0.0
        for _ in range(300):
            u, w = S.rand_point()
            hh = 1e-3 * rng.uniform(0.1, 1)
            WY = S.W(u, w)
            for X in ((u, w + hh), (u, w - hh), (u + hh, w), (u - hh, w)):
                if not (0 <= X[0] <= X[1]) or S.V2(*X) <= 1e-4: continue
                seg = S.wleg(u, min(w, X[1]), max(w, X[1])) if X[0] == u else \
                    abs(S.L(max(u, X[0]), w) - S.L(min(u, X[0]), w))
                viol = max(viol, S.W(*X) - WY - seg)
        assert viol < 1e-9, viol
        print(f"K={K}: tau(W start)={phi / (2 * np.sqrt(K)):.12f} tau_GRK={tau_grk(K):.12f} "
              f"max |F_u|,|E_u| V - 1 = {worst:.1e}, closure violation {viol:.1e}")
    print("ok")
