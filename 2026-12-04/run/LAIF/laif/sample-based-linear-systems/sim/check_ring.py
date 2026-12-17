"""Checks for Proposition 9 of the README (ring lower bound) and its corollary. 1 core, about 1 minute.

Pure sub-family: sigma_u = lam*1 + (1-2lam)|u><u| = Lambda(|u><u|) (depolarizing Lambda), u = (cos th, e^{i phi} sin th),
b = e_1, t = tan^2 th. Target x ~ e_1 - gam e^{i phi} e_2, gam = r sqrt(t)/(lam + (1-lam) t).
Checks: (1) target and Dicke amplitudes; (2) deficit identity; (3) Proposition 9 on random and optimal covariant channels;
(4) covariant optimum = optimum over all channels (small n, SDP on ring points); (5) constants of the corollaries;
(6) the bound lies below the proved upper bounds (estimate-and-prepare, Corollary 6). usage: check_ring.py
"""
import os
for _v in ("RAYON_NUM_THREADS", "OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"): os.environ[_v] = "1"
import numpy as np, cvxpy as cp
from math import lgamma, log, exp, sqrt, comb

rng = np.random.default_rng(50)

def gam(t, lam): return (1 - 2 * lam) * sqrt(t) / (lam + (1 - lam) * t)

def pvec(n, t):
    l = np.arange(n + 1)
    lg = np.array([lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1) for k in l])
    return np.exp(lg + l * log(t) - n * log(1 + t))

def fid(y, p, g):
    """fidelity of the covariant channel y (y_l = <0|T(|D_l><D_l|)|0>, rank-one blocks) on the ring"""
    cross = np.sqrt(p[:-1] * p[1:]) * np.sqrt(y[:-1] * (1 - y[1:]))
    return (np.sum(p * (y + g * g * (1 - y))) + 2 * g * np.sum(cross)) / (1 + g * g)

def deficit(y, p, g):
    """(1+g^2)(1-F) by the deficit identity of the proof of Proposition 9"""
    rho = np.zeros(len(p)); rho[1:] = g * g * p[:-1] / p[1:]
    yprev = np.concatenate([[0.0], y[:-1]])
    return np.sum(p * (np.sqrt(1 - y) - np.sqrt(rho * yprev)) ** 2) + g * g * p[-1] * y[-1]

def lhs(n, t, g): return ((1 - t / g ** 2) / (1 + t)) ** n

def lb(n, lam, t):
    """Proposition 9 solved for delta (needs gam >= 1)"""
    g = gam(t, lam); assert g >= 1 - 1e-9
    L = lhs(n, t, g); s = L / (sqrt(1 / g ** 2 + L) + 1 / g)     # sqrt(M) >= s (stable form)
    return s * s / (1 + g * g)

def lb_best(n, lam):
    r = 1 - 2 * lam; disc = 1 - 8 * lam + 8 * lam ** 2; assert disc >= 0
    t1 = (2 * lam / (r + sqrt(disc))) ** 2; t2 = (2 * lam / (r - sqrt(disc))) ** 2   # gam >= 1 on [t1, t2]
    ts = np.geomspace(t1 * (1 + 1e-12), t2 * (1 - 1e-12), 400)
    return max(lb(n, lam, t) for t in ts)

def ring_opt(n, lam, t):
    """exact minimax error on the ring: concave maximization over covariant channels"""
    p = pvec(n, t); g = gam(t, lam)
    y = cp.Variable(n + 1); w = cp.Variable(n)
    a, b = y[:-1], 1 - y[1:]
    cons = [y >= 0, y <= 1, cp.SOC(a + b, cp.vstack([2 * w, a - b]), axis=0)]      # w^2 <= a b
    obj = cp.sum(cp.multiply(p, y + g * g * (1 - y))) + 2 * g * cp.sum(cp.multiply(np.sqrt(p[:-1] * p[1:]), w))
    pr = cp.Problem(cp.Maximize(obj), cons); pr.solve(solver=cp.CLARABEL)
    assert pr.status == "optimal", pr.status
    yv = np.clip(y.value, 0, 1)
    return 1 - fid(yv, p, g), yv

def general_opt(n, lam, t, m):
    """optimum over ALL channels Sym^n -> qubit of the worst error on m ring points (Choi SDP)"""
    p = pvec(n, t); g = gam(t, lam); d = n + 1
    J = cp.Variable((2 * d, 2 * d), hermitian=True); F = cp.Variable()
    cons = [J >> 0]
    for i in range(d):
        for k in range(d):
            cons.append(J[i, k] + J[d + i, d + k] == (1.0 if i == k else 0.0))       # tr_out J = 1; index = out*d + in
    for j in range(m):
        ph = 2 * np.pi * j / m
        psi = np.sqrt(p) * np.exp(1j * ph * np.arange(d)); x = np.array([1, g * np.exp(1j * ph)]) / sqrt(1 + g * g)
        v = np.kron(x, psi.conj())                                                    # <x|T(psi psi^+)|x> = v^+ J v
        cons.append(cp.real(cp.sum(cp.multiply(np.outer(v.conj(), v), J))) >= F)
    pr = cp.Problem(cp.Maximize(F), cons); pr.solve(solver=cp.CLARABEL)
    assert pr.status == "optimal", pr.status
    return 1 - F.value

def check_family():
    for lam in (0.03, 0.1, 0.14):
        for _ in range(20):
            th = rng.uniform(0.01, 1.5); ph = rng.uniform(0, 2 * np.pi); t = np.tan(th) ** 2
            u = np.array([np.cos(th), np.exp(1j * ph) * np.sin(th)])
            sig = lam * np.eye(2) + (1 - 2 * lam) * np.outer(u, u.conj())
            ev = np.linalg.eigvalsh(sig); assert abs(ev[0] - lam) < 1e-12 and abs(ev[1] - 1 + lam) < 1e-12
            x = np.linalg.solve(sig, np.array([1.0, 0])); x = x / x[0]
            assert abs(x[1] + gam(t, lam) * np.exp(1j * ph)) < 1e-9
            n = 4; psi = u
            for _ in range(n - 1): psi = np.kron(psi, u)
            p = pvec(n, t)
            for l in range(n + 1):                         # Dicke amplitude: sum over strings of weight l / sqrt(binom)
                idx = [i for i in range(2 ** n) if bin(i).count("1") == l]
                amp = psi[idx].sum() / sqrt(comb(n, l))
                assert abs(amp - sqrt(p[l]) * np.exp(1j * ph * l)) < 1e-10
    print("family OK")

def check_identity_and_theorem():
    worst = 0.0
    for _ in range(3000):
        lam = rng.uniform(0.005, 0.146); n = int(rng.integers(1, 60))
        r = 1 - 2 * lam; disc = 1 - 8 * lam + 8 * lam ** 2
        t1 = (2 * lam / (r + sqrt(disc))) ** 2; t2 = (2 * lam / (r - sqrt(disc))) ** 2
        t = exp(rng.uniform(log(t1), log(t2))); g = gam(t, lam); assert g >= 1 - 1e-9
        p = pvec(n, t)
        y = rng.uniform(0, 1, n + 1) ** rng.choice([0.2, 1, 5])
        if rng.random() < 0.3: y[0] = 1.0
        if rng.random() < 0.3:                              # near the exact recurrence y_k = 1 - rho_k y_{k-1}
            y[0] = 1.0
            for k in range(1, n + 1): y[k] = min(1.0, max(0.0, 1 - g * g * p[k - 1] / p[k] * y[k - 1]))
        M = deficit(y, p, g)
        assert abs(M - (1 + g * g) * (1 - fid(y, p, g))) < 1e-9 * (1 + g * g), "identity"
        L = lhs(n, t, g)
        assert L <= M + 2 * sqrt(M) / g + 1e-9, ("Proposition 9", lam, n, t, L, M)
        worst = max(worst, L / (M + 2 * sqrt(M) / g + 1e-300))
    print("identity + Proposition 9 on 3000 random covariant channels OK, max LHS/RHS = %.3f" % worst)

def check_optimum():
    print("  lam    n      t/lam^2  gam   ring optimum   Prop 9 bound")
    for lam, n, tf in [(0.1, 4, 2.3), (0.1, 16, 2.5), (0.1, 40, 3.0), (0.1, 100, 2.3), (0.1, 200, 2.3), (0.05, 100, 1.5),
                       (0.05, 400, 1.5), (0.05, 800, 1.41), (0.14, 30, 6.0), (0.03, 600, 1.3)]:
        t = tf * lam ** 2; g = gam(t, lam); e, y = ring_opt(n, lam, t); b = lb(n, lam, t)
        M = (1 + g * g) * e
        assert lhs(n, t, g) <= M + 2 * sqrt(M) / g + 1e-6
        assert b <= e + 1e-7, (lam, n, b, e)
        print("  %.2f  %4d   %.2f     %.3f  %.3e      %.3e" % (lam, n, tf, g, e, b))
    print("optimal covariant channel respects Proposition 9 OK")

def check_general():
    for lam, n, tf in [(0.1, 2, 2.5), (0.1, 3, 3.0), (0.05, 4, 1.6), (0.14, 5, 6.0)]:
        t = tf * lam ** 2; e_cov, _ = ring_opt(n, lam, t); e_gen = general_opt(n, lam, t, 2 * n + 5)
        assert abs(e_cov - e_gen) < 2e-6, (e_cov, e_gen)
        assert lb(n, lam, t) <= e_gen + 1e-7
    print("covariant optimum = optimum over all channels on the ring (n = 2..5) OK")

def check_corollaries():
    # t1(lam)/lam^2 = 4/(1-2lam+sqrt(1-8lam+8lam^2))^2 is increasing; constants of the logarithmic form of Proposition 9
    f = lambda lam: 4 / (1 - 2 * lam + sqrt(1 - 8 * lam + 8 * lam ** 2)) ** 2
    lams = np.linspace(1e-4, 0.1, 2000); v = [f(x) for x in lams]
    assert all(v[i] <= v[i + 1] for i in range(len(v) - 1))
    for lam0, c in ((0.1, 0.107), (0.05, 0.177), (0.01, 0.235)):
        t1 = f(lam0) * lam0 ** 2; assert abs(gam(t1, lam0) - 1) < 1e-9
        assert lam0 ** 2 * (1 - t1) / (4 * t1) >= c, (lam0, lam0 ** 2 * (1 - t1) / (4 * t1))
    assert 2 * (1 + sqrt(2)) ** 2 <= 11.66
    # chain of the logarithmic form of Proposition 9 on a grid: delta >= exp(-4 n t1/(1-t1))/11.66, and the solved form
    for lam0, c in ((0.1, 0.107), (0.05, 0.177), (0.01, 0.235)):
        for lam in np.linspace(lam0 / 50, lam0, 25):
            t1 = f(lam) * lam ** 2
            for C in (0.05, 0.2, 1, 3, 10, 40):
                n = max(1, int(C / lam ** 2))
                d_thm = lb(n, lam, t1); d_cor = exp(-4 * n * t1 / (1 - t1)) / 11.66
                assert d_cor <= d_thm * (1 + 1e-9)
                assert exp(-n * lam ** 2 / c) / 11.66 <= d_cor * (1 + 1e-9)      # n >= (c/lam^2) ln(1/(11.66 delta))
    # improvement over Proposition G (n > 0.2/lam^2 for delta < 0.0083, lam <= 0.1)
    assert 0.107 * log(1 / (11.66 * 0.0083)) > 0.2
    # below the proved upper bounds: estimate-and-prepare (29.25/(L^2 n), n = 3m) and Corollary 6 (n = 6m >= 5/L)
    for lam in (0.14, 0.1, 0.05, 0.02, 0.005):
        for C in (0.1, 0.5, 1, 2, 5, 10, 30, 100, 1e3, 1e4):
            n = 6 * max(1, int(C / lam ** 2 / 6)); b = lb_best(n, lam)
            ubF = 29.25 / (lam ** 2 * n)
            ubC = 4 / (lam * n) + 8.49 / (lam ** 2 * n ** 1.5) + 7268 / (lam ** 4 * n ** 2) + 125.12 / (lam ** 3 * n ** 2)
            assert b <= min(1.0, ubF) and (n < 5 / lam or b <= ubC), (lam, n, b, ubF, ubC)
    print("corollary constants and consistency with the upper bounds OK")
    print("Proposition 9, best t:   C = n lam^2 | lam = 0.1      0.05       0.01      | exp(-4C)/11.66")
    for C in (0.2, 0.5, 1, 2, 3, 5, 8):
        print("                      %4.1f        | %.2e  %.2e  %.2e  | %.2e" % (
            C, *[lb_best(max(1, int(C / l ** 2)), l) for l in (0.1, 0.05, 0.01)], exp(-4 * C) / 11.66))
    # complex-class bound next to the exact optimum of the REAL family (no ordering is implied; information only)
    for lam, data in ((0.1, {4: .290, 8: .217, 16: .148, 24: .111, 32: .092, 40: .079}),):
        print("lam = 0.1: n, Proposition 9 (complex class), exact optimum of the real family:",
              [(n, round(lb_best(n, lam), 4), v) for n, v in data.items()])
        for n, v in data.items(): assert lb_best(n, lam) <= v      # holds here; not required by the theory

if __name__ == "__main__":
    check_family(); check_identity_and_theorem(); check_optimum(); check_general(); check_corollaries()
    print("ALL OK")
