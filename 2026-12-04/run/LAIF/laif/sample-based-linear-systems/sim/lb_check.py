"""Checks for Theorem 1, its corollaries and Proposition 4 of the README: identities of the hard family, the pure-state ensemble, the Hellinger
bound, and the comparison of the lower bound with the exact qubit SDP values of qubit_sdp.py.
usage: lb_check.py"""
import os
for _v in ("RAYON_NUM_THREADS", "OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"): os.environ[_v] = "1"
import itertools
import numpy as np
from scipy.integrate import quad
from scipy.optimize import minimize_scalar

C0 = 8192 / 132651          # constant of Theorem 1
DELTA0 = 0.0075             # threshold of Theorem 1

def family(d, kap, eps, s):
    """sigma_s = lam I + (mu1 - lam) u u^T, u = c1 (e1 + eps sum s_k e_k); returns sigma, x, a"""
    lam = 1 / (d - 1 + kap); mu1 = kap * lam
    u = np.concatenate([[1.0], eps * np.asarray(s, float)]); u /= np.linalg.norm(u)
    sig = lam * np.eye(d) + (mu1 - lam) * np.outer(u, u)
    x = np.linalg.solve(sig, np.eye(d)[0]); x /= np.linalg.norm(x)
    a = (kap - 1) * eps / (1 + kap * (d - 1) * eps ** 2)
    return sig, x, a, lam, mu1

def bc_exact(p, psi):
    """Hellinger affinity of the densities ~ |<u,z>|^{2p} on the sphere, angle psi between the axes (any d)"""
    t = np.sin(psi / 2) ** 2
    f0 = np.arccos(np.sqrt(t)); h = lambda f: abs(np.cos(f) ** 2 - t) ** p            # by symmetry: 2 x integral over [0, pi/2]
    num = quad(h, 0, f0, epsabs=1e-13, epsrel=1e-12)[0] + quad(h, f0, np.pi / 2, epsabs=1e-13, epsrel=1e-12)[0]
    den = quad(lambda f: np.cos(f) ** (2 * p), 0, np.pi / 2, epsabs=1e-13, epsrel=1e-12)[0]
    return num / den

# 1. family: spectrum, target, operator inequality, loss split
rng = np.random.default_rng(1)
for d, kap, eps in [(2, 3.0, 0.2), (2, 4.0, 0.05), (3, 5.5, 0.1), (4, 3.0, 0.3), (5, 20.0, 0.02), (6, 7.0, 0.07)]:
    for s in itertools.islice(itertools.product([1, -1], repeat=d - 1), 8):
        sig, x, a, lam, mu1 = family(d, kap, eps, s)
        ev = np.linalg.eigvalsh(sig)
        assert abs(np.trace(sig) - 1) < 1e-12 and abs(ev[-1] - mu1) < 1e-12 and np.allclose(ev[:-1], lam)
        c0 = 1 / np.sqrt(1 + (d - 1) * a * a)
        xf = c0 * np.concatenate([[1.0], -a * np.asarray(s, float)])
        assert np.allclose(x * np.sign(x[0]), xf, atol=1e-11), (d, kap, eps)
        V = np.array([x[k] * np.eye(d)[0] - x[0] * np.eye(d)[k] for k in range(1, d)]).T   # columns v_k
        gap = np.eye(d) - np.outer(x, x) - V @ V.T
        assert np.linalg.eigvalsh(gap)[0] > -1e-12                                          # 1 - xx^T >= sum v_k v_k^T
        # random output state: loss >= sum_k l_k, and l_k(+)+l_k(-) = 2 c0^2 (a^2 rho_11 + rho_kk)
        G = rng.normal(size=(d, d)); rho = G @ G.T; rho /= np.trace(rho)
        L = 1 - x @ rho @ x
        lk = [c0 ** 2 * (a * s[k - 1] * np.eye(d)[0] + np.eye(d)[k]) @ rho @ (a * s[k - 1] * np.eye(d)[0] + np.eye(d)[k]) for k in range(1, d)]
        assert L >= sum(lk) - 1e-12
        for k in range(1, d):
            tot = sum(c0 ** 2 * (a * sg * np.eye(d)[0] + np.eye(d)[k]) @ rho @ (a * sg * np.eye(d)[0] + np.eye(d)[k]) for sg in (1, -1))
            assert abs(tot - 2 * c0 ** 2 * (a * a * rho[0, 0] + rho[k, k])) < 1e-12
        # rho_11 <= 1/2 and (d-1) a^2 <= 1/16  =>  L >= 1/4 (tested on the worst rho: pure state on the 2-plane)
        if (d - 1) * a * a <= 1 / 16:
            xr = x.copy(); xr[0] = 0; xr /= np.linalg.norm(xr)
            for q in np.linspace(0, 0.5, 11):
                y = np.sqrt(q) * np.eye(d)[0] * np.sign(x[0]) + np.sqrt(1 - q) * xr
                assert 1 - (x @ y) ** 2 >= 0.25 - 1e-12
print("1 family identities ok")

# 2. ensemble: E z z^T = sigma for z ~ C |<u,z>|^{2p} on S^{d-1}, 2p = kappa - 1
for d, kap in [(2, 3.0), (2, 4.0), (2, 9.0), (3, 5.0), (7, 3.5), (12, 40.0)]:
    p = (kap - 1) / 2; lam = 1 / (d - 1 + kap)
    w = lambda t: abs(t) ** (2 * p) * (1 - t * t) ** ((d - 3) / 2)       # density of t = <u,z>
    m = quad(lambda t: t * t * w(t), -1, 1)[0] / quad(w, -1, 1)[0]
    assert abs(m - (2 * p + 1) / (2 * p + d)) < 1e-7 and abs(m - kap * lam) < 1e-7 and abs((1 - m) / (d - 1) - lam) < 1e-7
# d = 2 in full (rotated axis, off-diagonal entries)
for kap, th in [(3.0, 0.3), (4.0, -0.7), (9.0, 1.1)]:
    p = (kap - 1) / 2; lam = 1 / (1 + kap); u = np.array([np.cos(th), np.sin(th)])
    den = quad(lambda f: abs(np.cos(f - th)) ** (2 * p), 0, 2 * np.pi)[0]
    E = np.array([[quad(lambda f: abs(np.cos(f - th)) ** (2 * p) * [np.cos(f), np.sin(f)][i] * [np.cos(f), np.sin(f)][j], 0, 2 * np.pi)[0]
                   for j in range(2)] for i in range(2)]) / den
    assert np.allclose(E, lam * np.eye(2) + (kap - 1) * lam * np.outer(u, u), atol=1e-7)
print("2 ensemble moments ok")

# 3. Hellinger affinity: BC >= 1 - (I/2) sin^2(psi/2), I = 4p^2/(2p-1), p >= 1; second-order tightness
for p in [1.0, 1.5, 2.0, 4.0, 10.0, 37.5]:
    I = 4 * p * p / (2 * p - 1)
    for psi in [1e-3, 0.01, 0.05, 0.2, 0.5, 1.0, 1.5]:
        b = bc_exact(p, psi); lo = 1 - I / 2 * np.sin(psi / 2) ** 2
        assert lo - 1e-9 <= b <= 1 + 1e-9, (p, psi, b, lo)
    if p > 1.4:
        b = bc_exact(p, 0.01); assert abs((1 - b) / (I / 2 * np.sin(0.005) ** 2) - 1) < 0.05
# Monte Carlo cross-check of the Gaussian representation of BC in d = 5
g = rng.normal(size=(400000, 5)); p, psi = 2.0, 0.4
X, Y = g[:, 0], np.cos(psi) * g[:, 0] + np.sin(psi) * g[:, 1]
mc = np.mean(np.abs(X * Y) ** p) / np.mean(np.abs(X) ** (2 * p))
assert abs(mc - bc_exact(p, psi)) < 0.02
print("3 Hellinger bound ok")

# 4. the bound against the exact optimum (values of qubit_sdp.py), d = 2
def two_point(n, kap):
    """rigorous d = 2 bound: delta >= max_eps min(a^2,1)/(1+a^2) (1 - sqrt(1 - BC^{2n})), exact BC"""
    p = (kap - 1) / 2
    def val(eps):
        a = (kap - 1) * eps / (1 + kap * eps * eps); psi = 2 * np.arcsin(eps / np.sqrt(1 + eps * eps))
        return min(a * a, 1.0) / (1 + a * a) * (1 - np.sqrt(max(0.0, 1 - bc_exact(p, psi) ** (2 * n))))   # (1 - |<x+|x->|)/2
    r = minimize_scalar(lambda e: -val(e), bounds=(1e-4, 1.0), method="bounded")
    return max(val(r.x), max(val(e) for e in np.linspace(0.01, 0.6, 60)))
def assouad(n, d, kap):
    """Theorem 1 before simplification: (d-1) c0^2 a^2/2 (1 - sqrt(n I) c1 eps), eps = 2/(3 sqrt(n I)), needs (d-1)a^2 <= 1/16"""
    I = (kap - 1) ** 2 / (kap - 2); eps = 2 / (3 * np.sqrt(n * I)); a = (kap - 1) * eps / (1 + kap * (d - 1) * eps ** 2)
    A = (d - 1) * a * a
    if A > 1 / 16: return None
    return A / (1 + A) / 2 * (1 - np.sqrt(n * I) * eps / np.sqrt(1 + (d - 1) * eps ** 2))
SDP = {4.0: {4: .161, 8: .115, 16: .075, 24: .057, 32: .047, 40: .0405, 56: .03203},
       9.0: {4: .290, 8: .217, 16: .148, 24: .111, 32: .092, 40: .079}}
for kap, tab in SDP.items():
    for n, opt in tab.items():
        tp = two_point(n, kap); asd = assouad(n, 2, kap)
        thm = C0 * (kap - 2) / n if n >= 64 / 9 * (kap - 2) else None
        assert tp < opt, (kap, n, tp, opt)
        if asd is not None: assert asd <= tp + 1e-12 and asd < opt
        if thm is not None: assert thm <= asd + 1e-12 and thm < opt
        print("kappa=%g n=%2d  SDP optimum %.4f  two-point bound %.4f  Thm 1 form %s  (n*: %.3f vs %.3f)" %
              (kap, n, opt, tp, "%.4f" % thm if thm else "  n/a ", n * opt, n * tp))
# Theorem 1 simplification: for n w >= 64/9 (d-1)(kappa-2) the unsimplified value is >= C0 (d-1)(kappa-2)/n
for d in (2, 3, 10, 50):
    for kap in (3.0, 3.5, 6.0, 30.0, 400.0):
        n0 = int(np.ceil(64 / 9 * (d - 1) * (kap - 2)))
        for n in (n0, n0 + 1, 2 * n0, 17 * n0, 1000 * n0):
            v = assouad(n, d, kap); assert v is not None and v >= C0 * (d - 1) * (kap - 2) / n * (1 - 1e-12), (d, kap, n)
        assert C0 * (d - 1) * (kap - 2) / n0 >= DELTA0, (d, kap)          # threshold step of the proof
print("4 bound below the exact optimum, simplification ok")
