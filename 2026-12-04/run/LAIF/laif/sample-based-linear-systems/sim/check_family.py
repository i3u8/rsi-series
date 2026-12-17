"""Further checks of Theorem 1 and Proposition 4, independent of lb_check.py.
A constants (exact fractions); B non-flat family (d' < d) spectrum/trace/target; C Lemma 1 on a random 2-copy channel;
D end-to-end: exact optimal quantum error on the two-point qubit hard family (SDP) vs Thm 1(i) and Prop 4;
E trivial protocol 'output e_1' on the hard family vs Thm 1(i) (bound must lie below).
usage: check_family.py"""
import os, sys
for _v in ("RAYON_NUM_THREADS", "OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"): os.environ[_v] = "1"
from fractions import Fraction as Fr
import itertools
import numpy as np, cvxpy as cp
from scipy.integrate import quad
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from qubit_sdp import sym_power, blocks, target

# A constants
C0 = Fr(1, 6) * Fr(16, 17) * Fr(16, 17) ** 2 * Fr(4, 9)
assert C0 == Fr(8192, 132651) and float(C0) > 0.0617
assert C0 * Fr(9, 73) > Fr(76, 10000) > Fr(75, 10000)          # threshold step of (ii)
assert float(C0 / 4) > 0.0154 and float(C0 / 6) > 0.0102
print("A constants ok: C0 = %.6f, C0*9/73 = %.6f" % (C0, C0 * Fr(9, 73)))

# B non-flat family
rng = np.random.default_rng(7)
for d, dp, lmin, kap, eps in [(5, 3, 0.05, 6.0, 0.1), (9, 2, 0.02, 20.0, 0.03), (4, 2, 0.1, 3.0, 0.2), (6, 4, 0.04, 9.0, 0.05)]:
    lmax = kap * lmin; w = (dp - 1) * lmin + lmax
    assert (d - 1) * lmin + lmax <= 1 <= (dp - 1) * lmin + (d - dp + 1) * lmax, "hypothesis"
    lamp = lmin / w; mu = kap * lamp
    for s in itertools.product([1, -1], repeat=dp - 1):
        u = np.concatenate([[1.0], eps * np.array(s, float)]); u /= np.linalg.norm(u)
        sig = np.zeros((d, d)); sig[:dp, :dp] = w * (lamp * np.eye(dp) + (mu - lamp) * np.outer(u, u))
        sig[dp:, dp:] = (1 - w) / (d - dp) * np.eye(d - dp)
        ev = np.linalg.eigvalsh(sig)
        assert abs(np.trace(sig) - 1) < 1e-12 and ev[0] > lmin - 1e-12 and ev[-1] < lmax + 1e-12
        x = np.linalg.solve(sig, np.eye(d)[0]); x /= np.linalg.norm(x)
        a = (kap - 1) * eps / (1 + kap * (dp - 1) * eps ** 2); c0 = 1 / np.sqrt(1 + (dp - 1) * a * a)
        xf = np.zeros(d); xf[0] = c0; xf[1:dp] = -c0 * a * np.array(s)
        assert np.allclose(x, xf, atol=1e-11)
print("B non-flat family ok")

# C Lemma 1: random channel on 2 qubits -> 1 qubit, sigma = E_q |z><z| by quadrature on the circle
kap, th = 5.0, 0.3; p = (kap - 1) / 2; lam = 1 / (1 + kap)
G = rng.normal(size=(8, 4)) + 1j * rng.normal(size=(8, 4)); Q, _ = np.linalg.qr(G)      # isometry C^4 -> C^2 (x) C^4
def T(X):
    Y = (Q @ X @ Q.conj().T).reshape(2, 4, 2, 4); return np.einsum("iaja->ij", Y)
fs = np.linspace(0, 2 * np.pi, 4000, endpoint=False); q = np.abs(np.cos(fs - th)) ** (2 * p); q /= q.sum()
Z = np.stack([np.cos(fs), np.sin(fs)], 1)
sig = np.einsum("f,fi,fj->ij", q, Z, Z); u = np.array([np.cos(th), np.sin(th)])
assert np.allclose(sig, lam * np.eye(2) + (kap - 1) * lam * np.outer(u, u), atol=1e-9)
M2 = np.einsum("f,fi,fj->ij", q, Z, Z)                       # E over independent z1, z2 of T(z1 z1^T (x) z2 z2^T)
assert np.allclose(T(np.kron(sig, sig)), T(np.kron(M2, M2)))  # linearity: E (x) = (x) E
sub = rng.choice(4000, size=(60000, 2), p=q)                  # Monte Carlo of E rho(z1, z2)
acc = np.zeros((4, 4))
for i, j in sub: acc += np.kron(np.outer(Z[i], Z[i]), np.outer(Z[j], Z[j]))
assert np.abs(T(acc / len(sub)) - T(np.kron(sig, sig))).max() < 0.02
print("C Lemma 1 ok")

# D exact optimum of the two-point problem (all channels; permutation-invariant is wlog) vs the bounds
def bc_exact(p, psi):
    t = np.sin(psi / 2) ** 2; f0 = np.arccos(np.sqrt(t)); h = lambda f: abs(np.cos(f) ** 2 - t) ** p
    num = quad(h, 0, f0, epsabs=1e-13)[0] + quad(h, f0, np.pi / 2, epsabs=1e-13)[0]
    return num / quad(lambda f: np.cos(f) ** (2 * p), 0, np.pi / 2, epsabs=1e-13)[0]
def two_point_opt(n, lam, ths):
    D = np.diag([1 - lam, lam]); det = lam * (1 - lam); cons = []; fid = [0] * len(ths)
    for k, qq, mult in blocks(n):
        dk = k + 1; C = cp.Variable((2 * dk, 2 * dk), symmetric=True)
        cons += [C >> 0, cp.partial_trace(C, [dk, 2], axis=1) == np.eye(dk)]
        for g, t_ in enumerate(ths):
            R = np.array([[np.cos(t_), -np.sin(t_)], [np.sin(t_), np.cos(t_)]])
            om = sym_power(R @ D @ R.T, k); tr = np.trace(om); x = target(t_, lam)
            fid[g] = fid[g] + mult * det ** qq * tr * cp.trace(C @ np.kron(om.T / tr, np.outer(x, x)))
    t = cp.Variable(); pr = cp.Problem(cp.Maximize(t), cons + [f >= t for f in fid]); pr.solve(solver="CLARABEL")
    assert pr.status == "optimal", pr.status
    return 1 - pr.value
for kap, ns in [(3.0, (8, 12)), (4.0, (15, 20)), (6.0, (29,))]:
    lam = 1 / (1 + kap); I = (kap - 1) ** 2 / (kap - 2); p = (kap - 1) / 2
    for n in ns:
        assert n >= 64 / 9 * (kap - 2)
        eps = 2 / (3 * np.sqrt(n * I)); thp = np.arctan(eps)
        opt = two_point_opt(n, lam, [thp, -thp])
        a = (kap - 1) * eps / (1 + kap * eps ** 2)
        prop4 = min(a * a, 1) / (1 + a * a) * (1 - np.sqrt(1 - bc_exact(p, 2 * thp) ** (2 * n)))
        thm = float(C0) * (kap - 2) / n; triv = a * a / (1 + a * a)
        print("D kappa=%g n=%d eps=%.4f: exact two-point optimum %.5f | trivial e_1 %.5f | Prop 4 %.5f | Thm 1(i) %.5f"
              % (kap, n, eps, opt, triv, prop4, thm))
        assert thm <= prop4 * (1 + 1e-9) and prop4 <= opt + 1e-6 and opt <= triv + 1e-6
print("D end-to-end two-point ok")

# E trivial protocol on the full hard family, general d'
for dp, kap, wv in [(2, 3.0, 1.0), (5, 3.0, 1.0), (12, 40.0, 0.4), (50, 400.0, 1.0)]:
    n = int(np.ceil(64 / 9 * (dp - 1) * (kap - 2) / wv)); I = (kap - 1) ** 2 / (kap - 2)
    eps = 2 / (3 * np.sqrt(n * wv * I)); a = (kap - 1) * eps / (1 + kap * (dp - 1) * eps ** 2); A = (dp - 1) * a * a
    assert A <= 1 / 16 and float(C0) * (dp - 1) * (kap - 2) / (n * wv) <= A / (1 + A)
    assert float(C0) * (dp - 1) * (kap - 2) / (n * wv) >= 0.0075
print("E ok")
