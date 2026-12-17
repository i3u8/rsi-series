"""Optimal n-copy protocol for the qubit sample-based linear system: from n copies of sigma_theta = R(theta) diag(1-lam,
lam) R(theta)^T (real rotations, theta in [0, pi)) and known b = |0>, output a state close to x = sigma^-1 b / norm.
Schur-Weyl: sigma^{(x)n} = sum_j (block j, normalized omega_j(theta) = Sym^{2j}(sigma)/tr) with probability p_j that
does not depend on theta, so an optimal (permutation-invariant) protocol measures j and applies a channel Phi_j.
SDP: maximize the worst fidelity over a theta grid. Returns the optimal infidelity.
usage: qubit_sdp.py n lam [grid]"""
import os, sys
for _v in ("RAYON_NUM_THREADS", "OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"): os.environ[_v] = "1"
import numpy as np, cvxpy as cp
from math import comb

def sym_power(M, k):
    """matrix of Sym^k(M) on the basis e0^{k-i} e1^i, normalized monomials"""
    if k == 0: return np.ones((1, 1))
    # coefficients: (M e0)^{k-i} (M e1)^{i} expanded, with normalization sqrt(binom)
    S = np.zeros((k + 1, k + 1))
    a, b = M[:, 0], M[:, 1]
    for i in range(k + 1):
        # polynomial in (y0, y1): (a0 y0 + a1 y1)^{k-i} (b0 y0 + b1 y1)^i
        p = np.zeros(k + 1); p[0] = 1.0
        for f, e in ((a, k - i), (b, i)):
            for _ in range(e):
                q = np.zeros(k + 1); q[:-1] += f[0] * p[:-1]; q[1:] += f[1] * p[:-1]; p = q
        for r in range(k + 1): S[r, i] = p[r] * np.sqrt(comb(k, i) / comb(k, r))
    return S

def blocks(n):
    """spins 2j = n, n-2, ... with multiplicities (number of SYT)"""
    out = []
    for q in range(n // 2 + 1):
        k = n - 2 * q; mult = comb(n, q) - (comb(n, q - 1) if q > 0 else 0)
        out.append((k, q, mult))
    return out

def target(th, lam):
    R = np.array([[np.cos(th), -np.sin(th)], [np.sin(th), np.cos(th)]])
    x = R @ np.diag([1 / (1 - lam), 1 / lam]) @ R.T @ np.array([1.0, 0.0]); return x / np.linalg.norm(x)

def solve(n, lam, grid=120):
    ths = np.linspace(0, np.pi, grid, endpoint=False)
    D = np.diag([1 - lam, lam]); det = lam * (1 - lam)
    Cs, cons, fid = [], [], [0] * grid
    for k, q, mult in blocks(n):
        dk = k + 1; C = cp.Variable((2 * dk, 2 * dk), symmetric=True); Cs.append(C)   # real Choi, input (x) output
        cons += [C >> 0, cp.partial_trace(C, [dk, 2], axis=1) == np.eye(dk)]
        for g, th in enumerate(ths):
            R = np.array([[np.cos(th), -np.sin(th)], [np.sin(th), np.cos(th)]])
            om = sym_power(R @ D @ R.T, k); tr = np.trace(om); p = mult * det ** q * tr
            x = target(th, lam); X = np.kron(om.T / tr, np.outer(x, x))          # <x|Phi(om)|x> = tr(C (om^T (x) xx))
            fid[g] = fid[g] + p * cp.trace(C @ X)
    t = cp.Variable(); cons += [f >= t for f in fid]
    pr = cp.Problem(cp.Maximize(t), cons); pr.solve(solver="CLARABEL")
    return 1 - pr.value, pr.status

if __name__ == "__main__":
    # selfchecks: probabilities sum to 1; Sym^k is a homomorphism
    M1, M2 = np.random.default_rng(0).normal(size=(2, 2)), np.random.default_rng(1).normal(size=(2, 2))
    assert np.allclose(sym_power(M1 @ M2, 3), sym_power(M1, 3) @ sym_power(M2, 3))
    lam = float(sys.argv[2]); n = int(sys.argv[1]); D = np.diag([1 - lam, lam])
    assert abs(sum(m * (lam * (1 - lam)) ** q * np.trace(sym_power(D, k)) for k, q, m in blocks(n)) - 1) < 1e-9
    g = int(sys.argv[3]) if len(sys.argv) > 3 else 120
    inf, st = solve(n, lam, g); kap = (1 - lam) / lam
    print("n=%d lam=%g kappa=%.2f: optimal worst infidelity %.6g (%s)" % (n, lam, kap, inf, st), flush=True)
