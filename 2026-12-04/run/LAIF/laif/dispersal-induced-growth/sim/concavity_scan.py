"""Scan: shape of the critical frequency curve omega_c(m) of dispersal-induced growth (all-sink case).
x' = (R(omega t) + m L) x, R(theta) = diag r_i(theta), 2pi-periodic piecewise-constant profiles, L symmetric Laplacian.
Lambda(m, omega) = (omega/2pi) log rho(monodromy). omega_c(m) solves Lambda = 0 (Lambda decreasing in omega)."""
import numpy as np
import sys

def Lam(r, tau, L, m, w):
    Phi = np.eye(len(L)); logs = 0.0
    for k in range(r.shape[1]):
        d, V = np.linalg.eigh(np.diag(r[:, k]) + m*L); t = tau[k]/w
        Phi = (V*np.exp((d - d.max())*t)) @ V.T @ Phi; logs += d.max()*t   # stable symmetric expm
        nrm = np.abs(Phi).max(); Phi /= nrm; logs += np.log(nrm)
    return w/(2*np.pi)*(logs + np.log(max(abs(np.linalg.eigvals(Phi)))))

def omc(r, tau, L, m):
    lo, hi = -12.0, 6.0                      # log omega bracket
    if Lam(r, tau, L, m, np.exp(lo)) <= 0: return 0.0
    if Lam(r, tau, L, m, np.exp(hi)) > 0: return np.inf
    for _ in range(60):
        mid = (lo + hi)/2
        if Lam(r, tau, L, m, np.exp(mid)) > 0: lo = mid
        else: hi = mid
    return np.exp((lo + hi)/2)

def mstar(r, tau, L):
    f = lambda m: sum(t*max(np.linalg.eigvalsh(np.diag(r[:, k]) + m*L)) for k, t in enumerate(tau))/(2*np.pi)
    lo, hi = 1e-9, 1.0
    while f(hi) > 0: hi *= 2
    for _ in range(80):
        mid = (lo + hi)/2
        lo, hi = (mid, hi) if f(mid) > 0 else (lo, mid)
    return lo

rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
worst = 0
for trial in range(int(sys.argv[2]) if len(sys.argv) > 2 else 20):
    N = rng.choice([2, 3, 4]); K = rng.integers(2, 9)
    r = rng.normal(0, 2, (N, K)); tau = rng.dirichlet(np.ones(K))*2*np.pi
    r -= (r @ tau/(2*np.pi))[:, None] + rng.uniform(0.05, 1.0, (N, 1))     # all sinks
    if (r.max(0) @ tau) <= 0: continue                                        # chi > 0
    A = rng.uniform(0, 1, (N, N)); A = (A + A.T)/2; np.fill_diagonal(A, 0); L = A - np.diag(A.sum(1))
    ms = mstar(r, tau, L); grid = np.linspace(0, ms, 41)[1:-1]
    w = np.array([omc(r, tau, L, m) for m in grid])
    d2 = w[2:] - 2*w[1:-1] + w[:-2]
    rel = d2.max()/w.max()
    worst = max(worst, rel)
    if rel > 1e-6:
        print(f"trial {trial} N={N} K={K}: positive second difference {rel:.2e} at m/m*={grid[1+d2.argmax()]/ms:.3f}")
print(f"max relative positive second difference: {worst:.2e}")
