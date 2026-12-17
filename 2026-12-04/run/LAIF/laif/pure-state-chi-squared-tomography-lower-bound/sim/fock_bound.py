"""Pure-state Bures chi^2 tomography: exact Bayes-risk minimum over Fock occupations N (sum n) and diagonal sigma of
R = 2 mu [sum_ij (1+N_i)(1+N_j)/(s_i+s_j) + sum_i (1+N_i)/(2 s_i)] - 1, mu = 1/((n+d)(n+d+1)),
against the closed-form bound [2n(d-1)^1.5 - d(d+1)]/((n+d)(n+d+1)). Also checks the moment identity by Monte Carlo
for phi = e_1^{(x)n} (posterior density ~ |w_1|^{2n})."""
import itertools, numpy as np
from scipy.optimize import minimize
def R_of(N, s, n, d):
    a = 1.0 + np.asarray(N, float); mu = 1/((n+d)*(n+d+1))
    return 2*mu*((np.outer(a, a)/(s[:, None] + s[None, :])).sum() + (a/(2*s)).sum()) - 1
def best_sigma(N, n, d):
    best = np.inf
    for x0 in (np.ones(d)/d, (1.0 + np.asarray(N, float))/(n + d)):
        f = lambda z: R_of(N, np.exp(z)/np.exp(z).sum(), n, d)
        r = minimize(f, np.log(x0), method='BFGS', options={'gtol': 1e-10, 'maxiter': 5000}); best = min(best, r.fun)
    return best
def occupations(n, d, cap=10):
    # all partitions of n into at most d parts (sigma optimized, so order is irrelevant)
    def rec(m, k, mx):
        if k == 0: 
            if m == 0: yield []
            return
        for x in range(min(m, mx), -1, -1):
            for rest in rec(m - x, k - 1, x): yield [x] + rest
    out = list(rec(n, d, n)); return out if len(out) <= cap else out[:cap]
rng = np.random.default_rng(0)
for d in (2, 3, 4, 6):
    for n in (d, 4*d, 16*d):
        vals = [(best_sigma(N, n, d), N) for N in occupations(n, d)]
        Rmin, Nst = min(vals, key=lambda t: t[0])
        bnd = (2*n*(d-1)**1.5 - d*(d+1))/((n+d)*(n+d+1))
        assert Rmin >= bnd - 1e-9, (d, n, Rmin, bnd)
        print(f"d={d:2d} n={n:4d} Rmin={Rmin:.5f} at N={Nst[:3]}.. bound={bnd:.5f} ratio={Rmin/max(bnd,1e-12):.3f} Rmin*n/d^1.5={Rmin*n/d**1.5:.3f}", flush=True)
# Monte Carlo check of m_ij for phi = e_1^{(x)n}: w ~ density |w_1|^{2n} on the sphere = Dirichlet(n+1,1,...,1) on |w_i|^2
d, n = 5, 7; p = rng.dirichlet([n+1] + [1]*(d-1), size=400000)
m = np.einsum('ki,kj->ij', p, p)/len(p); N = np.array([n] + [0]*(d-1)); a = 1 + N
pred = (np.outer(a, a) + np.diag(a))/((n+d)*(n+d+1)); assert np.allclose(m, pred, atol=3e-4), (m, pred)
print("moment identity m_ij = <(1+N_i)(1+N_j) + delta_ij (1+N_i)>/((n+d)(n+d+1)) ok; all asserts passed")
