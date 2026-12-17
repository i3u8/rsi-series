"""Checks of the inequality chain in the probability version (pure-state Bures chi^2 tomography).
For p on the simplex and sigma (k = argmax, delta = 1 - sigma_k, B = rest, s = p(B)):
 (a) L = 2 sum p_i p_j/(s_i+s_j) - 1 >= delta/(1-delta);
 (b) L >= 2s - 3s^2 + delta (1-s)^2 + 2 P_B,  P_B = sum_{i,j in B} p_i p_j/(s_i+s_j);
 (c) P_B >= s^3/(2 sum_B p_i s_i) and P_B >= s^2/(2 delta);
 (d) coupling: for p = G/T with G_i = E_i + Gamma(N_i), P_B >= (sum_B E)^3/(2 T^2 sum_B E_i s_i).
Then a Monte Carlo estimate of max over a few sigma of P_{Dir(N+1)}(L <= eps) at n = (d-1)^1.5/(11.4 eps) - d."""
import numpy as np
rng = np.random.default_rng(1)
def L_of(p, s): return 2*(np.outer(p, p)/(s[:, None] + s[None, :])).sum() - 1
for _ in range(20000):
    d = rng.integers(3, 12); p = rng.dirichlet(rng.uniform(0.2, 3, d)); s = rng.dirichlet(rng.uniform(0.2, 3, d))
    k = s.argmax(); de = 1 - s[k]; B = np.arange(d) != k; sB = p[B].sum()
    PB = (np.outer(p[B], p[B])/(s[B][:, None] + s[B][None, :])).sum(); L = L_of(p, s)
    assert L >= de/(1-de) - 1e-12
    assert L >= 2*sB - 3*sB**2 + de*(1-sB)**2 + 2*PB - 1e-12
    assert PB >= sB**3/(2*(p[B]*s[B]).sum()) - 1e-12 and PB >= sB**2/(2*de) - 1e-12
    N = rng.integers(0, 4, d); E = rng.exponential(size=d); G = E + np.array([rng.gamma(x) if x else 0 for x in N]); T = G.sum()
    pp = G/T; PBc = (np.outer(pp[B], pp[B])/(s[B][:, None] + s[B][None, :])).sum()
    assert PBc >= E[B].sum()**3/(2*T**2*(E[B]*s[B]).sum()) - 1e-12
print("chain (a)-(d) ok on 20000 random instances")
for d, eps in ((20, 0.05), (40, 0.02), (80, 0.01)):
    n = int((d-1)**1.5/(11.4*eps) - d); worst = 0
    for name, N in (("product", [n] + [0]*(d-1)), ("split", [n//2, n - n//2] + [0]*(d-2))):
        a = np.array(N) + 1.0
        for de in (eps/4, eps/2, eps):
            s = np.full(d, de/(d-1)); s[0] = 1 - de
            P = rng.dirichlet(a, size=4000); ok = np.mean([L_of(x, s) <= eps for x in P]); worst = max(worst, ok)
    assert worst < 1/3
    print(f"d={d} eps={eps} n={n}: max success over tried (N, sigma) {worst:.3f} < 1/3")
print("all asserts passed")
