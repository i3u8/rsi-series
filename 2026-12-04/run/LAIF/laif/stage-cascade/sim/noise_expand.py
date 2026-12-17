"""Second-order small-noise expansion of the long-run mean of the saplings in the annual model of noise_sign.py.
x_{t+1} = F(x_t) + (xi_t - 1) g(x_t), xi = exp(sigma Z - sigma^2/2).  At a stable fixed point x* with A = DF(x*):
  E[x] = x* + sigma^2 (I - A)^{-1} (1/2) sum_k e_k tr(H_k C) + O(sigma^3),   C = A C A^T + g g^T,
H_k the Hessian of F_k.  S is linear in x, so E[S] = S* + sigma^2 S_2.  A cull changes the sign of dE[S] at
sigma_c^2 = -dS*/dS_2.  Checked against Monte Carlo (common random numbers)."""
import numpy as np
from scipy.optimize import fsolve
from scipy.linalg import solve_discrete_lyapunov
from noise_sign import mean_S

P = [2.519, 3.4317, 0.5948, 0.6724, 0.9599, 1.1827, 0.4183]    # a, f, sJ, sA, k, bJ, bA

def Fdet(x, h, xi=1.0):
    a, f, sJ, sA, k, bJ, bA = P; J, A = x; S = 1 - bJ*J - bA*A
    return np.array([f*(1 - a*A)*xi*A + sJ*(1 - k*S)*J, sA*(1 - h)*A + sJ*k*S*J])

def expand(h, e=1e-4):
    x = np.array([0.1, 0.1])
    for _ in range(5000): x = Fdet(x, h)          # settle on the attracting fixed point
    x = fsolve(lambda z: Fdet(z, h) - z, x, xtol=1e-14)
    D = np.array([(Fdet(x + e*v, h) - Fdet(x - e*v, h))/(2*e) for v in np.eye(2)]).T
    assert max(abs(np.linalg.eigvals(D))) < 1
    g = Fdet(x, h, 2.0) - Fdet(x, h, 1.0)
    C = solve_discrete_lyapunov(D, np.outer(g, g))
    Hq = np.zeros(2)                                   # (1/2) tr(H_k C) by second differences
    for i in range(2):
        for j in range(2):
            ei, ej = np.eye(2)[i]*e, np.eye(2)[j]*e
            Hij = (Fdet(x+ei+ej, h) - Fdet(x+ei-ej, h) - Fdet(x-ei+ej, h) + Fdet(x-ei-ej, h))/(4*e*e)
            Hq += 0.5*Hij*C[i, j]
    y2 = np.linalg.solve(np.eye(2) - D, Hq)
    bJ, bA = P[5], P[6]
    return 1 - bJ*x[0] - bA*x[1], -(bJ*y2[0] + bA*y2[1])

if __name__ == "__main__":
    (S0, a0), (S1, a1) = expand(0.0), expand(0.02)
    dS, dS2 = S1 - S0, a1 - a0
    sc = np.sqrt(-dS/dS2) if dS*dS2 < 0 else np.nan
    print(f"dS* = {dS:+.5f}, dS_2 = {dS2:+.5f}, predicted sigma_c = {sc:.3f}")
    assert 0.1 < sc < 0.2                        # noise_flip.py: the sign changes between sigma = 0.1 and 0.2
    rng = np.random.default_rng(7); T = 400000
    for sig in (0.05, 0.1):
        Z = rng.standard_normal(T)
        mc = [mean_S(P + [sig], h, Z) for h in (0.0, 0.02)]
        print(f"sigma={sig}: E[S] MC {mc[0]:.5f} vs expansion {S0 + sig**2*a0:.5f};  dE[S] MC {mc[1]-mc[0]:+.5f} vs {dS + sig**2*dS2:+.5f}")
        assert abs(mc[1] - mc[0] - dS - sig**2*dS2) < 0.1*sig**2*abs(dS2) + 2e-4
