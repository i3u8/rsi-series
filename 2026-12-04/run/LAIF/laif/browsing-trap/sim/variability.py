"""Browsing that varies on a time scale between the sapling passage time and the canopy lifetime (trap.py, no
satiation, h = 0). A cohort escapes with probability P_i(D) = (g_i/(g_i + m + mu a pi_i D))^k, and the canopy averages
over cohorts, so species i has the long-run fitness R_i E[P_i(D)] with R_i = e f_i/mC_i, and the species with the
larger fitness wins. P is convex in D, and more so for the more palatable species, so variable browsing at the same
mean favours it. Check: a two-state browsing regime (0 and 2 Dbar, switching every T years) against ODE runs."""
import numpy as np
from scipy.integrate import solve_ivp
from trap import make

k, a, h, mu, m, e = 4, 1.0, 0.0, 1.0, 0.05, 0.05
f = np.array([2.0, 1.2]); g = np.array([0.8, 0.8]); mC = np.array([0.005, 0.005]); pi = np.array([1.0, 0.25])
P = lambda D: (g/(g + m + mu*a*pi*D))**k
Dbar = 0.6
fit_const = e*f/mC*P(Dbar); fit_var = e*f/mC*0.5*(P(0.0) + P(2*Dbar))
print("fitness, constant browsing: palatable %.3f unpalatable %.3f" % tuple(fit_const))
print("fitness, two-state browsing: palatable %.3f unpalatable %.3f" % tuple(fit_var))
rhs, S = make((f, g, mC, pi, k, a, h, mu, m, e))

def run(T_sw, variable, years=40000):
    Dt = (lambda t: 2*Dbar*((t // T_sw) % 2)) if variable else (lambda t: Dbar)
    y0 = np.r_[np.full(S*k, 0.1), 0.3, 0.3]
    sol = solve_ivp(lambda t, y: rhs(t, y, Dt(t)), (0, years), y0, method="LSODA", rtol=1e-7, atol=1e-11,
                    max_step=T_sw/8)
    return sol.y[-2:, -1]

Cc = run(40.0, False); Cv = run(40.0, True)
print("ODE, constant browsing: C palatable %.4f, unpalatable %.4f" % tuple(Cc))
print("ODE, two-state browsing every 40 years: C palatable %.4f, unpalatable %.4f" % tuple(Cv))
assert fit_const[1] > fit_const[0] and fit_var[0] > fit_var[1]     # the predicted winner reverses
assert Cc[1] > 0.1 and Cc[0] < 1e-3                                  # constant: unpalatable wins
assert Cv[0] > 0.1 and Cv[0] > 20*Cv[1]                              # variable, same mean: palatable wins

# random pairs: predicted winner (larger R E[P]) against the ODE, two-state browsing every 40 years
rng = np.random.default_rng(3); ok = bad = 0
for _ in range(40):
    f = np.exp(rng.uniform(0, np.log(4), 2)); g = rng.uniform(0.5, 1.0, 2); pi = np.exp(rng.uniform(np.log(0.2), np.log(2), 2))
    Dbar = rng.uniform(0.2, 1.0)
    P = lambda D: (g/(g + m + mu*a*pi*D))**k
    fv = e*f/mC*0.5*(P(0.0) + P(2*Dbar))
    if min(fv) < 1.2 or abs(np.log(fv[0]/fv[1])) < 0.2: continue
    rhs, S = make((f, g, mC, pi, k, a, h, mu, m, e)); C = run(40.0, True)
    win = int(C[1] > C[0]); ok += win == int(fv[1] > fv[0]); bad += win != int(fv[1] > fv[0])
print(f"random pairs, two-state browsing: predicted winner right {ok}, wrong {bad}")
assert bad == 0 and ok >= 10
