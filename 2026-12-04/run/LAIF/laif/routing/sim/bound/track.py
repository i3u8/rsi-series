"""Tracking check: piecewise constant demand (phases at 0.9, 0.4, 0.8 of the largest multiple feasible under rho C).
Total time of all vehicles (integral of the number in system) against sum over phases of OPT_C(G, d_j) x length
(the DSO lower bound up to vehicles in system at the phase ends) and against the stationary bound tau.x*_j.
Run: python track.py PHASE_STEPS [seed ...]
"""
import sys
import numpy as np
from check import layered, lp_opt, lp_opt_feasible, prices, queue_sim, p_theta

theta, rho, s, dt, U = 5.0, 0.95, 0.05, 0.05, 4
P = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
for seed in [int(a) for a in sys.argv[2:]] or [1, 2]:
    n, t, E, tau, C, d0 = layered(4, 4, np.random.default_rng(seed))
    lo, hi = 0.0, 50.0
    for _ in range(40):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if lp_opt_feasible(n, t, E, rho * C, mid * d0) else (lo, mid)
    fr = [0.9, 0.4, 0.8]
    ds = [f * lo * d0 for f in fr]
    ins, q = queue_sim(n, t, E, tau, C, ds[0], theta, rho, s, dt, P * len(fr), U, dem=lambda k: ds[min(k // P, len(fr) - 1)])
    ours = ins.sum() * dt
    dso = sum(lp_opt(n, t, E, tau, C, d) for d in ds) * P * dt
    stat = sum(tau @ p_theta(n, t, E, tau, C, d, theta, rho)[0] for d in ds) * P * dt
    per = [ins[j * P:(j + 1) * P].sum() * dt / (lp_opt(n, t, E, tau, C, ds[j]) * P * dt) for j in range(len(fr))]
    assert q.max() < 1e-6, (seed, q.max())
    print(f"seed {seed} phase {P * dt:.0f} min: total {ours:.1f}, stationary bound {stat:.1f}, DSO bound {dso:.1f}, "
          f"ratio {ours / dso:.3f}, per phase {' / '.join(f'{r:.3f}' for r in per)}, end queue {q.max():.1e}")
