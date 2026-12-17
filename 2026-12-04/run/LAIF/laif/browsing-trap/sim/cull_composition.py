"""Corollary 2: which herbivore cull shifts the tree composition towards which species.
Herbivore: 3 stages, fecundity regulated by summer forage G = 1 - a.x (trophic-cascade/sim/hydra.py), cull h on
the cut stage 2. Each herbivore stage c is a browser group with browse level Psi_c = q_c x_c (no satiation).
Two tree species on random stage graphs (general_model.rand_species). Prediction:
d log(R0_j/R0_i)/dh has the sign of D_tot (1/E + U^a) - D_up, D_c = (Lbar_jc - Lbar_ic) Psi_c, D_up = D_1."""
import os, sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from general_model import rand_species, P, Lbar

def herb(p, h):
    k1, k2, d1, d2, d3, f2, f3, a = p
    v = np.array([1/(k1 + d1), 0, 0]); v[1] = k1*v[0]/(k2 + d2 + h); v[2] = k2*v[1]/d3
    G = 1/(f2*v[1] + f3*v[2])
    if not 0 < G < 1: return None
    return (1 - G)/(a @ v)*v, G, v

rng = np.random.default_rng(11); agree = dis = flips = 0; relerr = []
while agree + dis < 600:
    p = (*np.exp(rng.uniform(np.log(0.05), np.log(2), 5)), *np.exp(rng.uniform(0, 3, 2)), rng.uniform(0, 1, 3))
    r0 = herb(p, 0.0)
    if r0 is None: continue
    x, G, v = r0; a = p[7]; q = rng.uniform(0, 2, 3)
    sp = [rand_species(rng, rng.integers(2, 6), 3) for _ in range(2)]
    logrho = lambda h: np.log(P(sp[1], q*herb(p, h)[0])) - np.log(P(sp[0], q*herb(p, h)[0]))
    eps = 1e-6; num = (logrho(eps) - logrho(-eps))/(2*eps)
    Psi = q*x; D = (Lbar(sp[1], Psi) - Lbar(sp[0], Psi))*Psi
    crit = D.sum()*(G/(1 - G) + a[0]*v[0]/(a @ v)) - D[0]
    exact = crit/(p[1] + p[3])                  # -dlog(lambda)/dh = 1/(k2 + d2)
    if abs(num) < 1e-7: continue
    relerr.append(abs(num - exact)/abs(num))
    ok = np.sign(num) == np.sign(crit); agree += ok; dis += not ok
    flips += np.sign(crit) != np.sign(D.sum())  # cull favours the less exposed species overall
print(f"cull composition: agree {agree}, disagree {dis}, reversals {flips}, max rel err {max(relerr):.1e}")
assert dis == 0 and max(relerr) < 1e-4 and flips > 10
