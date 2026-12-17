"""Corollary 3: cull class and tree composition when the herbivore also feeds on the saplings (closed loop).
Herbivore: 3 stages, cut stage 2 (cull h), x = B v. Fecundity f_j G Q(Z_S), G = 1 - a.x (summer forage),
Q(Z) = Z/(Z + K) with Z_S = kap.n the sapling forage of a resident tree monoculture on a random stage graph.
Browse levels Psi_c = q_c x_c. On the tree branch s = 1/(R P(Psi)), C = 1 - s, n = f C s N^T al.
Prediction: with stage elasticities eta_{l,c} = dlog Z_l/dlog x_c, E_c = -sum_l eps_l eta_{l,c}, E = sum E_c,
U = E_1/E, D_c = (Lbar_jc - Lbar_ic) Psi_c: d log(R0_j/R0_i)/dh has the sign of D.sum() (1/E + U) - D_1."""
import os, sys
import numpy as np
from scipy.optimize import brentq
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from general_model import rand_species, P, Lbar, Nmat

def tree(sp, R, f, kap, Psi):
    s = 1/(R*P(sp, Psi))
    if not 0 < s < 1: return None
    n = f*(1 - s)*s*(Nmat(sp, Psi).T @ sp["al"])
    return s, kap @ n

def solve(p, h):
    k1, k2, d1, d2, d3, f2, f3, a, q, K, sp, R, f, kap = p
    v = np.array([1/(k1 + d1), 0, 0]); v[1] = k1*v[0]/(k2 + d2 + h); v[2] = k2*v[1]/d3
    def g(B):
        t = tree(sp, R, f, kap, q*B*v)
        if t is None: return -1.0
        return (f2*v[1] + f3*v[2])*(1 - B*(a @ v))*t[1]/(t[1] + K) - 1
    Bs = np.linspace(1e-6, 1/(a @ v), 400)[:-1]; gs = np.array([g(B) for B in Bs])
    idx = np.where(np.diff(np.sign(gs)) != 0)[0]
    if len(idx) != 1: return None                      # shortcut: unique equilibrium only
    B = brentq(g, Bs[idx[0]], Bs[idx[0] + 1], xtol=1e-14)
    return B*v, v

rng = np.random.default_rng(3); agree = dis = flips = 0; relerr = []; pos_fb = 0
while agree + dis < 300:
    sp = rand_species(rng, rng.integers(2, 5), 3); inv = rand_species(rng, rng.integers(2, 5), 3)
    p = (*np.exp(rng.uniform(np.log(0.05), np.log(2), 5)), *np.exp(rng.uniform(0, 3, 2)), rng.uniform(0, 1, 3),
         rng.uniform(0, 2, 3), rng.uniform(0.01, 1), sp, np.exp(rng.uniform(0, 3)), 1.0, rng.uniform(0, 1, sp["k"]))
    r = solve(p, 0.0)
    if r is None: continue
    x, v = r; a, q, K, R, f, kap = p[7], p[8], p[9], p[11], p[12], p[13]
    Psi = q*x; s, Z = tree(sp, R, f, kap, Psi); G = 1 - a @ x
    # eta_S,c = Psi_c [Lbar_c (1 - s/C) - kappa-weighted mean exposure of the forage]
    N = Nmat(sp, Psi); w = N.T @ sp["al"]
    exp_forage = np.array([kap @ (N.T @ np.diag(sp["pi"][:, c]) @ w) for c in range(3)])/(kap @ w)
    etaS = Psi*(Lbar(sp, Psi)*(1 - s/(1 - s)) - exp_forage)
    etaG = -a*x/G; epsS = K/(Z + K)
    Ec = -(etaG + epsS*etaS); E = Ec.sum()
    if E <= 0.05: continue                             # regulated equilibria only
    pos_fb += etaS.sum() > 0
    D = (Lbar(inv, Psi) - Lbar(sp, Psi))*Psi
    crit = D.sum()*(1/E + Ec[0]/E) - D[0]
    def lr(h):
        rr = solve(p, h)
        return np.log(P(inv, q*rr[0])) - np.log(P(sp, q*rr[0]))
    eps = 1e-6
    try: num = (lr(eps) - lr(-eps))/(2*eps)
    except TypeError: continue
    if abs(num) < 1e-6: continue
    relerr.append(abs(num - crit/(p[1] + p[3]))/abs(num))
    ok = np.sign(num) == np.sign(crit); agree += ok; dis += not ok
    flips += np.sign(crit) != np.sign(D.sum())
print(f"closed loop: agree {agree}, disagree {dis}, reversals {flips}, forage rising with browsing {pos_fb}, "
      f"max rel err {max(relerr):.1e}")
assert dis == 0 and max(relerr) < 1e-3 and flips > 5
