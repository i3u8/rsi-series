"""Two herbivore species (juvenile J, adult A), two shared forage regulators G1, G2, browsed saplings S.
J_s' = f_s (c_s1 G1 + c_s2 G2) A_s - (k_s S + dJ_s) J_s,  A_s' = k_s S J_s - (dA_s + h_s) A_s,
G_l = 1 - sum_s a_ls . x_s / r_l,  S = 1 - sum_s b_s . x_s.
Check of the web formula: a small cull on the adults of species 1 lowers S iff
  w^T M^{-1} e_1 + w^T M^{-1} K (Theta o U)_1 - w_1 U^b_1 < 0,   M = K Theta,  K = -eps diag(eta)."""
import sys
import numpy as np
from scipy.optimize import fsolve

def F(y, P, h):
    x = y[:4].reshape(2, 2); S = y[4]; f, c, k, dJ, dA, a, b = P
    G = 1 - np.einsum('lsi,si->l', a, x)
    out = []
    for s in range(2):
        J, A = x[s]
        out += [f[s]*(c[s] @ G)*A - (k[s]*S + dJ[s])*J, k[s]*S*J - (dA[s] + h[s])*A]
    return out + [S - (1 - np.einsum('si,si->', b, x))]

def solve(P, h, rng):
    sols = []
    for _ in range(40):
        y, _, ok, _ = fsolve(F, np.r_[np.exp(rng.uniform(-3, 0, 4)), rng.uniform(0.1, 1)], args=(P, h), full_output=True)
        x = y[:4].reshape(2, 2)
        if ok != 1 or np.any(y <= 1e-9) or max(abs(np.array(F(y, P, h)))) > 1e-11: continue
        if np.any(1 - np.einsum('lsi,si->l', P[5], x) <= 0) or y[4] >= 1: continue
        if not any(np.allclose(y, z, rtol=1e-7) for z in sols): sols.append(y)
    return sols

def jac(fun, z):
    return np.array([(fun(z + 1e-7*e) - fun(z - 1e-7*e))/2e-7 for e in np.eye(len(z))]).T

rng = np.random.default_rng(int(sys.argv[1])); agree = dis = rev = flip_unstr = skip = 0
for _ in range(int(sys.argv[2])):
    U = lambda lo, hi, n=None: np.exp(rng.uniform(np.log(lo), np.log(hi), n))
    P = (U(1, 20, 2), rng.uniform(0, 1, (2, 2)), U(0.3, 4, 2), U(0.02, 0.4, 2), U(0.02, 0.4, 2),
         rng.uniform(0, 1.5, (2, 2, 2)) * (rng.uniform(size=(2, 2, 2)) < 0.7), rng.uniform(0, 1.5, (2, 2)))
    s0 = solve(P, np.zeros(2), rng)
    if len(s0) != 1: skip += 1; continue
    y = s0[0]; x = y[:4]; S = y[4]; f, c, k, dJ, dA, a, b = P
    Jx = jac(lambda z: np.array(F(np.r_[z, 1 - np.einsum('si,si->', b, z.reshape(2, 2))], P, np.zeros(2))[:4]), x)
    Hx = jac(lambda z: np.array(F(np.r_[z, S], P, np.zeros(2))[:4]), x)
    if max(np.linalg.eigvals(Jx).real) > -1e-9 or max(np.linalg.eigvals(Hx).real) > -1e-9: skip += 1; continue
    X = x.reshape(2, 2); G = 1 - np.einsum('lsi,si->l', a, X)
    eps = c*G / (c @ G)[:, None]                          # eps[s,l] = dlog F_s / dlog G_l
    eta = -(1 - G)/G
    load = np.einsum('lsi,si->ls', a, X); Theta = load / load.sum(1, keepdims=True)
    Ua = a[:, :, 0]*X[None, :, 0] / np.where(load > 0, load, 1)  # upstream (juvenile) share, cut at adults
    K = -eps*eta[None, :]; M = K @ Theta
    bl = (b*X).sum(1); w = bl/bl.sum(); Ub1 = b[0, 0]*X[0, 0]/bl[0]
    e1 = np.r_[1.0, 0.0]; Mi = np.linalg.solve(M, e1); unstr = w @ Mi
    resp = unstr + w @ np.linalg.solve(M, K @ (Theta[:, 0]*Ua[:, 0])) - w[0]*Ub1
    s1 = solve(P, np.r_[1e-5, 0.0], rng)
    if len(s1) != 1: skip += 1; continue
    down = s1[0][4] < S; rev += down
    agree += down == (resp < 0); dis += down != (resp < 0); flip_unstr += (unstr < 0) != (resp < 0)
print(f"web, 2 species x 2 stages, 2 regulators: agree {agree}, disagree {dis}, S lowered {rev}, "
      f"structured sign differs from unstructured {flip_unstr}, skipped {skip}")
assert dis == 0 and agree > 100   # run: web.py 2 3000
