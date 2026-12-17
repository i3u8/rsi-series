"""Hydra effect in a reproduction-regulated stage-structured population (3 stages, cut at stage 2).
x1' = G (f2 x2 + f3 x3) - (k1 + d1) x1,  x2' = k1 x1 - (k2 + d2 + h) x2,  x3' = k2 x2 - d3 x3,  G = 1 - a.x.
Corollary of Theorem 1: a small cull on stage 2 raises the weighted density w.x iff U^w - U^a > 1/E = G/(1 - G),
with U the share of w.v (resp. a.v) done by stage 1, v the residence times per newborn."""
import numpy as np

def equilibrium(p, h):
    k1, k2, d1, d2, d3, f2, f3, a = p
    v = np.array([1/(k1 + d1), 0, 0]); v[1] = k1*v[0]/(k2 + d2 + h); v[2] = k2*v[1]/d3
    G = 1/(f2*v[1] + f3*v[2])                       # R0 = G (f2 v2 + f3 v3) = 1
    if not 0 < G < 1: return None
    B = (1 - G)/(a @ v); return B*v, G, v           # G = 1 - a.x with x = B v

rng = np.random.default_rng(5); agree = dis = hydra = 0
for _ in range(4000):
    p = (*np.exp(rng.uniform(np.log(0.05), np.log(2), 5)), *np.exp(rng.uniform(0, 3, 2)), rng.uniform(0, 1, 3))
    r0, r1 = equilibrium(p, 0.0), equilibrium(p, 1e-6)
    if r0 is None or r1 is None: continue
    x, G, v = r0; a = p[7]
    for w in (np.ones(3), np.r_[1.0, 0, 0], np.r_[0, 1.0, 1.0]):
        pred = w[0]*v[0]/(w @ v) - a[0]*v[0]/(a @ v) > G/(1 - G)
        up = w @ r1[0] > w @ x; hydra += up
        agree += up == pred; dis += up != pred
print(f"hydra criterion: agree {agree}, disagree {dis}, hydra cases {hydra}")
assert dis == 0 and hydra > 50
