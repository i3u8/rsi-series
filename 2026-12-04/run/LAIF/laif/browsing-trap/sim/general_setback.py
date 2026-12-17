"""Browsing that sets a sapling back to a lower stage instead of killing it: log-convexity of P can fail.
Run: python general_setback.py"""
import numpy as np
from general_model import rand_species

def Pset(G0, pi, S, al, r, x):
    """Escape probability when a browse event in stage c moves the sapling to stage d w.p. S[c, d], else kills."""
    return al @ np.linalg.solve(-(G0 - x * np.diag(pi) @ (np.eye(len(pi)) - S)), r)

# Explicit example: stage 1 (unbrowsed, growth 9, death 1), stage 2 (growth 1), stage 3 (escape 1);
# browsing in stages 2 and 3 (pi = 1) sets back to stage 1. Then 1/P = (1 + 0.2 x + 0.1 x^2)/0.9.
G0 = np.array([[-10., 9, 0], [0, -1, 1], [0, 0, -1]]); pi = np.array([0., 1, 1]); r = np.array([0., 0, 1])
S = np.array([[0., 0, 0], [1, 0, 0], [1, 0, 0]]); al = np.array([1., 0, 0])
p = lambda x: Pset(G0, pi, S, al, r, x)
for x in (0.0, 0.3, 1.0, 2.5):
    assert np.isclose(p(x), 0.9 / (1 + 0.2 * x + 0.1 * x * x))
d = 1e-3
d2log = (np.log(p(2 * d)) - 2 * np.log(p(d)) + np.log(p(0))) / d ** 2
assert abs(d2log + 0.16) < 1e-2                    # (log P)''(0) = -0.16 < 0: log P strictly concave at 0
assert p(0.5) > np.sqrt(p(0) * p(1))               # midpoint form: log-convexity fails
assert all(p(x + 0.1) < p(x) for x in np.arange(0, 5, 0.1))   # P is still decreasing here
assert 0.5 * (p(0) + p(0.4)) < p(0.2)              # P itself concave near 0: variability lowers E[P]
assert 0.5 * (p(0) + p(8.0)) > p(4.0)              # and convex at high browse levels

# Random stage graphs with setback: how often log-convexity or monotonicity fails
rng = np.random.default_rng(3); nconv = ninc = 0; T = 2000
for _ in range(T):
    k = int(rng.integers(2, 6)); sp = rand_species(rng, k, 1)
    S = np.zeros((k, k))
    for c in range(1, k):
        S[c, rng.integers(0, c)] = rng.uniform(0.3, 1.0)        # set back to a lower stage w.p. S, killed otherwise
    xs = np.linspace(0, 6, 61)
    lp = np.log([Pset(sp["G0"], sp["pi"][:, 0], S, sp["al"], sp["r"], x) for x in xs])
    nconv += (lp[2:] - 2 * lp[1:-1] + lp[:-2]).min() < -1e-9
    ninc += np.diff(lp).max() > 1e-9
    lk = np.log([Pset(sp["G0"], sp["pi"][:, 0], 0 * S, sp["al"], sp["r"], x) for x in xs])   # killing only
    assert (lk[2:] - 2 * lk[1:-1] + lk[:-2]).min() > -1e-9 and np.diff(lk).max() < 1e-12
assert nconv > 0 and ninc > 0
print(f"general_setback: log-convexity fails in {nconv}/{T}, P increases somewhere in {ninc}/{T} random setback graphs")
