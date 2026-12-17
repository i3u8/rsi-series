"""Optimizes the four-piece colored scheme for Bin Packing (README.md, Theorem 3): pieces A (colored, restricted DP),
B (segment by Lemma 3), merge, C (segment, reversed), D (table, reversed). The coloring probability is bounded by
M intervals of A with red counts R_j; the prefix condition is checked at Q points per interval here (the rigorous
check with tangent bounds is sharp_verify.py)."""
import numpy as np, sys
from math import log2
from scipy.optimize import minimize

def H(x): return 0.0 if x <= 0 or x >= 1 else -x * log2(x) - (1 - x) * log2(1 - x)
def lC(n, k):
    if n <= 1e-15: return 0.0
    return n * H(min(max(k / n, 0.0), 1.0))
def g(r, i, j): return lC(r, i) + lC(1 - r, j)          # log2 C(rn, i n) C((1-r) n, j n) / n

def parts(x, M):
    a, b, c, r, rX, rA, l, T = x[:8]; return a, b, c, r, rX, rA, l, T, x[8:8 + M], x[8 + M:8 + 2 * M]

def terms(x, M, segcost=True):
    a, b, c, r, rX, rA, l, T, L, R = parts(x, M)
    d = 1 - a - b - c
    logp = sum(lC(Li, Ri) for Li, Ri in zip(L, R)) + lC(b, rX - rA) + lC(1 - a - b, r - rX) - lC(1, r)
    NX = lC(r, rX) + lC(1 - r, a + b - rX); NA = lC(rX, rA) + lC(a + b - rX, a - rA); NC = lC(1 - a - b, c)
    sb, sc = (b, c) if segcost else (0, 0)
    return dict(small=lC(1, min(max(b, c, d), 0.5)),   # table of all sets of size <= max(b, c, d)
                build=l - logp / 2, A=(NX + NA + sb) / 2 - logp / 2,
                C=(NX + NC + sc) / 2 - logp / 2, logp=logp, d=d)

def solve(M, x0, Q=40, segcost=True, iters=4000):
    cons = []
    add = lambda f: cons.append(dict(type="ineq", fun=f))
    for key in ("small", "build", "A", "C"):
        add(lambda x, key=key: x[7] - terms(x, M, segcost)[key])
    add(lambda x: np.sum(x[8:8 + M]) - x[0]); add(lambda x: x[0] - np.sum(x[8:8 + M]))
    add(lambda x: np.sum(x[8 + M:]) - x[5]); add(lambda x: x[5] - np.sum(x[8 + M:]))
    def prefix(x):
        a, b, c, r, rX, rA, l, T, L, R = parts(x, M); out = []; I = J = 0.0
        for Li, Ri in zip(L, R):
            for q in range(1, Q + 1):
                z = q / Q; out.append(l - g(r, I + z * Ri, J + z * (Li - Ri)))
            I += Ri; J += Li - Ri
        return np.array(out)
    add(prefix)
    add(lambda x: np.r_[x[1:3], 1 - x[0] - x[1] - x[2] - 1e-4, x[8:8 + M] - x[8 + M:], x[8 + M:] - 1e-7,
                        x[4] - x[5], x[3] - x[4], (x[0] + x[1] - x[4]) - (x[0] - x[5]),     # blue of A <= blue of X
                        (1 - x[3]) - (x[0] + x[1] - x[4]), x[1] - (x[4] - x[5]), (1 - x[0] - x[1]) - (x[3] - x[4])])
    return minimize(lambda x: x[7], x0, method="SLSQP", constraints=cons, options=dict(maxiter=iters, ftol=1e-14))

def start(M, a, b, c, r, rX, rA, l, T, dens_profile=None):
    L = np.full(M, a / M); R = L * (rA / a)
    return np.r_[a, b, c, r, rX, rA, l, T, L, R]

if __name__ == "__main__":
    M = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    rng = np.random.default_rng(0); best = None
    k = 1e-5
    seeds = [(35051*k, 22752*k, 22752*k, 60606*k, 20873*k, 4952*k, .558, .8)]
    for _ in range(40):
        a = rng.uniform(.3, .8); b = rng.uniform(0, .2); c = rng.uniform(0, .2)
        if a + b + c > .97: continue
        r = rng.uniform(.2, .9); rX = r * rng.uniform(.2, .9); rA = rX * rng.uniform(.1, .9)
        seeds.append((a, b, c, r, rX, rA, rng.uniform(.5, .8), .85))
    for sd in seeds:
        res = solve(M, start(M, *sd))
        t = terms(res.x, M)
        ok = res.success and max(t[k_] for k_ in ("small", "build", "A", "C")) <= res.x[7] + 1e-7
        if ok and (best is None or res.x[7] < best.x[7]): best = res
    x = best.x; t = terms(x, M)
    print("M", M, "base", 2 ** x[7], "terms", {k_: round(2 ** v, 5) for k_, v in t.items() if k_ in ("small", "build", "A", "C")})
    print("a b c r rX rA l:", np.round(x[:7], 5), "d", round(t["d"], 5))
    print("L", np.round(x[8:8 + M], 5), "R", np.round(x[8 + M:], 5))
    np.save(f"sharp_opt_M{M}.npy", x)
