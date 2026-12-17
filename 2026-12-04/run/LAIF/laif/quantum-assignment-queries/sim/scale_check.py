"""Check of the combinatorial skeleton of Theorem 2 (scaling, truncation, rounding, completion).
Checks with asserts, per scale: OPT(r) <= n; theta-rounding of a fractional near-optimal dual of the
truncated problem gives an integral optimal dual that is feasible for the untruncated r; the truncated
optimum has <= n/C edges at the cap; warm-started Hungarian completion needs <= n/C augmentations and
ends at the true optimum. The cutting plane itself is NOT simulated (its outputs are replaced by exact ones).
"""
import math, random, sys
import numpy as np
from scipy.optimize import linear_sum_assignment

def hungarian(r, match_u, y):
    """Successive shortest paths from (matching, feasible integral dual, matched edges tight). Returns #augmentations."""
    n = len(r); INF = float("inf")
    match_v = [-1] * n
    for u, v in enumerate(match_u):
        if v >= 0:
            assert r[u][v] == y[u] + y[n + v]; match_v[v] = u
    for u in range(n):
        for v in range(n): assert y[u] + y[n + v] <= r[u][v]
    aug = 0
    while -1 in match_u:
        dU = [0 if match_u[u] < 0 else INF for u in range(n)]; dV = [INF] * n; pv = [-1] * n
        doneU = [False] * n; doneV = [False] * n
        while True:   # Dijkstra on the residual graph, reduced weights >= 0
            u = min((u for u in range(n) if not doneU[u]), key=lambda u: dU[u], default=None)
            v = min((v for v in range(n) if not doneV[v]), key=lambda v: dV[v], default=None)
            if u is not None and (v is None or dU[u] <= dV[v]) and dU[u] < INF:
                doneU[u] = True
                for w in range(n):
                    if match_u[u] != w and dU[u] + r[u][w] - y[u] - y[n + w] < dV[w]:
                        dV[w] = dU[u] + r[u][w] - y[u] - y[n + w]; pv[w] = u
            elif v is not None and dV[v] < INF:
                doneV[v] = True
                if match_v[v] < 0: end = v; break
                dU[match_v[v]] = dV[v]
            else: raise AssertionError("no augmenting path")
        D = dV[end]
        for u in range(n): y[u] += D - min(dU[u], D)
        for v in range(n): y[n + v] -= D - min(dV[v], D)
        v = end
        while v >= 0:
            u = pv[v]; nxt = match_u[u]; match_u[u] = v; match_v[v] = u; v = nxt
        aug += 1
        for u in range(n):
            assert r[u][match_u[u]] == y[u] + y[n + match_u[u]] if match_u[u] >= 0 else True
            for v in range(n): assert y[u] + y[n + v] <= r[u][v]
    return aug

def solve_scale(r, C, rng):
    n = len(r)
    rt = [[min(x, C) for x in row] for row in r]
    # stand-in for the cutting plane: exact optimum of the truncated problem + a fractional feasible dual
    y0 = [0] * (2 * n); m0 = [-1] * n; hungarian(rt, m0, y0)
    opt_t = sum(rt[u][m0[u]] for u in range(n)); assert sum(y0) == opt_t
    s = rng.random() * 3; eps = 0.49 / (2 * n)
    yf = [y0[u] + s - eps * rng.random() for u in range(n)] + [y0[n + v] - s - eps * rng.random() for v in range(n)]
    assert sum(yf) > opt_t - 0.5
    ok = None
    for th in sorted({(1 - (z % 1)) % 1 for z in yf[:n]} | {z % 1 for z in yf[n:]} | {0.0}):
        for t in (th, min(th + 1e-9, 0.999999)):
            yr = [math.floor(z + t) for z in yf[:n]] + [math.ceil(z - t) for z in yf[n:]]
            assert all(yr[u] + yr[n + v] <= rt[u][v] for u in range(n) for v in range(n))   # feasible for EVERY theta
            if sum(yr) == opt_t: ok = yr
    assert ok is not None, "rounding failed"
    heavy = [u for u in range(n) if rt[u][m0[u]] >= C]
    assert len(heavy) * C <= opt_t
    m1 = [(-1 if u in heavy else m0[u]) for u in range(n)]
    aug = hungarian(r, m1, ok)
    assert aug == len(heavy)
    return m1, ok, len(heavy), opt_t

def run(n, W, C, fam, seed):
    rng = random.Random(seed); b = max(1, W.bit_length())
    if fam == "random": c = [[rng.randrange(W + 1) for _ in range(n)] for _ in range(n)]
    elif fam == "sum":
        a = [rng.randrange(W // 2 + 1) for _ in range(n)]; z = [rng.randrange(W // 2 + 1) for _ in range(n)]
        c = [[a[u] + z[v] + rng.randrange(2) for v in range(n)] for u in range(n)]
    else:  # planted chain: forces long dual moves
        c = [[(0 if u == v else (1 if v == (u + 1) % n else W)) + rng.randrange(1 + W // 4) * (abs(u - v) > 1) for v in range(n)] for u in range(n)]
    y = [0] * (2 * n); prev = 0; maxheavy = 0
    for i in range(1, b + 1):
        ci = [[x >> (b - i) for x in row] for row in c]
        y = [2 * z for z in y]
        r = [[ci[u][v] - y[u] - y[n + v] for v in range(n)] for u in range(n)]
        assert min(map(min, r)) >= 0
        ru, rv = linear_sum_assignment(np.array(r)); optr = int(np.array(r)[ru, rv].sum())
        assert optr <= n, (optr, n)
        m, dy, h, _ = solve_scale(r, C, rng); maxheavy = max(maxheavy, h)
        assert h <= n // C or h * C <= n
        y = [y[k] + dy[k] for k in range(2 * n)]
        assert sum(ci[u][m[u]] for u in range(n)) == sum(y) == 2 * prev + optr
        prev = sum(y)
    ru, rv = linear_sum_assignment(np.array(c)); assert prev == int(np.array(c)[ru, rv].sum())
    return maxheavy

if __name__ == "__main__":
    tot = 0
    for n in (6, 13, 24, 40):
        C = max(1, round(n ** (2 / 3)))
        for fam in ("random", "sum", "chain"):
            for W in (1, 7, 1000, 10 ** 6):
                for seed in range(3):
                    h = run(n, W, C, fam, seed); tot += 1
        print("n", n, "C", C, "ok")
    print("all", tot, "instances passed")
