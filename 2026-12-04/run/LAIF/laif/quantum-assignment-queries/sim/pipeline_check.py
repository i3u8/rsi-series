"""Monte Carlo simulation of the whole pipeline of Theorems 1 and 2 (scaling, CP(C) with the Gibbs
measure sampled by vectorised hit-and-run, extraction, theta-rounding, Hungarian completion).
shortcut: Gibbs means/quantiles are MC estimates (not exact), so mean-feasibility is checked with a tolerance.
"""
import math, random, sys, os
import numpy as np
from scipy.optimize import linear_sum_assignment
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from scale_check import hungarian
BETA = 0.15

class Sampler:
    def __init__(s, n, B, rng, M=128):
        s.n, s.B, s.rng, s.M = n, B, rng, M
        d = 2 * n
        rows = [np.eye(d)[w] for w in range(d)]
        for u in range(n):
            for v in range(n):
                a = np.zeros(d); a[u] = 1; a[n + v] = 1; rows.append(a)
        s.A = np.array(rows); s.Y = np.full((M, d), -1.0)
    def b(s, kappa): return np.concatenate([np.full(2 * s.n, float(s.B)), kappa.reshape(-1).astype(float)])
    def repair(s, kappa):   # body is down-closed in y: push violating chains down
        n = s.n
        for u in range(n):
            for v in range(n):
                ex = s.Y[:, u] + s.Y[:, n + v] - kappa[u, v]
                s.Y[:, u] -= np.maximum(ex, 0) + 1e-9 * (ex > 0)
    def steps(s, lam, kappa, T, keep=False):
        b = s.b(kappa); out = []
        for _ in range(T):
            g = s.rng.standard_normal(s.Y.shape); g /= np.linalg.norm(g, axis=1, keepdims=True)
            Ad = g @ s.A.T; sl = b - s.Y @ s.A.T
            assert sl.min() > -1e-7
            with np.errstate(divide="ignore", invalid="ignore"):
                q = sl / Ad
            hi = np.where(Ad > 0, q, np.inf).min(1); lo = np.where(Ad < 0, q, -np.inf).max(1)
            rate = lam * g.sum(1)                      # density along the line prop. to exp(rate t)
            U = s.rng.random(s.M); t = np.empty(s.M)
            for i in range(s.M):                       # exact truncated-exponential draw
                r, h, l = rate[i], hi[i], lo[i]
                if r > 0:   L = h - l; e = -math.log1p(-U[i] * (-math.expm1(-r * L) if L < math.inf else 1.0)) / r; t[i] = h - e
                else:       L = h - l; r = -r; e = -math.log1p(-U[i] * (-math.expm1(-r * L) if L < math.inf else 1.0)) / r; t[i] = l + e
            s.Y += t[:, None] * g
            if keep: out.append(s.Y.copy())
        return np.concatenate(out) if keep else None

def cp(r, C, rng, nprng, stats, order="random"):
    n = len(r); B = 2 * n * C; d = 2 * n
    rt = np.minimum(r, C)
    kappa = np.full((n, n), C); exact = np.zeros((n, n), bool); l = np.zeros((n, n), int); R = np.zeros((n, n), int)
    S = Sampler(n, B, nprng); lam = 1 / (2 * n * B); cuts = 0; J = 0
    burn, smp = 60 * d, 40 * d
    while True:
        J += 1; S.steps(lam, kappa, burn)
        while True:
            Y = S.steps(lam, kappa, smp, keep=True)
            ay = Y[:, :n, None] + Y[:, None, n:]
            assert ay.max() <= C + 1e-6
            mass = (ay > l[None]).mean(0)
            cand = [(u, v) for u in range(n) for v in range(n) if not exact[u, v] and mass[u, v] > 2 * BETA]
            if order == "random": rng.shuffle(cand)
            elif order == "viol_last": cand.sort(key=lambda a: r[a[0]][a[1]])  # raise as many as possible before a cut
            found = False
            for (u, v) in cand:
                tau = float(np.quantile(ay[:, u, v], 1 - BETA))
                assert l[u, v] < tau < C, (l[u, v], tau, C)                  # raises stay in [l_a + 1, C]
                if r[u][v] < tau:
                    assert r[u][v] < C and l[u, v] <= r[u][v]
                    kappa[u, v] = r[u][v]; exact[u, v] = True; cuts += 1; found = True
                    S.repair(kappa); S.steps(lam, kappa, burn); break
                new = math.ceil(tau); assert l[u, v] + 1 <= new <= C and new <= rt[u, v]
                l[u, v] = new; R[u, v] += 1
            if not found: break
        # phase end: mean feasibility
        Y = S.steps(lam, kappa, 3 * smp, keep=True); p = Y.mean(0)
        viol = max(p[u] + p[n + v] - rt[u, v] for u in range(n) for v in range(n))
        stats["meanviol"] = max(stats["meanviol"], viol)
        stats["meanviol_l"] = max(stats["meanviol_l"], max(p[u] + p[n + v] - (kappa[u, v] if exact[u, v] else l[u, v]) for u in range(n) for v in range(n)))
        if lam >= 4 * d + 1: break
        lam *= 2
    assert R.max() <= C
    stats["Rmax/C"] = max(stats["Rmax/C"], R.max() / C); stats["cuts"] = max(stats["cuts"], cuts)
    stats["raises/n2C"] = max(stats["raises/n2C"], R.sum() / (n * n * C))
    Tb = (1 + 2 * d * J) / BETA; assert cuts <= Tb
    return p, kappa, exact, l

def scale(r, C, rng, nprng, stats, order):
    n = len(r); rt = np.minimum(r, C)
    ru, rv = linear_sum_assignment(rt); optt = int(rt[ru, rv].sum())
    y, kappa, exact, l = cp(r, C, rng, nprng, stats, order)
    stats["gap"] = max(stats["gap"], optt - y.sum())           # Lemma 4: < 1/4
    # extraction of the matching inside K
    ku, kv = linear_sum_assignment(kappa)
    assert int(kappa[ku, kv].sum()) == optt, ("m_K != OPT_x", kappa[ku, kv].sum(), optt)
    capped = [u for u in ku if not exact[u, kv[u]]]
    for u in ku:
        if exact[u, kv[u]]: assert r[u][kv[u]] == rt[u, kv[u]] < C
        else: assert rt[u, kv[u]] == C
    assert len(capped) * C <= optt
    # rounding; the MC mean may be infeasible by noise, so shift down by the measured violation first
    viol = max(0.0, max(y[u] + y[n + v] - rt[u, v] for u in range(n) for v in range(n)))
    y = y - viol / 2 - 1e-12
    assert y.sum() > optt - 1, "MC noise too large for rounding"
    ok = None
    for th in sorted({(1 - (z % 1)) % 1 for z in y[:n]} | {z % 1 for z in y[n:]} | {0.0}):
        for t in (th, min(th + 1e-9, 0.999999)):
            yr = [math.floor(z + t) for z in y[:n]] + [math.ceil(z - t) for z in y[n:]]
            assert all(yr[u] + yr[n + v] <= rt[u, v] for u in range(n) for v in range(n))
            if sum(yr) == optt: ok = yr
    assert ok is not None
    m1 = [(-1 if u in capped else int(kv[u])) for u in range(n)]
    for u in range(n):
        if m1[u] >= 0: assert ok[u] + ok[n + m1[u]] == r[u][m1[u]]      # tight edges
    aug = hungarian([list(map(int, row)) for row in r], m1, ok)        # asserts feasibility/tightness inside
    assert aug == len(capped)
    stats["f"] = max(stats["f"], aug)
    return m1, ok

def run(n, W, C, fam, seed, stats, order):
    rng = random.Random(seed); nprng = np.random.default_rng(seed); b = max(1, W.bit_length())
    if fam == "random": c = [[rng.randrange(W + 1) for _ in range(n)] for _ in range(n)]
    elif fam == "sum":
        a = [rng.randrange(W // 2 + 1) for _ in range(n)]; z = [rng.randrange(W // 2 + 1) for _ in range(n)]
        c = [[a[u] + z[v] + rng.randrange(2) for v in range(n)] for u in range(n)]
    else:
        c = [[(0 if u == v else (1 if v == (u + 1) % n else W)) for v in range(n)] for u in range(n)]
    y = [0] * (2 * n)
    for i in range(1, b + 1):
        ci = np.array([[x >> (b - i) for x in row] for row in c])
        y = [2 * z for z in y]
        r = np.array([[ci[u][v] - y[u] - y[n + v] for v in range(n)] for u in range(n)])
        assert r.min() >= 0
        ru, rv = linear_sum_assignment(r); assert r[ru, rv].sum() <= n
        m, dy = scale(r, C, rng, nprng, stats, order)
        y = [y[k] + dy[k] for k in range(2 * n)]
        assert sum(ci[u][m[u]] for u in range(n)) == sum(y)
    cc = np.array(c); ru, rv = linear_sum_assignment(cc); assert sum(y) == int(cc[ru, rv].sum())

if __name__ == "__main__":
    ns = [int(x) for x in sys.argv[1].split(",")]; tot = 0
    for n in ns:
        C = max(1, math.ceil(n ** (2 / 3) - 1e-9))
        stats = dict.fromkeys(["meanviol", "meanviol_l", "Rmax/C", "cuts", "raises/n2C", "gap", "f"], -1e9)
        for fam in ("random", "sum", "chain"):
            for W in (1, 7, 100):
                for order in ("random", "viol_last"):
                    run(n, W, C, fam, tot, stats, order); tot += 1
        print("n", n, "C", C, {k: round(float(v), 4) for k, v in stats.items()}, flush=True)
    print("all", tot, "runs passed")
