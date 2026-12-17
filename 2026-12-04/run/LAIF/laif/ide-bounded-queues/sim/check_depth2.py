"""Theorem 6b (PROOFS.md, Section 13): depth-2 trees of simple segments (first edge = bottleneck) whose inner
segments are strictly loose and may queue, u = kappa. Exact simulation from the empty network. Asserts:
  (G1) every root leaf rho:   label_rho(th) + th - X_rho(th)/c_rho                       is non-decreasing;
  (G2) every inner sigma:     W_sigma(th - T_sigma) + l_w(th) + th - X_sigma(th - T_sigma)/c_sigma  is non-decreasing;
  (D)  every phase start b, every inner r with an arrival at w_r before b, tau = last arrival, y = its entry time:
       b - y <= Y*(b) := [S (A(b) + b - tau) + sum_sigma c_sigma (1 + rho_sigma) T_sigma] / kappa,
       A(b) := max_{th <= b} (l_s(th) + th) - b,  S := sum of the bottlenecks of the root segments;
  (W)  l_{w_r}(tau) <= A(b) + (b - tau) + rho_r (tau - y).
Usage: check_depth2.py seed N T"""
import sys, random, bisect
from fractions import Fraction as F
from ide_sim import Sim
from check_tree import info, edges_of, rand_tree


def run(tree, T, tiebreak="first", u=None, every=None):
    """Yields per phase start: theta, Psi list, x list (segment inflow), e list (segment exit), labels, S."""
    E, first, last = edges_of(tree)
    c, kids, cut, kappa = info(tree)
    S = Sim(E, "t", {"s": kappa if u is None else u}, tiebreak)
    X = [F(0)] * len(tree); Ex = [F(0)] * len(tree)
    n = 0
    while S.theta < T and n < 30000:
        n += 1
        th = S.theta
        ex = [S.arr_rate(k)[0] for k in last]
        lab = S.labels()
        S.step(F(T))
        x = [S.log[-1][2][k] for k in first]
        psi = [X[i] - Ex[i] for i in range(len(tree))]
        yield th, S.theta, psi, x, ex, lab, S
        dt = S.theta - th
        for i in range(len(tree)):
            X[i] += dt * x[i]; Ex[i] += dt * ex[i]
        S.log = S.log[-1:]




def simple(tree):
    out = []
    for a, w, p in tree:
        c = min(nu for _, nu in p); k = [nu for _, nu in p].index(c); p = list(p)
        p[0], p[k] = p[k], p[0]
        out.append((a, w, p))
    return out

def interp(ts, vs, t):
    if t <= ts[0]: return vs[0] if t == ts[0] else F(0)
    i = bisect.bisect_right(ts, t) - 1
    if i >= len(ts) - 1: return vs[-1]
    return vs[i] + (vs[i + 1] - vs[i]) * (t - ts[i]) / (ts[i + 1] - ts[i])

def check(tree, T, tb, strict):
    c, kids, cut, kappa = info(tree)
    E, first, last = edges_of(tree)
    n = len(tree)
    inner = [m for m in range(n) if tree[m][1] != "t"]
    rootleaf = [m for m in range(n) if tree[m][0] == "s" and tree[m][1] == "t"]
    Tseg = [sum(F(t) for t, _ in p) for _, _, p in tree]
    rhos = {m: max([F(0)] + [c[m] / c[k] - 1 for k in kids[m]]) for m in inner}
    S = sum(c[m] for m in range(n) if tree[m][0] == "s")
    Cin = sum(c[m] * (1 + rhos[m]) * Tseg[m] for m in inner)
    ts, W, X, lab, ex = [], [[] for _ in range(n)], [[] for _ in range(n)], [], []
    Xc = [F(0)] * n; q = [F(0)] * len(E)
    for th, th2, psi, x, exr, lb, Sm in run(tree, T, tb):
        ts.append(th); lab.append(lb); ex.append(exr)
        for m in range(n):
            W[m].append(sum(q[k] / E[k][3] for k in range(first[m], last[m] + 1)))
            X[m].append(Xc[m]); Xc[m] += (th2 - th) * x[m]
        q = list(Sm.q)
    tol = F(1, 10**9)
    # (G1), (G2) at the phase starts and their shifts by T_sigma
    bad = 0
    for m in rootleaf:
        g = [Tseg[m] + W[m][i] + ts[i] - X[m][i] / c[m] for i in range(len(ts))]
        v = sum(1 for i in range(1, len(g)) if g[i] < g[i - 1] - tol)
        if strict: assert v == 0, ("G1", m)
        bad += v
    for m in inner:
        w = tree[m][1]; Tm = Tseg[m]
        grid = sorted(set(ts) | {t + Tm for t in ts if t + Tm <= ts[-1]})
        lw = [l[w] for l in lab]
        G = [interp(ts, W[m], t - Tm) + interp(ts, lw, t) + t - interp(ts, X[m], t - Tm) / c[m] for t in grid]
        v = sum(1 for i in range(1, len(G)) if G[i] < G[i - 1] - tol)
        if strict: assert v == 0, ("G2", m)
        bad += v
    # (D), (W)
    worst, nD, best = F(0), 0, F(0)
    tau = {m: None for m in inner}
    a = {m: [ts[i] + Tseg[m] + W[m][i] for i in range(len(ts))] for m in inner}
    run_max = None
    for i, b in enumerate(ts):
        run_max = lab[i]["s"] + b if run_max is None else max(run_max, lab[i]["s"] + b)
        if i > 0:
            for m in inner:
                if ex[i - 1][m] > 0: tau[m] = b
        A = run_max - b
        for m in inner:
            if tau[m] is None: continue
            tm = tau[m]
            j = bisect.bisect_left(a[m], tm)          # first phase start with a >= tau
            if j == 0: y = ts[0]
            else:
                y = ts[j - 1] + (tm - a[m][j - 1]) * (ts[j] - ts[j - 1]) / (a[m][j] - a[m][j - 1]) if j < len(ts) and a[m][j] > a[m][j - 1] else ts[j - 1]
            Ystar = (S * (A + b - tm) + Cin) / kappa
            r = (b - y) / Ystar
            worst = max(worst, r); nD += 1
            lwt = interp(ts, [l[tree[m][1]] for l in lab], tm)
            rw = lwt - (A + (b - tm) + rhos[m] * (tm - y))
            best = max(best, tm - y)
            if strict:
                assert b - y <= Ystar + tol, ("D", float(b), m, float(b - y), float(Ystar))
                assert rw <= tol, ("W", float(b), m, float(rw))
    return len(ts), worst, nD, bad, best, kappa

if __name__ == "__main__":
    seed, N, T = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    strict = True
    rng = random.Random(seed)
    done, it = 0, 0
    while done < N:
        tree = rand_tree(rng, 2, True, "hard"); it += 1
        c, kids, cut, kappa = info(tree)
        if not any(w != "t" and c[m] < kappa for m, (a, w, p) in enumerate(tree)):
            continue
        tree = simple(tree)
        tb = ["first", "last", "prop"][done % 3]
        ph, worst, nD, bad, L, kappa = check(tree, T, tb, strict)
        done += 1
        print("tree %d: %d segs, kappa %s, %s, %d phases, %d (D) checks, max (b-y)/Y* %.3f, max drain tau-y %.2f, "
              "G-violations %d" % (it, len(tree), kappa, tb, ph, nD, float(worst), float(L), bad), flush=True)
    print("seed %d: %d depth-2 trees OK" % (seed, N))
