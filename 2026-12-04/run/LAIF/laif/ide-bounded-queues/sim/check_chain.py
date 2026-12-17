"""Theorem 4 (PROOFS.md, Section 8): series chains of blocks at u = kappa. Exact simulation from the empty network.
Each block with min cut kappa is a parallel-path network; other blocks are parallel paths or a Wheatstone graph with
larger min cut. Asserts, for every tight block i and every phase boundary up to the horizon:
  (a) the restriction to block i is an IDE of block i with sink w_i (labels of the whole network = block labels + l(w_i)),
  (b) the volume of block i is at most the bound B'(C_i) of Theorem 3', where C_i is the largest volume of blocks < i,
  (c) the inflow rate into block i is at most its bound g_i.
Usage: check_chain.py seed N [T]"""
import sys, random
from fractions import Fraction as F
import networkx as nx
from ide_sim import Sim


def par_block(i, paths):
    a, b = ("s" if i == 0 else "w%d" % i), "w%d" % (i + 1)
    E = []
    for j, p in enumerate(paths):
        for k, (tau, nu) in enumerate(p):
            x = a if k == 0 else "b%d_%d_%d" % (i, j, k)
            y = b if k == len(p) - 1 else "b%d_%d_%d" % (i, j, k + 1)
            E.append((x, y, tau, nu))
    return E


def wheat_block(i, caps, taus):
    a, b = ("s" if i == 0 else "w%d" % i), "w%d" % (i + 1)
    x, y = "b%d_x" % i, "b%d_y" % i
    return [(a, x, taus[0], caps[0]), (a, y, taus[1], caps[1]), (x, y, taus[2], caps[2]),
            (x, b, taus[3], caps[3]), (y, b, taus[4], caps[4])]


def mincut(E, a, b):
    G = nx.DiGraph()
    for x, y, _, nu in E:
        G.add_edge(x, y, capacity=G[x][y]["capacity"] + nu if G.has_edge(x, y) else nu)
    return F(nx.maximum_flow_value(G, a, b))


def bound3p(paths, kappa, C, gbar):
    """B' of Theorem 3' for a parallel-path block."""
    m = len(paths)
    Tj = [sum(F(t) for t, _ in p) for p in paths]
    numax = max(F(nu) for p in paths for _, nu in p)
    numin = min(F(nu) for p in paths for _, nu in p)
    P = sum(F(t) * F(nu) for p in paths for t, nu in p)
    cmin = min(min(F(nu) for _, nu in p) for p in paths)
    D, K1 = max(Tj), max(len(p) * t for p, t in zip(paths, Tj))
    g = 1 + numax / cmin
    h2 = numax * D + P + 2 * C * g
    Lam = max(gbar, numax) * max(len(p) for p in paths) / numin
    geo = (g ** (m - 1) - 1) / (g - 1)
    return g ** (m - 1) * (numax * (K1 + 2 * C * Lam / kappa) + P) + h2 * geo + kappa * D + 4 * C


def check(blocks, kappa, tiebreak, T):
    r = len(blocks)
    E = [e for kind, Eb, _ in blocks for e in Eb]
    sink = "w%d" % r
    E = [(x, "t" if y == sink else y, t, nu) for x, y, t, nu in E]
    w = ["s"] + ["w%d" % i for i in range(1, r)] + ["t"]
    S = Sim(E, "t", {"s": kappa}, tiebreak)
    off, blk = 0, []
    for kind, Eb, _ in blocks:
        blk.append(list(range(off, off + len(Eb)))); off += len(Eb)
    into = [[k for k in range(len(E)) if S.E[k][1] == w[i + 1]] for i in range(r)]
    gbar = [kappa] + [sum(S.E[k][3] for k in into[i - 1]) for i in range(1, r)]
    arr = [F(0)] * r                       # cumulative arrivals at w_{i+1}
    Vtraj, ths, n = [], [], 0
    while S.theta < T and n < 40000:
        n += 1
        th = S.theta
        rates = [sum(S.arr_rate(k)[0] for k in into[i]) for i in range(r)]
        Vle = [kappa * th - arr[i] for i in range(r)]             # volume of blocks 1..i+1
        Vb = [Vle[0]] + [Vle[i] - Vle[i - 1] for i in range(1, r)]
        assert all(v >= 0 for v in Vb) and abs(Vle[-1] - S.volume()) == 0
        for i in range(1, r):
            assert rates[i - 1] <= gbar[i]                                       # (c)
        lab = S.labels()
        for i in range(r):                                                       # (a): block labels
            d = {w[i + 1]: F(0)}
            for _ in range(len(blk[i]) + 1):                                     # Bellman-Ford inside block i
                for k in blk[i]:
                    x, y, tau, nu = S.E[k]
                    if y in d and (x not in d or d[y] + tau + S.q[k] / nu < d[x]):
                        d[x] = d[y] + tau + S.q[k] / nu
            for x in d:
                assert lab[x] == d[x] + lab[w[i + 1]], (i, x)
        Vtraj.append(Vb); ths.append(th)
        S.step(F(T))
        for i in range(r):
            arr[i] += (S.theta - th) * rates[i]
        S.log = S.log[-1:]
    Vle = [kappa * S.theta - arr[i] for i in range(r)]                 # state at the horizon
    Vtraj.append([Vle[0]] + [Vle[i] - Vle[i - 1] for i in range(1, r)]); ths.append(S.theta)
    worst = 0
    for i, (kind, Eb, paths) in enumerate(blocks):
        Ci = max((sum(v[:i]) for v in Vtraj), default=F(0))
        mb = max(v[i] for v in Vtraj)
        if kind == "tight":
            B = bound3p(paths, kappa, Ci, gbar[i])
            assert mb <= B, (i, float(mb), float(B))                              # (b)
            worst = max(worst, mb / B)
    tot = [sum(v) for v in Vtraj]
    m1 = max(v for v, t in zip(tot, ths) if 2 * t < T)
    m2 = max(v for v, t in zip(tot, ths) if 2 * t >= T)
    assert S.theta >= T
    return max(tot), worst, n, m1, m2


def rand_paths(rng, bott):
    paths = []
    for c in bott:
        L = rng.randint(1, 3)
        p = [(F(rng.randint(1, 4), rng.choice([1, 2])), c + rng.randint(0, 2)) for _ in range(L)]
        k = rng.randrange(L); p[k] = (p[k][0], c)
        paths.append(p)
    return paths


def rand_chain(rng):
    kappa = rng.randint(2, 4)
    r = rng.randint(2, 4)
    blocks, tight_any = [], False
    for i in range(r):
        if rng.random() < 0.6 or (i == r - 1 and not tight_any):
            parts = sorted(rng.sample(range(1, kappa), rng.randint(0, min(2, kappa - 1)))) if kappa > 1 else []
            bott = [b - a for a, b in zip([0] + parts, parts + [kappa])]
            paths = rand_paths(rng, bott)
            blocks.append(("tight", par_block(i, paths), paths)); tight_any = True
        elif rng.random() < 0.5:
            bott = [kappa + rng.randint(1, 2)] if rng.random() < 0.5 else [kappa, rng.randint(1, 2)]
            paths = rand_paths(rng, bott)
            blocks.append(("loose", par_block(i, paths), paths))
        else:
            while True:
                caps = [rng.randint(1, kappa + 2) for _ in range(5)]
                taus = [F(rng.randint(1, 4), rng.choice([1, 2])) for _ in range(5)]
                Eb = wheat_block(i, caps, taus)
                a = "s" if i == 0 else "w%d" % i
                if mincut(Eb, a, "w%d" % (i + 1)) > kappa:
                    break
            blocks.append(("loose", Eb, None))
    return blocks, kappa


if __name__ == "__main__":
    seed, N = int(sys.argv[1]), int(sys.argv[2])
    T = int(sys.argv[3]) if len(sys.argv) > 3 else 200
    fig4 = [[(1, 2), (1, 1)], [(1, 2), (1, 1), (1, 1)]]
    two = [("tight", par_block(0, fig4), fig4), ("tight", par_block(1, fig4), fig4)]
    mv, worst, n, _, _ = check(two, 2, "first", 400)
    print("two copies of Fig. 4 in series: max V = %.4f, max block volume / B' = %.4f" % (mv, worst))
    rng = random.Random(seed)
    W, G = 0, 0
    for it in range(N):
        blocks, kappa = rand_chain(rng)
        mincut_all = mincut([e for _, Eb, _ in blocks for e in Eb], "s", "w%d" % len(blocks))
        assert mincut_all == kappa
        mv, worst, n, m1, m2 = check(blocks, kappa, rng.choice(["first", "last", "prop"]), T)
        W = max(W, worst)
        G = max(G, m2 / m1 if m1 else 1)
    print("seed %d: %d chains OK, max tight-block volume / B' = %.4f, max ratio of peak volume on [T/2, T] to that on [0, T/2] = %.4f" % (seed, N, W, G))
