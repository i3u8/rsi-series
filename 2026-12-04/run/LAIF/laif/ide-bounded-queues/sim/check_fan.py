"""Theorem 5 (PROOFS.md, Section 9): fans at u = kappa. Exact simulation from the empty network.
A fan: m internally disjoint paths from s, grouped by their end nodes w_1..w_k (or ending at t), followed by a
chain R_j from w_j to t (pairwise disjoint except t) of blocks that are parallel-path networks with min cut
kappa_j (tight) or networks with larger min cut (loose), kappa_j the sum of the bottlenecks of the paths ending
at w_j. Asserts at every phase boundary:
  (a) labels inside every tail block = block labels + label of the block end (restriction),
  (b) the inflow rate into w_j is at most kappa_j,
  (c) the first-level volume V_1 is at most the bound B3b of Theorem 3b with the label perturbation Lambda
      (Lambda = largest label of a w_j seen up to the horizon),
  (d) every tight tail block holds at most B3b of its own (C = largest volume of the tail blocks before it).
Also asserts V = V_1 + tail volumes. Usage: check_fan.py seed N [T]"""
import sys, random
from fractions import Fraction as F
from ide_sim import Sim
from check_chain import mincut


def b3b(paths, kappa, gbar, C, Lam=F(0)):
    """B3b of Theorem 3b; Lam is the label perturbation of Theorem 5 (0 for plain parallel paths)."""
    m = len(paths)
    c = [min(F(nu) for _, nu in p) for p in paths]
    Tp = [sum(F(t) for t, _ in p) for p in paths]
    Pp = [sum(F(t) * F(nu) for t, nu in p) for p in paths]
    nubar, cmin, D, P = max(F(nu) for p in paths for _, nu in p), min(c), max(Tp), sum(Pp)
    K0 = max(nubar * (len(p) - 1) * Tp[j] + Pp[j] + gbar * Tp[j] for j, p in enumerate(paths))
    delta = 2 * C + kappa * D
    K = K0
    for _ in range(m - 1):
        K = max(K, nubar * (D + Lam + K0 / cmin + ((m - 1) * K + delta) / cmin) + P)
    return m * K + delta


def path_edges(pre, a, b, p):
    return [(a if k == 0 else "%s_%d" % (pre, k), b if k == len(p) - 1 else "%s_%d" % (pre, k + 1), t, nu)
            for k, (t, nu) in enumerate(p)]


def rand_path(rng, c):
    L = rng.randint(1, 3)
    p = [(F(rng.randint(1, 4), rng.choice([1, 2])), c + rng.randint(0, 2)) for _ in range(L)]
    k = rng.randrange(L); p[k] = (p[k][0], c)
    return p


def split(rng, k):
    parts = sorted(rng.sample(range(1, k), rng.randint(0, min(2, k - 1)))) if k > 1 else []
    return [b - a for a, b in zip([0] + parts, parts + [k])]


def rand_fan(rng):
    m = rng.randint(2, 4)
    c = [rng.randint(1, 2) for _ in range(m)]
    k = rng.randint(1, 2)
    grp = [rng.randrange(k + 1) for _ in range(m)]          # group k means: the path ends at t
    first, E = [], []
    for i in range(m):
        p = rand_path(rng, c[i])
        end = "t" if grp[i] == k else "w%d" % grp[i]
        first.append((p, end)); E += path_edges("p%d" % i, "s", end, p)
    tails = []
    for j in range(k):
        kj = sum(c[i] for i in range(m) if grp[i] == j)
        if kj == 0:
            continue
        nb = rng.randint(1, 2)
        nodes = ["w%d" % j] + ["w%d_%d" % (j, r) for r in range(1, nb)] + ["t"]
        blocks = []
        for r in range(nb):
            a, b = nodes[r], nodes[r + 1]
            if rng.random() < 0.6:
                paths = [rand_path(rng, x) for x in split(rng, kj)]; kind = "tight"
            else:
                paths = [rand_path(rng, x) for x in split(rng, kj + rng.randint(1, 2))]; kind = "loose"
            Eb = [e for q, p in enumerate(paths) for e in path_edges("t%d_%d_%d" % (j, r, q), a, b, p)]
            blocks.append((kind, a, b, Eb, paths)); E += Eb
        tails.append((j, kj, blocks))
    return E, first, tails, sum(c)


def check(E, first, tails, kappa, tiebreak, T):
    S = Sim(E, "t", {"s": kappa}, tiebreak)
    eid = {(x, y, tau, nu): n for n, (x, y, tau, nu) in enumerate(S.E)}
    idx = {}
    for n, e in enumerate(E):
        idx.setdefault((e[0], e[1]), []).append(n)
    ends = sorted({end for _, end in first})
    into_end = {w: [n for n in range(len(S.E)) if S.E[n][1] == w and S.E[n][0].startswith(("p", "s"))
                    and not S.E[n][0].startswith("t")] for w in ends}
    # cumulative arrivals at the end node of every tail block and at every w_j from the first level
    blk = []
    for j, kj, blocks in tails:
        for kind, a, b, Eb, paths in blocks:
            ids = [n for n in range(len(S.E)) if S.E[n][0] in {x for x, _, _, _ in Eb} | {a} and
                   (S.E[n][0], S.E[n][1]) in {(x, y) for x, y, _, _ in Eb}]
            blk.append((j, kj, kind, a, b, ids, paths))
    into_blk_end = [[n for n in ids if S.E[n][1] == b] for (_, _, _, _, b, ids, _) in blk]
    arr_w = {w: F(0) for w in ends}
    arr_b = [F(0)] * len(blk)
    Lam, V1max, n = F(0), F(0), 0
    tailmax = [F(0)] * len(blk)
    while S.theta < T and n < 40000:
        n += 1
        th = S.theta
        rw = {w: sum(S.arr_rate(k)[0] for k in into_end[w]) for w in ends}
        rb = [sum(S.arr_rate(k)[0] for k in ks) for ks in into_blk_end]
        lab = S.labels()
        for j, kj, blocks in tails:
            assert rw["w%d" % j] <= kj                                              # (b)
        V1 = kappa * th - sum(arr_w.values())
        vb = []
        for q, (j, kj, kind, a, b, ids, paths) in enumerate(blk):
            prev = arr_w[a] if a in arr_w else arr_b[q - 1]
            vb.append(prev - arr_b[q])
            d = {b: F(0)}
            for _ in range(len(ids) + 1):                                           # (a) Bellman-Ford in block
                for k in ids:
                    x, y, tau, nu = S.E[k]
                    if y in d and (x not in d or d[y] + tau + S.q[k] / nu < d[x]):
                        d[x] = d[y] + tau + S.q[k] / nu
            for x in d:
                assert lab[x] == d[x] + lab[b], (x,)
        assert V1 + sum(vb) == S.volume()
        Lam = max([Lam] + [lab[w] for w in ends if w != "t"])
        V1max = max(V1max, V1)
        tailmax = [max(a, v) for a, v in zip(tailmax, vb)]
        S.step(F(T))
        for w in ends:
            arr_w[w] += (S.theta - th) * rw[w]
        for q in range(len(blk)):
            arr_b[q] += (S.theta - th) * rb[q]
        S.log = S.log[-1:]
    assert S.theta >= T
    paths1 = [p for p, _ in first]
    B1 = b3b(paths1, kappa, kappa, F(0), Lam)
    assert V1max <= B1                                                              # (c)
    worst = V1max / B1
    for q, (j, kj, kind, a, b, ids, paths) in enumerate(blk):
        if kind == "tight":
            Cq = max([F(0)] + [tailmax[r] for r in range(q) if blk[r][0] == j])
            gq = sum(S.E[k][3] for k in range(len(S.E)) if S.E[k][1] == a)
            Bq = b3b(paths, kj, gq, Cq)
            assert tailmax[q] <= Bq                                                 # (d)
            worst = max(worst, tailmax[q] / Bq)
    return V1max + sum(tailmax), worst, n


if __name__ == "__main__":
    seed, N = int(sys.argv[1]), int(sys.argv[2])
    T = int(sys.argv[3]) if len(sys.argv) > 3 else 200
    rng = random.Random(seed)
    W = 0
    for it in range(N):
        E, first, tails, kappa = rand_fan(rng)
        assert mincut(E, "s", "t") == kappa
        mv, worst, n = check(E, first, tails, kappa, rng.choice(["first", "last", "prop"]), T)
        W = max(W, worst)
    print("seed %d: %d fans OK, max ratio of volume to bound = %.4f" % (seed, N, W))
