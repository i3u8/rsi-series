"""Theorem 6 (PROOFS.md, Section 10): free trees at u = kappa. An out-tree of path segments from s; leaves end at t,
every inner segment has bottleneck at least kappa (= sum of the leaf bottlenecks), so inner segments never queue.
Exact simulation from the empty network. Asserts:
 (Z)  inner segments never hold a queue;
 (A)  at the midpoint th of every phase and every leaf i fed in it from node a:
      label_i(th) = l_a(th)  and  l_a(th) <= l_s(th - H_a) + (rho - 1) H_a   (chain inequality, H_a = delay s -> a);
 (Y)  at every phase start b and every threshold K (= a leaf volume): with I = {leaves: Psi(b) > K},
      tau = max last feed time over I, i* the leaf of I fed at tau, for every leaf j
      Psi_{i*}(b) <= nubar (T_j + (rho + 2) H + Psi_j(b)/c_j + (b - tau)) + P_{i*};
 (B)  max V <= B_T of Theorem 6.
A tree is a list of segments (start, end, path) with path = [(tau, nu), ...]; segment ends are 't' or inner nodes.
Usage: check_tree.py seed N T [maxdepth]"""
import sys, random, bisect
from fractions import Fraction as F
from ide_sim import Sim

SMALL = [("s", "t", [(1, 1)]),                # path straight to t
         ("s", "w", [(1, 3)]),                # inner segment, capacity 3 = kappa
         ("w", "t", [(1, 1)]),
         ("w", "t", [(1, 2), (1, 1)])]


def edges_of(tree):
    E, first, last = [], [], []
    for n, (a, w, p) in enumerate(tree):
        for k, (tau, nu) in enumerate(p):
            x = a if k == 0 else "g%d_%d" % (n, k)
            y = w if k == len(p) - 1 else "g%d_%d" % (n, k + 1)
            if k == 0: first.append(len(E))
            if k == len(p) - 1: last.append(len(E))
            E.append((x, y, F(tau), F(nu)))
    return E, first, last


def info(tree):
    c = [min(F(nu) for _, nu in p) for _, _, p in tree]
    kids = {n: [m for m, (a, _, _) in enumerate(tree) if a == w] for n, (_, w, _) in enumerate(tree)}
    cut = {}
    def kc(n):
        if n not in cut:
            cut[n] = c[n] if not kids[n] else min(c[n], sum(kc(m) for m in kids[n]))
        return cut[n]
    for n in range(len(tree)): kc(n)
    kappa = sum(cut[n] for n, (a, _, _) in enumerate(tree) if a == "s")
    return c, kids, cut, kappa


def rand_path(rng, c):
    L = rng.randint(1, 3)
    p = [(F(rng.randint(1, 4), rng.choice([1, 2])), c + rng.randint(0, 2)) for _ in range(L)]
    k = rng.randrange(L); p[k] = (p[k][0], c)
    return p


def rand_tree(rng, maxd, strict=None, mode="any"):
    tree, cnt = [], [0]
    def grow(v, d):           # returns cut of the children of v
        tot = 0
        for _ in range(rng.randint(1 if v != "s" else 2, 3 if d < maxd else 2)):
            if d < maxd and rng.random() < 0.5:
                cnt[0] += 1; w = "w%d" % cnt[0]
                slot = len(tree); tree.append(None)
                k = grow(w, d + 1)
                extra = rng.randint(1, 2) if strict else (rng.randint(0, 2) if strict is None else 0)
                tree[slot] = (v, w, rand_path(rng, k + extra)); tot += k
            else:
                c = rng.randint(1, 2); tree.append((v, "t", rand_path(rng, c))); tot += c
        return tot
    grow("s", 1)
    kappa = info(tree)[3]
    if mode == "free":        # inner segments: every capacity >= kappa, so they never queue
        tree = [(a, w, [(t, max(nu, kappa)) for t, nu in p]) if w != "t" else (a, w, p) for a, w, p in tree]
    return tree


def bound_T(tree, kappa, C=F(0)):
    c, kids, cut, _ = info(tree)
    leaves = [n for n, (_, w, _) in enumerate(tree) if w == "t"]
    inner = [n for n in range(len(tree)) if n not in leaves]
    T = [sum(F(t) for t, _ in p) for _, _, p in tree]
    Pp = [sum(F(t) * F(nu) for t, nu in p) for _, _, p in tree]
    gbar = kappa
    nubar = max(F(nu) for n in leaves for _, nu in tree[n][2])
    cmin = min(c[n] for n in leaves)
    DL = max(T[n] for n in leaves)
    H = max(delay(tree, tree[n][0]) for n in leaves)
    rho = max(sum(gbar / F(nu) for _, nu in tree[n][2]) for n in leaves)
    Tin = sum(T[n] for n in inner)
    P = sum(Pp[n] for n in leaves)
    nL = len(leaves)
    K0 = max(nubar * (len(tree[n][2]) - 1) * T[n] + Pp[n] + gbar * T[n] for n in leaves)
    delta = 2 * C + kappa * DL
    K = K0
    for _ in range(nL - 1):
        K = max(K, nubar * (DL + (rho + 2) * H + K0 / cmin + ((nL - 1) * K + gbar * Tin + delta) / cmin) + P)
    return nL * K + gbar * Tin + delta, rho, H, nubar


def delay(tree, a):
    """transit time of the inner segments from s to node a"""
    if a == "s":
        return F(0)
    n = next(m for m, (_, w, _) in enumerate(tree) if w == a)
    return delay(tree, tree[n][0]) + sum(F(t) for t, _ in tree[n][2])


def labels(E, q):
    lab = {"t": F(0)}
    pend = True
    while pend:                      # tree: plain relaxation terminates
        pend = False
        for k, (x, y, tau, nu) in enumerate(E):
            if y in lab:
                v = lab[y] + tau + q[k] / nu
                if x not in lab or v < lab[x]:
                    lab[x] = v; pend = True
    return lab


def check(tree, T, tb):
    E, first, last = edges_of(tree)
    c, kids, cut, kappa = info(tree)
    B, rho, H, nubar = bound_T(tree, kappa)
    leaves = [n for n, (_, w, _) in enumerate(tree) if w == "t"]
    Tl = [sum(F(t) for t, _ in p) for _, _, p in tree]
    Pp = [sum(F(t) * F(nu) for t, nu in p) for _, _, p in tree]
    inner_edges = [k for n, (a, w, p) in enumerate(tree) if w != "t" for k in range(first[n], last[n] + 1)]
    Ha = {n: delay(tree, tree[n][0]) for n in leaves}
    S = Sim(E, "t", {"s": kappa}, tb)
    snaps = []                       # (theta, q tuple)
    X = [F(0)] * len(tree); Ex = [F(0)] * len(tree); lastfeed = [F(-1)] * len(tree)
    Vmax, nph, worst, nA = F(0), 0, 0.0, 0

    def q_at(th):
        i = bisect.bisect_right([s[0] for s in snaps], th) - 1
        t0, q0 = snaps[i]
        if i + 1 < len(snaps):
            t1, q1 = snaps[i + 1]
            return [a + (b - a) * (th - t0) / (t1 - t0) for a, b in zip(q0, q1)]
        return list(q0)

    pend = []                        # phases whose midpoint check needs the snapshot after them
    while S.theta < T and nph < 30000:
        nph += 1
        th = S.theta
        snaps.append((th, tuple(S.q)))
        assert all(S.q[k] == 0 for k in inner_edges)                                     # (Z)
        psi = [X[i] - Ex[i] for i in range(len(tree))]
        V = sum(psi); Vmax = max(Vmax, V)
        for K in sorted({psi[n] for n in leaves}):                                         # (Y)
            I = [n for n in leaves if psi[n] > K]
            if not I or any(lastfeed[n] < 0 for n in I):
                continue
            tau = max(lastfeed[n] for n in I)
            ist = max(I, key=lambda n: lastfeed[n])
            rhs = min(nubar * (Tl[j] + (rho + 2) * H + psi[j] / c[j] + (th - tau)) for j in leaves) + Pp[ist]
            assert psi[ist] <= rhs, ("Y", th, K)
            worst = max(worst, float(psi[ist] / rhs))
        ex = [S.arr_rate(k)[0] for k in last]
        S.step(F(T))
        x = [S.log[-1][2][k] for k in first]
        S.log = S.log[-1:]
        dt = S.theta - th
        for i in range(len(tree)):
            X[i] += dt * x[i]; Ex[i] += dt * ex[i]
            if x[i] > 0:
                lastfeed[i] = S.theta
        pend.append((th, S.theta, [n for n in leaves if x[n] > 0]))
        snaps_done = len(snaps)
        while pend and pend[0][1] <= th:                                                 # (A)
            t0, t1, fed = pend.pop(0)
            tm = (t0 + t1) / 2
            lab = labels(E, q_at(tm))
            for n in fed:
                a = tree[n][0]
                assert lab[a] == Tl[n] + sum(q_at(tm)[k] / E[k][3] for k in range(first[n], last[n] + 1))
                if tm - Ha[n] >= 0:
                    ls = labels(E, q_at(tm - Ha[n]))["s"]
                    assert lab[a] <= ls + (rho - 1) * Ha[n], ("A", tm, n)
                    nA += Ha[n] > 0
    assert Vmax <= B, (Vmax, B)                                                            # (B)
    return Vmax, B, worst, nA


if __name__ == "__main__":
    seed, N, T = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    md = int(sys.argv[4]) if len(sys.argv) > 4 else 2
    rng = random.Random(seed)
    Vm, B, w, nA = check(SMALL, T, "first")
    print("smallest example: max V %.3f, B %.1f, (Y) ratio %.3f, deep (A) checks %d" % (Vm, B, w, nA), flush=True)
    for it in range(N):
        tree = rand_tree(rng, md, None, "free")
        Vm, B, w, nA = check(tree, T, rng.choice(["first", "last", "prop"]))
        print(it, len(tree), "max V %.3f  B %.1f  (Y) ratio %.3f  deep (A) checks %d" % (Vm, B, w, nA), flush=True)
    print("seed %d: %d free trees OK" % (seed, N))
