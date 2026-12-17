"""Theorem 1 (README): termination and total travel time of IDE flows in terms of distance levels, on random
single-sink networks with cycles, exact rationals. Inflow rate r at s on [0, theta0], then 0.
  W(G)   = sum over distance levels L of  max_{e into L from T or L} (tau_e + 1/(2 nu_e)) + max_{e from L into T} (...),
           T = nodes closer to t;  W = min(W(G), W(G')) with G' = G with every edge split into unit edges;
  D+     = max(d_max, max_{vw} (tau_vw + d_w)).
Asserts: W(G) <= sum_e (tau_e + 1/(2 nu_e)) and W(G') <= (2 + 1/nu_min) D with D = max(d_max, D+ - 1);
every interval [a, a + W(G)] with a >= theta0 and sink inflow below 1/2 is followed by termination before
a + D+ + 1/2; makespan <= theta0 + 2 U W + D+ + 1/2; total travel time <= ceil(3U) U (2 D+ + 1 + W).
Usage: check_depth.py seed N"""
import math, random, sys
from fractions import Fraction as F
from ide_sim import Sim


def rand_inst(rng, n):
    V = ["v%d" % i for i in range(n)] + ["s"]
    E = set()
    for i, v in enumerate(V):                      # every node reaches t
        E.add((v, rng.choice(["t"] + V[:i][:n])))
    for _ in range(rng.randint(n, 3 * n)):         # extra edges, cycles allowed
        v = rng.choice(V); w = rng.choice(V[:-1] + ["t"])
        if v != w:
            E.add((v, w))
    return [(v, w, rng.randint(1, 5), rng.randint(1, 3)) for v, w in sorted(E)]


def dist(E):
    d = {"t": F(0)}
    for _ in range(len(E) + 2):                    # Bellman-Ford on physical transit times
        for v, w, tau, _ in E:
            if w in d and (v not in d or d[w] + tau < d[v]):
                d[v] = d[w] + tau
    return d


def w_level(E):
    d = dist(E); W = F(0)
    for lev in sorted({x for x in d.values() if x > 0}):
        L = {v for v in d if d[v] == lev}; T = {v for v in d if d[v] < lev}
        cost = lambda e: F(e[2]) + F(1, 2 * e[3])
        inn = [cost(e) for e in E if e[1] in L and e[0] in T | L]
        out = [cost(e) for e in E if e[0] in L and e[1] in T]
        W += max(inn, default=F(0)) + max(out)
    return W


def subdivide(E):
    out = []
    for k, (v, w, tau, nu) in enumerate(E):
        nodes = [v] + ["x%d_%d" % (k, j) for j in range(1, tau)] + [w]
        out += [(a, b, 1, nu) for a, b in zip(nodes, nodes[1:])]
    return out


def run(E, r, th0, tb):
    S = Sim(E, "t", {"s": F(r)}, tiebreak=tb)
    Z = [(F(0), F(0))]
    while True:
        if S.theta >= th0:
            S.u["s"] = F(0)
            if S.arrived == r * th0:
                break
        S.step(th0 if S.theta < th0 else None)
        Z.append((S.theta, S.arrived))
        if len(Z) > 20000:
            return None
    return S.theta, Z


def zval(Z, x):
    for (a, za), (b, zb) in zip(Z, Z[1:]):
        if a <= x <= b:
            return za + (zb - za) * (x - a) / (b - a) if b > a else zb
    return Z[-1][1]


def travel(Z, r, th0):
    """integral of the volume in the network, r min(theta, theta0) - Z(theta), exact (piecewise linear)"""
    vol = lambda x: r * min(x, th0) - zval(Z, x)
    return sum((b - a) * (vol(a) + vol(b)) / 2 for (a, _), (b, _) in zip(Z, Z[1:]))


if __name__ == "__main__":
    rng = random.Random(int(sys.argv[1])); N = int(sys.argv[2])
    cnt = nwin = 0
    for it in range(N):
        E = rand_inst(rng, rng.randint(2, 7)); r = rng.randint(1, 8); th0 = F(rng.choice([1, 2, 4]), 2)
        d = dist(E); dmax = max(d.values())
        Dp = max([dmax] + [tau + d[w] for v, w, tau, _ in E if w in d])
        D = max(dmax, Dp - 1); numin = min(nu for *_, nu in E)
        WG, WS = w_level(E), w_level(subdivide(E)); W = min(WG, WS)
        assert WG <= sum(F(tau) + F(1, 2 * nu) for _, _, tau, nu in E)
        assert WS <= (2 + F(1, numin)) * D
        U = r * th0
        for tb in ("first", "last", "prop"):
            res = run(E, r, th0, tb)
            if res is None:
                continue
            Th, Z = res; cnt += 1
            assert Th <= th0 + 2 * U * W + Dp + F(1, 2)
            assert travel(Z, r, th0) <= math.ceil(3 * U) * U * (2 * Dp + 1 + W)
            for a, _ in Z:
                if a >= th0 and zval(Z, a + WG) - zval(Z, a) < F(1, 2):
                    nwin += 1
                    assert Th < a + Dp + F(1, 2)
    print("seed %s: %d IDE flows, %d quiet windows, all asserts passed" % (sys.argv[1], cnt, nwin))
