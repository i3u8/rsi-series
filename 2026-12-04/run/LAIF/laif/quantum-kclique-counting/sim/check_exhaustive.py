"""Exhaustive check of Lemmas 1-5 (README.md), written independently of estimator_moments.py.

(1) All 1023 non-empty graphs on 5 vertices, k in {3, 4}, theta in {1, 1.5, sqrt(m/4)}: the full joint
    distribution of (F, Q, N) of the chain procedure is enumerated outcome by outcome and its moments are
    compared with a separate moment recursion.
(2) All 32767 non-empty graphs on 6 vertices, k in {3, 4, 5}, theta in {0.5, 1, sqrt(m/4), sqrt(m), 2 sqrt(m)}:
    Lemma 1 exactly, the bounds of Lemmas 3, 4, 5, and E_w[r^2] <= 18 whenever theta >= sqrt(m/4).
Prints the largest ratio (value / bound) seen for each lemma.
Run: python -I check_exhaustive.py
"""
import itertools, math, sys
from collections import defaultdict

def graph_from_mask(n, mask):
    pairs = list(itertools.combinations(range(n), 2))
    adj = [[] for _ in range(n)]
    for b, (u, v) in enumerate(pairs):
        if mask >> b & 1: adj[u].append(v); adj[v].append(u)
    return adj

def kcliques_per_vertex(adj, k):
    n = len(adj); S = [set(a) for a in adj]; c = [0]*n; tot = 0
    for K in itertools.combinations(range(n), k):
        if all(b in S[a] for a, b in itertools.combinations(K, 2)):
            tot += 1
            for u in K: c[u] += 1
    return c, tot

def conv_mean(dist, r):
    """distribution of (mean of r iid Y, sum Q, sum N) from dist over (Y,Q,N)."""
    acc = {(0.0, 0, 0): 1.0}
    for _ in range(r):
        new = defaultdict(float)
        for (y1, q1, n1), p1 in acc.items():
            for (y2, q2, n2), p2 in dist.items():
                new[(round(y1 + y2, 9), q1 + q2, n1 + n2)] += p1 * p2
        acc = new
    return {(round(y / r, 9), q, nn): p for (y, q, nn), p in acc.items()}

class Proc:
    def __init__(s, adj, k, th):
        s.adj, s.k, s.th = adj, k, th; s.S = [set(a) for a in adj]
        s.key = [(len(a), i) for i, a in enumerate(adj)]
    def piv(s, T): return min(T, key=lambda u: s.key[u])
    def valid(s, T, x): return x not in T and all(x in s.S[u] for u in T) and s.key[x] > s.key[T[-1]]
    def dist(s, T):  # full joint distribution of (F, Q, N)
        if len(T) == s.k: return {(1.0, 0, 1): 1.0}
        p = s.piv(T); d = len(s.adj[p]); D = max(d, s.th); r = math.ceil(D / s.th - 1e-12)
        trial = defaultdict(float); miss = 1.0
        for x in s.adj[p]:
            if s.valid(T, x):
                miss -= 1 / D
                for (f, q, nn), pr in s.dist(T + (x,)).items():
                    trial[(round(D * f, 9), 1 + q, nn)] += pr / D
        trial[(0.0, 1, 0)] += miss
        return conv_mean(trial, r)
    def mom(s, T):  # moment recursion written from scratch: (E F, E F^2, E Q, E Q^2, E N, E N^2)
        if len(T) == s.k: return (1.0, 1.0, 0.0, 0.0, 1.0, 1.0)
        p = s.piv(T); d = len(s.adj[p]); D = max(d, s.th); r = math.ceil(D / s.th - 1e-12)
        EY = EY2 = EZ = EZ2 = EM = EM2 = 0.0
        for x in s.adj[p]:
            if s.valid(T, x):
                f, f2, q, q2, nn, nn2 = s.mom(T + (x,))
                EY += f; EY2 += D * f2; EZ += q / D; EZ2 += (2 * q + q2) / D; EM += nn / D; EM2 += nn2 / D
        EZ += 1; EZ2 += 1
        EF2 = EY2 / r + (1 - 1 / r) * EY * EY
        return (EY, EF2, r * EZ, r * EZ2 + r * (r - 1) * EZ ** 2, r * EM, r * EM2 + r * (r - 1) * EM ** 2)

def bvals(k, rho):
    a = b = 0.0
    for _ in range(k - 2): a = 1 + rho * a; b = 2 + 2 * rho * b + a * a
    return b

def check_graph(adj, k, th, worst, use_dist=False):
    n = len(adj); m = sum(map(len, adj)) // 2
    if m == 0: return
    c, C = kcliques_per_vertex(adj, k)
    key = [(len(a), i) for i, a in enumerate(adj)]
    Phi = max(sum(1 for w in adj[u] if key[w] > key[u]) for u in range(n))
    assert Phi <= math.sqrt(2 * m) + 1e-12
    P = Proc(adj, k, th); L = max(th, Phi); rho = 1 + Phi / th; M = 2 * max(1, Phi / th); b = bvals(k, rho)
    for v in range(n):
        d = len(adj[v])
        if d == 0: continue
        EX = EX2 = EQv2 = EN = EN2 = Er2 = 0.0
        for w in adj[v]:
            T = (v, w)
            if use_dist:
                dd = P.dist(T)
                f = sum(pr * y for (y, q, nn), pr in dd.items()); f2 = sum(pr * y * y for (y, q, nn), pr in dd.items())
                q = sum(pr * q for (y, q, nn), pr in dd.items()); q2 = sum(pr * qq * qq for (y, qq, nn), pr in dd.items())
                nn = sum(pr * x for (y, qq, x), pr in dd.items()); nn2 = sum(pr * x * x for (y, qq, x), pr in dd.items())
                g = P.mom(T)
                for a1, a2 in zip((f, f2, q, q2, nn, nn2), g): assert abs(a1 - a2) <= 1e-7 * max(1, abs(a1)), (a1, a2)
            else:
                f, f2, q, q2, nn, nn2 = P.mom(T)
            EX += f; EX2 += d * f2; EQv2 += (1 + 2 * q + q2) / d; EN += nn / d; EN2 += nn2 / d
            pd = min(len(adj[v]), len(adj[w])); Er2 += math.ceil(max(pd, th) / th - 1e-12) ** 2 / d
        assert abs(EX - c[v]) < 1e-7 * max(1, c[v]), ("L1", v, EX, c[v])
        assert EQv2 <= 2 + 2 * b * Er2 + 1e-7, ("L4", EQv2)
        if th >= math.sqrt(m / 4) - 1e-12: assert Er2 <= 18 + 1e-9
        worst['Q2'] = max(worst['Q2'], EQv2)
        if c[v]:
            r3 = EX2 / ((k - 1) * L ** (k - 2) * d * c[v]); r5 = EN / ((2 / th) ** (k - 2) * c[v] / d)
            r52 = EN2 / (k * M ** k * EN)
            for nm, val in (('L3', r3), ('L5a', r5), ('L5b', r52)):
                assert val <= 1 + 1e-9, (nm, val, adj, v, th)
                worst[nm] = max(worst[nm], val)

def main():
    worst = defaultdict(float); cnt = 0
    # (1) full-distribution enumeration validates the moment recursion: all graphs on 5 vertices, k=3,4
    for mask in range(1 << 10):
        adj = graph_from_mask(5, mask); m = sum(map(len, adj)) // 2
        if m == 0: continue
        for k in (3, 4):
            for th in (1.0, 1.5, math.sqrt(m / 4)):
                check_graph(adj, k, th, worst, use_dist=True); cnt += 1
    print("dist-enum n=5 done", cnt, dict(worst))
    # (2) exhaustive moments on all graphs with 6 vertices, k=3,4,5, several theta
    for mask in range(1 << 15):
        adj = graph_from_mask(6, mask); m = sum(map(len, adj)) // 2
        if m == 0: continue
        for k in (3, 4, 5):
            for th in (0.5, 1.0, math.sqrt(m / 4), math.sqrt(m), 2 * math.sqrt(m)):
                check_graph(adj, k, th, worst); cnt += 1
    print("exhaustive n=6 done", cnt, {a: round(b, 4) for a, b in worst.items()})

if __name__ == "__main__":
    main()
