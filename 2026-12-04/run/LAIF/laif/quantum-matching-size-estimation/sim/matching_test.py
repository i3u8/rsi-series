"""Tests for proof.md. Run: python -I matching_test.py   (1 core, < 1 min)
 A. lazy-rank local oracle (vertex/edge oracle with batched exposure) on the padded graph H
    of the matrix model: consistency with the global greedy matching, and statistics of
    T (matrix queries) and G (queries answered 1) per start vertex (Lemma 5.1:
    E[T] = O~(n) with no 1/eps factor, E[G] = O~(dbar)).
 B. lower-bound gadget of Theorem 2 (list model): simple graph, symmetric lists,
    degrees independent of x, matching sizes.
 C. segment accounting of the guessing algorithm: sum sqrt(len) <= sqrt(T (G+1)).
"""
import math, random, sys
import numpy as np
sys.setrecursionlimit(1000000)

class HOracle:
    """Graph H built from adjacency matrix A (n x n, 0/1 symmetric), s pendant vertices per V2 vertex."""
    def __init__(self, A, s, seed):
        self.A, self.n, self.s = A, len(A), s
        self.rng = random.Random(seed); self.nprng = np.random.default_rng(seed)
        D = self.n + s; self.L = max(1, math.ceil(math.log2(D))); self.Dp = 2 ** self.L
        self.k, self.exposed, self.eo = {}, {}, {}
        self.T = 0; self.G = 0; self.count = True
    def deg(self, v):
        return self.n if v[0] == 1 else (self.n + self.s if v[0] == 2 else 1)
    def nbr(self, v, i):                      # i-th list entry of v in H; <= 1 matrix query
        if v[0] == 3: return (2, v[1])
        x = v[1]
        if i >= self.n: return (3, x, i - self.n)
        a = self.A[x][i]
        if self.count: self.T += 1; self.G += a
        return (v[0], i) if a else (3 - v[0], i)
    def lo(self, k): return 0.0 if k == 0 else 2.0 ** (k - 1) / self.Dp     # s_k
    def expose_next(self, v):
        k = self.k.get(v, 0); a, b = self.lo(k), self.lo(k + 1)
        p = (b - a) / (1 - a); d = self.deg(v)
        size = int(self.nprng.binomial(d, p))
        ev = self.exposed.setdefault(v, {})
        for i in self.rng.sample(range(d), size):
            u = self.nbr(v, i)
            if u in ev: continue
            if self.k.get(u, 0) <= k:
                r = self.rng.uniform(a, b); ev[u] = r; self.exposed.setdefault(u, {})[v] = r
        self.k[v] = k + 1
    def lowest(self, v, i):                   # i-th lowest-rank neighbour, 1-indexed
        if i > self.deg(v): return None
        while True:
            thr = self.lo(self.k.get(v, 0)) if self.k.get(v, 0) <= self.L else 1.0
            low = sorted((r, u) for u, r in self.exposed.get(v, {}).items() if r < thr)
            if len(low) >= i: return low[i - 1][1]
            assert self.k.get(v, 0) <= self.L
            self.expose_next(v)
    def EO(self, u, v):                       # edge (u,v), queried at endpoint u: is it in GMM?
        if (u, v) in self.eo: return self.eo[(u, v)]
        j = 1; w = self.lowest(u, j); res = True
        while w != v:
            if self.EO(w, u): res = False; break
            j += 1; w = self.lowest(u, j)
        self.eo[(u, v)] = res; return res
    def VO(self, v):                          # partner of v in GMM(H, pi) or None
        j = 1; w = self.lowest(v, j)
        while w is not None:
            if self.EO(w, v): return w
            j += 1; w = self.lowest(v, j)
        return None
    def all_vertices(self):
        for x in range(self.n):
            yield (1, x); yield (2, x)
            for t in range(self.s): yield (3, x, t)
    def complete(self):                       # expose every rank (not counted), return rank dict
        self.count = False
        for v in self.all_vertices():
            while self.k.get(v, 0) <= self.L: self.expose_next(v)
        ranks = {}
        for v in self.all_vertices():
            assert len(self.exposed.get(v, {})) == self.deg(v)
            for u, r in self.exposed[v].items():
                assert self.exposed[u][v] == r
                ranks[frozenset((u, v))] = r
        return ranks

def rand_graph(n, m, rng):
    A = [[0] * n for _ in range(n)]; c = 0
    while c < m:
        a, b = rng.randrange(n), rng.randrange(n)
        if a != b and not A[a][b]: A[a][b] = A[b][a] = 1; c += 1
    return A

def test_A():
    rng = random.Random(1)
    # A1: consistency with global greedy, shared permutation
    for trial in range(4):
        n, s = 14, 40
        A = rand_graph(n, rng.choice([5, 20, 60]), rng)
        O = HOracle(A, s, seed=100 + trial)
        ans = {(1, x): O.VO((1, x)) for x in range(n)}
        ans.update({(2, x): O.VO((2, x)) for x in range(0, n, 3)})
        ranks = O.complete()
        mate = {}
        for e in sorted(ranks, key=ranks.get):
            u, v = tuple(e)
            if u not in mate and v not in mate: mate[u] = v; mate[v] = u
        for v, w in ans.items(): assert mate.get(v) == w, (v, w, mate.get(v))
        # M1 = matched pairs inside V1 is a matching of G, maximal on V1 \ B1
        B1 = {v for v in mate if v[0] == 1 and mate[v][0] != 1}
        free = [x for x in range(n) if (1, x) not in mate]
        assert all(not A[a][b] for a in free for b in free)
    # A2: statistics, fresh permutation per start
    out = []
    for (n, m, eps) in [(60, 60, 0.5), (60, 600, 0.5), (120, 120, 0.5), (60, 60, 0.1)]:
        s = int(10 * n / eps); A = rand_graph(n, m, rng); Ts, Gs, segcost = [], [], []
        for t in range(150):
            O = HOracle(A, s, seed=1000 + t); O.VO((1, rng.randrange(n)))
            Ts.append(O.T); Gs.append(O.G)
        dbar = 2 * m / n; mT, mG = sum(Ts) / len(Ts), sum(Gs) / len(Gs)
        out.append((n, dbar, eps, round(mT, 1), round(mG, 2)))
        assert mG <= 4 * (dbar + 1) * math.log2(n), (mG, dbar)      # E[G] = O~(dbar + 1)
        assert mT <= 4 * n * math.log2(n)                          # E[T] = O~(n), independent of eps
    print("A ok; (n, dbar, eps, mean T, mean G):", out)

def gadget(P, D, q, x):
    """Theorem 2 gadget. Vertices: ('v',i),('w',i), ('a',h) in H1, ('b',h) in H2.
    x: dict (i,j)->0/1.  Returns adjacency lists (dict vertex -> list)."""
    rows_per_diff = q // D; assert D <= q and P <= q * rows_per_diff
    def h1(i, j): return ((i % rows_per_diff) * D + j) % q
    def h2(i, j): return (h1(i, j) + i // rows_per_diff) % q
    L = {('v', i): [None] * D for i in range(P)}; L.update({('w', i): [None] * D for i in range(P)})
    L.update({('a', h): [] for h in range(q)}); L.update({('b', h): [] for h in range(q)})
    for i in range(P):
        for j in range(D):
            a, b = ('a', h1(i, j)), ('b', h2(i, j)); f = x.get((i, j), 0)
            L[('v', i)][j] = ('w', i) if f else a
            L[('w', i)][j] = ('v', i) if f else b
            L[a].append(b if f else ('v', i)); L[b].append(a if f else ('w', i))
    return L

def test_B():
    rng = random.Random(2)
    for (P, D, q, k) in [(12, 3, 6, 4), (40, 5, 15, 10), (64, 8, 24, 8)]:
        L0 = gadget(P, D, q, {})
        for trial in range(20):
            rows = rng.sample(range(P), k); x = {(i, rng.randrange(D)): 1 for i in rows}
            for L in (L0, gadget(P, D, q, x)):
                for v, lst in L.items():
                    assert len(set(lst)) == len(lst) and v not in lst          # simple
                    for u in lst: assert v in L[u]                             # symmetric
                    assert len(lst) == len(L0[v])                              # degrees fixed
            Lx = gadget(P, D, q, x)
            assert sum(1 for i in rows if ('w', i) in Lx[('v', i)]) == k       # mu(G_x) >= k
            # one differing entry per (i,j) on each of the 4 lists
            diff = sum(1 for v in L0 for t in range(len(L0[v])) if L0[v][t] != Lx[v][t])
            assert diff == 4 * k
        # mu(G_0) <= 2q: every edge of G_0 has an endpoint in H1 u H2
        assert all(v[0] in 'ab' or all(u[0] in 'ab' for u in lst) for v, lst in L0.items())
    print("B ok")

def test_C():
    rng = random.Random(3)
    for _ in range(2000):
        T = rng.randrange(1, 400); bits = [1 if rng.random() < rng.random() ** 3 else 0 for _ in range(T)]
        G = sum(bits); cost, run = 0.0, 0
        for b in bits:
            run += 1
            if b: cost += math.sqrt(run); run = 0
        cost += math.sqrt(run)
        assert cost <= math.sqrt(T * (G + 1)) + 1e-9
    print("C ok")

if __name__ == "__main__":
    test_A(); test_B(); test_C()
