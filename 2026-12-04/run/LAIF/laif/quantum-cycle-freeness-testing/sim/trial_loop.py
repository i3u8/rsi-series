"""Trial loop of the one-sided cycle-freeness tester: the lazy random walks of [2] (README references) on the random subdivision G_tau,
with the pair relation "some vertex of G_tau is reached by walk prefixes of both path parities".

Checks (asserts):
 1. Forests: G_tau is bipartite for every sampled tau, and the relation never fires in many walks.
 2. Far families: every fired pair yields a closed odd walk in G_tau, from which a simple cycle of G is
    extracted and verified edge by edge.
 3. Walks until the first fired pair, from one start, stay O(sqrt N) (median <= 3 sqrt N).
The walk length L = ceil(log2 N)^2 (times 9 for paths of 3) is a practical choice, not the L of [2]; the script tests the trial
loop and the certificate, not the constants of the analysis.
"""
import math, random, statistics, sys
from collections import deque

D = 3  # degree bound


def relabel(adj, rng):
    """Random vertex names and random port order (the tester knows neither)."""
    n = len(adj); perm = list(range(n)); rng.shuffle(perm)
    out = [None] * n
    for v, nb in enumerate(adj):
        nb = [perm[u] for u in nb]; rng.shuffle(nb); out[perm[v]] = nb
    return out


def hard_family(n, rng):
    """Hamiltonian cycle plus a random perfect matching (the one-sided lower-bound family of [3])."""
    assert n % 2 == 0
    adj = [[(v - 1) % n, (v + 1) % n] for v in range(n)]
    p = list(range(n)); rng.shuffle(p)
    for a, b in zip(p[::2], p[1::2]):
        if b in adj[a]:            # keep the graph simple: skip a matching edge parallel to the cycle
            continue
        adj[a].append(b); adj[b].append(a)
    return relabel(adj, rng)


def half_subdivided_cubic(k, rng):
    """Random cubic configuration graph, each edge subdivided w.p. 1/2, a pendant leaf on every third core
    vertex, made simple by dropping loops and parallel edges."""
    stubs = [v for v in range(k) for _ in range(3)]; rng.shuffle(stubs)
    adj = [[] for _ in range(k)]
    for a, b in zip(stubs[::2], stubs[1::2]):
        if a == b or b in adj[a]:
            continue
        if rng.random() < 0.5:
            x = len(adj); adj.append([a, b]); adj[a].append(x); adj[b].append(x)
        else:
            adj[a].append(b); adj[b].append(a)
    for v in range(0, k, 3):
        x = len(adj); adj.append([v]); adj[v].append(x)
    return relabel(adj, rng)


def subdivided_cubic(k, l, rng):
    """Cubic configuration graph with every edge replaced by a path of l edges."""
    stubs = [v for v in range(k) for _ in range(3)]; rng.shuffle(stubs)
    adj = [[] for _ in range(k)]
    for a, b in zip(stubs[::2], stubs[1::2]):
        if a == b:
            continue
        prev = a
        for _ in range(l - 1):
            x = len(adj); adj.append([prev]); adj[prev].append(x); prev = x
        adj[prev].append(b); adj[b].append(prev)
    return relabel(adj, rng)


def spanning_forest(adj, rng):
    """BFS forest of adj from random roots: a forest that agrees with adj on most of its entries."""
    n = len(adj); seen = [False] * n; out = [[] for _ in range(n)]
    order = list(range(n)); rng.shuffle(order)
    for r in order:
        if seen[r]:
            continue
        seen[r] = True; q = deque([r])
        while q:
            v = q.popleft()
            for u in adj[v]:
                if not seen[u]:
                    seen[u] = True; out[v].append(u); out[u].append(v); q.append(u)
    return out


def random_tree(n, rng):
    """Random tree of maximum degree 3 by random attachment to vertices of degree < 3."""
    adj = [[]]; free = [0]
    for v in range(1, n):
        i = rng.randrange(len(free)); u = free[i]
        adj.append([u]); adj[u].append(v); free.append(v)
        if len(adj[u]) == D:
            free[i] = free[-1]; free.pop()
    return relabel(adj, rng)


def is_forest(adj):
    m = sum(len(nb) for nb in adj) // 2
    comp = 0; seen = [False] * len(adj)
    for r in range(len(adj)):
        if not seen[r]:
            comp += 1; seen[r] = True; st = [r]
            while st:
                v = st.pop()
                for u in adj[v]:
                    if not seen[u]:
                        seen[u] = True; st.append(u)
    return m == len(adj) - comp


class Tau:
    """tau: E -> {1, 2}, a uniformly random function on the edges, sampled lazily (classical data)."""
    def __init__(self, rng):
        self.rng = rng; self.t = {}

    def __call__(self, u, v):
        e = (u, v) if u < v else (v, u)
        if e not in self.t:
            self.t[e] = self.rng.choice((1, 2))
        return self.t[e]


def gtau_bipartite(adj, tau):
    """Exact 2-colouring of G_tau: colour difference across e is tau(e) mod 2 (path of tau(e) edges)."""
    col = [None] * len(adj)
    for r in range(len(adj)):
        if col[r] is None:
            col[r] = 0; st = [r]
            while st:
                v = st.pop()
                for u in adj[v]:
                    c = col[v] ^ (tau(v, u) & 1)
                    if col[u] is None:
                        col[u] = c; st.append(u)
                    elif col[u] != c:
                        return False
    return True


def walk(adj, tau, s, L, rng, counter):
    """Lazy walk of [2] with L steps on G_tau from original vertex s. Vertices of G_tau: int v, or (u, w) with
    u < w for the auxiliary vertex of a subdivided edge. Returns the list of (vertex, path parity)."""
    v = s; par = 0; trace = [(v, 0)]
    for _ in range(L):
        i = rng.randrange(2 * D)
        if isinstance(v, tuple):          # auxiliary vertex: neighbours are its two ends, no query
            if i < 2:
                v = v[i]; par ^= 1
        elif i < D:
            counter[0] += 1               # one neighbour query (v, i) to G
            if i < len(adj[v]):
                u = adj[v][i]
                v = u if tau(v, u) == 1 else (min(v, u), max(v, u)); par ^= 1
        trace.append((v, par))
    return trace


def odd_cycle_from_closed_walk(w):
    """w: closed walk (w[0] == w[-1]) of odd length in G_tau. Returns a simple odd cycle (list, no repeat)."""
    while True:
        pos = {}
        for i, x in enumerate(w[:-1]):
            if x in pos:
                j = pos[x]; a = w[j:i + 1]; b = w[:j] + w[i:]
                w = a if (len(a) - 1) % 2 == 1 else b
                break
            pos[x] = i
        else:
            return w[:-1]


def to_G_cycle(cyc):
    """Contract auxiliary vertices: the cycle in G is the sequence of original vertices."""
    return [x for x in cyc if not isinstance(x, tuple)]


def check_G_cycle(adj, c):
    assert len(c) >= 3 and len(set(c)) == len(c), c
    for a, b in zip(c, c[1:] + c[:1]):
        assert b in adj[a], (a, b)


def walks_until_pair(adj, tau, s, L, rng, cap):
    """Runs walks from s until two prefixes (same or different walks) reach a vertex with both parities.
    Returns (number of walks, queries, certificate cycle in G or None)."""
    first = {}  # vertex of G_tau -> (parity, walk index, step)
    traces = []; q = [0]
    for j in range(cap):
        tr = walk(adj, tau, s, L, rng, q); traces.append(tr)
        for t, (x, p) in enumerate(tr):
            if x not in first:
                first[x] = (p, j, t)
            elif first[x][0] != p:
                _, j2, t2 = first[x]
                a = [y for y, _ in traces[j2][:t2 + 1]]       # s .. x, parity p'
                b = [y for y, _ in tr[:t + 1]]                # s .. x, parity p
                # drop lazy repeats (stays) so consecutive entries are edges of G_tau
                a = [y for i2, y in enumerate(a) if i2 == 0 or y != a[i2 - 1]]
                b = [y for i2, y in enumerate(b) if i2 == 0 or y != b[i2 - 1]]
                closed = a + b[::-1][1:]
                assert (len(closed) - 1) % 2 == 1
                return j + 1, q[0], to_G_cycle(odd_cycle_from_closed_walk(closed))
    return cap, q[0], None


def main():
    rng = random.Random(20261202)
    out = []
    # 1. forests: tau never makes G_tau non-bipartite, and the relation never fires
    forests = []
    for n in (2000, 8000):
        forests.append(("BFS forest of hard family", spanning_forest(hard_family(n, rng), rng)))
        forests.append(("BFS forest of half-subdiv. cubic", spanning_forest(half_subdivided_cubic(n // 2, rng), rng)))
        forests.append(("random tree, max degree 3", random_tree(n, rng)))
    fired = 0
    for name, F in forests:
        assert is_forest(F)
        n = len(F); L = math.ceil(math.log2(n)) ** 2
        for _ in range(5):
            tau = Tau(rng); assert gtau_bipartite(F, tau)
            s = rng.randrange(n)
            k, _, cyc = walks_until_pair(F, tau, s, L, rng, 20 * int(math.sqrt(n)))
            fired += cyc is not None
        out.append(f"forest  {name:28s} n={n:6d}: 5 taus, {20*int(math.sqrt(n))} walks each, fired 0")
    assert fired == 0

    # 2. and 3. far families
    # third entry: factor on L; long degree-2 paths (smaller epsilon) need longer walks, as in [2]
    fams = [("hard (cycle+matching)", lambda n: hard_family(n, rng), 1),
            ("cubic, half subdivided", lambda n: half_subdivided_cubic(n // 2, rng), 1),
            ("cubic, paths of 3", lambda n: subdivided_cubic(n // 3, 3, rng), 9)]
    for name, gen, fac in fams:
        for n in (1000, 4000, 16000):
            G = gen(n); N = len(G); L = fac * math.ceil(math.log2(N)) ** 2
            assert not is_forest(G)
            ks, qs, lens = [], [], []
            for _ in range(15):
                tau = Tau(rng); s = rng.randrange(N)
                k, qn, cyc = walks_until_pair(G, tau, s, L, rng, 50 * int(math.sqrt(N)))
                if cyc is not None:
                    check_G_cycle(G, cyc); lens.append(len(cyc))
                ks.append(k); qs.append(qn)
            med = statistics.median(ks)
            line = (f"far     {name:28s} N={N:6d} L={L:3d}: median walks {med:6.1f} = {med/math.sqrt(N):.3f} sqrt N, "
                    f"median queries {statistics.median(qs):8.0f}, cycles found {len(lens)}/15, "
                    f"median cycle length {statistics.median(lens) if lens else 0}")
            out.append(line); print(line, flush=True)
            assert med <= 3 * math.sqrt(N), line
    print("\n".join(out))
    print("all asserts passed")


if __name__ == "__main__":
    main()
