"""Theorem 1 (random 2-out contraction + exact quotient) and Theorem 3 (lower-bound family) checks.
usage: dense_cut.py trials seed"""
import sys, math, random, itertools
import networkx as nx

def planted(rng, n, parts, p_in, lam):
    """parts dense random blocks, joined in a cycle by lam random edges per consecutive pair."""
    G = nx.Graph(); G.add_nodes_from(range(n))
    blocks = [list(range(i * n // parts, (i + 1) * n // parts)) for i in range(parts)]
    for B in blocks:
        for u, v in itertools.combinations(B, 2):
            if rng.random() < p_in: G.add_edge(u, v)
    for i in range(parts):
        A, B = blocks[i], blocks[(i + 1) % parts]
        while sum(1 for u in A for v in G[u] if v in set(B)) < lam:
            G.add_edge(rng.choice(A), rng.choice(B))
        if parts == 2: break
    return G

def mincut(G):
    if not nx.is_connected(G): return 0
    return nx.stoer_wagner(G)[0]

def run_once(G, rng, k, T):
    """returns lambda_Q or None (no cut <= T in quotient), and the number of parts t"""
    H = nx.Graph(); H.add_nodes_from(G)
    for v in G:
        nb = list(G[v])
        for _ in range(k): H.add_edge(v, rng.choice(nb))
    comp = {}
    for i, C in enumerate(nx.connected_components(H)):
        for v in C: comp[v] = i
    t = max(comp.values()) + 1
    w = {}
    for u, v in G.edges():
        a, b = comp[u], comp[v]
        if a != b: w[(min(a, b), max(a, b))] = w.get((min(a, b), max(a, b)), 0) + 1
    # merge pairs with weight > T (safe), exact weights for the rest
    uf = nx.utils.UnionFind(range(t))
    for (a, b), c in w.items():
        if c > T: uf.union(a, b)
    Q = nx.Graph(); Q.add_nodes_from({uf[a] for a in range(t)})
    for (a, b), c in w.items():
        A, B = uf[a], uf[b]
        if A != B: Q.add_edge(A, B, weight=Q[A][B]["weight"] + c if Q.has_edge(A, B) else c)
    if Q.number_of_nodes() < 2: return None, t
    if nx.is_connected(Q): lq, (side, _) = nx.stoer_wagner(Q)
    else: lq, side = 0, next(iter(nx.connected_components(Q)))
    side = set(side); S = {v for v in G if uf[comp[v]] in side}
    assert 0 < len(S) < len(G) and sum(1 for u, v in G.edges() if (u in S) != (v in S)) == lq   # a real cut of G
    return (lq if lq <= T else None), t

def theorem_a(G, rng, true):
    """returns output, max parts, delta, fraction of runs at the final T that hit the true value"""
    n = G.number_of_nodes(); k = 2; delta = min(d for _, d in G.degree())   # random 2-out contraction
    best, T, tmax, hit = delta, 1, 0, 0.0
    while T <= 2 * delta:
        vals = []
        for _ in range(3 * math.ceil(math.log2(n))):
            lq, t = run_once(G, rng, k, T); tmax = max(tmax, t)
            if lq is not None:
                assert lq >= true          # every quotient cut is a real cut of G
                vals.append(lq)
        if vals:
            best = min(best, min(vals)); hit = sum(v == true for v in vals) / (3 * math.ceil(math.log2(n))); break
        T *= 2
    return best, tmax, delta, hit

def lb_family(q, r, x):
    """2611.17845 Sec 4-5 core with z replaced by a q-clique Z attached to a_1..a_r."""
    G = nx.Graph()
    A = [("a", i) for i in range(q)]; B = [("b", i) for i in range(q)]
    C = [("c", i) for i in range(q)]; D = [("d", i) for i in range(q)]; Z = [("z", i) for i in range(q)]
    for X in (A, B, C, D, Z): G.add_edges_from(itertools.combinations(X, 2))
    for i in range(q):
        for j in range(q):
            if x[i][j]: G.add_edges_from([(A[i], B[j]), (C[i], D[j])])
            else: G.add_edges_from([(A[i], D[j]), (C[i], B[j])])
    for i in range(r): G.add_edge(Z[i], A[i])
    return G

if __name__ == "__main__":
    trials, seed = int(sys.argv[1]), int(sys.argv[2]); rng = random.Random(seed)
    ok = inrange = 0; rates = []
    for tr in range(trials):
        n = rng.choice([200, 300, 400]); parts = rng.choice([2, 3]); lam = rng.randint(1, 3)
        G = planted(rng, n, parts, rng.choice([0.7, 0.9]), lam)
        true = mincut(G); got, t, delta, hit = theorem_a(G, rng, true)
        rates.append((round(t * delta / n, 2), round(hit, 2)))
        assert got == true, (tr, n, parts, lam, true, got)
        ok += 1
    print("Theorem 1 checks passed:", ok)
    print("(t delta / n, fraction of repetitions keeping a minimum cut):", sorted(rates))
    for q in (8, 10, 12):
        for r in range(1, q // 2 + 1):
            p = (r + 1) // 2
            for wgt in (p - 1, p + 1):
                cells = rng.sample(range(q * q), wgt); x = [[0] * q for _ in range(q)]
                for c in cells: x[c // q][c % q] = 1
                G = lb_family(q, r, x)
                assert min(d for _, d in G.degree()) >= q - 1
                lam = mincut(G)
                assert lam == min(2 * wgt, r), (q, r, wgt, lam)
                assert (lam < r) == (wgt == p - 1)
                assert q - 1 > r                     # a cut splitting a clique costs more than Z alone
                cl = {"a": 0, "b": 1, "c": 2, "d": 3, "z": 4}
                vals = []
                for mask in range(1, 16):            # shores that keep all five cliques whole (z on the far side)
                    S = {v for v in G if mask >> cl[v[0]] & 1}
                    vals.append(sum(1 for u, v in G.edges() if (u in S) != (v in S)))
                assert min(vals) == lam and vals.count(lam) == 1, (q, r, wgt, sorted(vals)[:3])   # unique minimum cut
    print("Theorem 3 family checks passed")
