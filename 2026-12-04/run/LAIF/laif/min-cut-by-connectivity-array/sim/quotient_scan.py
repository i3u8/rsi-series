"""Theorem 1: random 2-out contraction, then the capped scan (small-cuts Section 4) on the quotient multigraph.
Asserts: forests per level, certificate property on Q, output = lambda; reports scan cost vs sqrt(2 m t k).
usage: quotient_scan.py trials seed"""
import sys, math, random, itertools
import networkx as nx
from dense_cut import planted, mincut

def parts_by_sampling(G, rng, k):
    H = nx.Graph(); H.add_nodes_from(G)
    for v in G:
        nb = list(G[v])
        for _ in range(k): H.add_edge(v, rng.choice(nb))
    comp = {}
    for i, C in enumerate(nx.connected_components(H)):
        for v in C: comp[v] = i
    return comp, max(comp.values()) + 1

def capped_scan(G, comp, t, kk, rng):
    """scan parts; returns forests (lists of (a, b) part pairs) and the cost proxy sum_i sqrt(N_i (t_i+1))"""
    members = [[] for _ in range(t)]
    for v, c in comp.items(): members[c].append(v)
    entries = [[(v, w) for v in members[i] for w in G[v] if comp[w] != i] for i in range(t)]
    N = [sum(G.degree(v) for v in members[i]) for i in range(t)]
    r = [0] * t; scanned = [False] * t; F = [[] for _ in range(kk)]; cost = 0.0
    for _ in range(t):
        cand = [i for i in range(t) if not scanned[i]]
        top = max(min(kk, r[i]) for i in cand)
        a = rng.choice([i for i in cand if min(kk, r[i]) == top]); scanned[a] = True; found = 0
        order = entries[a][:]; rng.shuffle(order)
        for (v, w) in order:
            b = comp[w]
            if not scanned[b] and r[b] < kk:
                F[r[b]].append((a, b)); r[b] += 1; found += 1
        cost += math.sqrt(N[a] * (found + 1))
    return F, cost

def check_forests(F, t):
    for Fi in F:
        U = nx.utils.UnionFind(range(t))
        for a, b in Fi:
            assert U[a] != U[b], "cycle in a forest level"
            U.union(a, b)

def quotient_graph(G, comp, t):
    Q = nx.MultiGraph(); Q.add_nodes_from(range(t))
    for u, v in G.edges():
        if comp[u] != comp[v]: Q.add_edge(comp[u], comp[v])
    return Q

def simple_weighted(M, t):
    W = nx.Graph(); W.add_nodes_from(range(t))
    for a, b in M.edges():
        W.add_edge(a, b, weight=W[a][b]["weight"] + 1 if W.has_edge(a, b) else 1)
    return W

def mc_weighted(W):
    if W.number_of_nodes() < 2: return math.inf
    if not nx.is_connected(W): return 0
    return nx.stoer_wagner(W)[0]

if __name__ == "__main__":
    trials, seed = int(sys.argv[1]), int(sys.argv[2]); rng = random.Random(seed); inrange = 0; ratios = []
    for tr in range(trials):
        n = rng.choice([150, 250, 350]); parts = rng.choice([2, 3, 4]); lam = rng.randint(1, 6)
        G = planted(rng, n, parts, rng.choice([0.6, 0.9]), lam)
        true = mincut(G); delta = min(d for _, d in G.degree()); k = 2   # random 2-out contraction
        outs = []
        for _ in range(3 * math.ceil(math.log2(n))):
            comp, t = parts_by_sampling(G, rng, k)
            kk = 1
            while True:                                    # doubling on the cap
                F, cost = capped_scan(G, comp, t, kk, rng); check_forests(F, t)
                Hk = nx.MultiGraph(); Hk.add_nodes_from(range(t)); Hk.add_edges_from(e for Fi in F for e in Fi)
                lq = mc_weighted(simple_weighted(Hk, t))
                Q = simple_weighted(quotient_graph(G, comp, t), t); lQ = mc_weighted(Q)
                assert lq >= min(kk, lQ)                    # certificate (Lemma 1) on the quotient
                if lq < kk:
                    assert lq == lQ; outs.append(lq)
                    ratios.append(cost / math.sqrt(2 * G.number_of_edges() * t * kk)); break
                if kk > 2 * delta or t == 1: break
                kk *= 2
        got = min(outs + [delta])
        assert got == true, (tr, true, got)
    print("Theorem 1 scan checks passed:", trials, "max cost/sqrt(2mtk):", round(max(ratios), 3))
