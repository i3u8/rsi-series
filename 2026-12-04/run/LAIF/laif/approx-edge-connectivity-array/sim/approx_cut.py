"""Sketch check of the approximate edge connectivity algorithm (adjacency array model, simple graphs).
2-out contraction ([7] of the README), edge sampling by an edge hash ([8]), k successive maximal spanning forests of the sample by
Boruvka; each component search is charged sqrt(D'_C / max(r_C, 1)) (Grover cost, D'_C = non-hole entries of C,
r_C = marked entries). Reports cost/n and estimate/lambda. usage: approx_cut.py fam n_list [eps] [reps]"""
import sys, math, random, networkx as nx

class DSU:
    def __init__(s, n): s.p = list(range(n))
    def f(s, x):
        while s.p[x] != x: s.p[x] = s.p[s.p[x]]; x = s.p[x]
        return x
    def u(s, a, b): a, b = s.f(a), s.f(b); s.p[a] = b; return a != b

def fam(name, n, rng):
    G = nx.Graph(); G.add_nodes_from(range(n)); h = n // 2
    if name == "twocl":            # two cliques, lam = n/8 random cross edges
        for a in range(n):
            for b in range(a + 1, n):
                if (a < h) == (b < h): G.add_edge(a, b)
        while G.number_of_edges() < 2 * (h * (h - 1) // 2) + n // 8: G.add_edge(rng.randrange(h), h + rng.randrange(h))
    elif name == "gnp": G = nx.gnp_random_graph(n, 0.5, seed=rng.randrange(10**9))
    elif name == "ring":           # ring of 8 cliques, consecutive cliques joined by 3 edges (lam = 6)
        s = n // 8
        for c in range(8):
            for a in range(s):
                for b in range(a + 1, s): G.add_edge(c * s + a, c * s + b)
            for _ in range(3): G.add_edge(c * s + rng.randrange(s), ((c + 1) % 8) * s + rng.randrange(s))
    elif name == "ringsq":         # ring of about sqrt(n) cliques of size sqrt(n), 4 edges between neighbours
        s = int(n ** 0.5); c = n // s
        for i in range(c):
            for a in range(s):
                for b in range(a + 1, s): G.add_edge(i * s + a, i * s + b)
            for _ in range(4): G.add_edge(i * s + rng.randrange(s), ((i + 1) % c) * s + rng.randrange(s))
        for v in range(c * s, n): G.add_edge(v, 0); G.add_edge(v, 1); G.add_edge(v, 2); G.add_edge(v, 3); G.add_edge(v, 4); G.add_edge(v, 5); G.add_edge(v, 6); G.add_edge(v, 7); G.add_edge(v, 8)
    elif name == "lowdeg":         # dense clique plus vertices of degree sqrt(n) attached to it (trivial cuts)
        k = n - int(n ** 0.5)
        for a in range(k):
            for b in range(a + 1, k): G.add_edge(a, b)
        for v in range(k, n):
            for w in rng.sample(range(k), int(n ** 0.5)): G.add_edge(v, w)
    else: raise ValueError(name)
    return G

def run_once(G, eps, rng):
    n = G.number_of_nodes(); adj = {v: list(G[v]) for v in G}; deg = {v: len(adj[v]) for v in G}
    delta = min(deg.values()); cost = 0.0; stages = 0
    d = DSU(n)
    for v in G:
        for w in rng.choices(adj[v], k=2): d.u(v, w)   # 2-out with replacement, as in [7] of the README
    sup = {v: d.f(v) for v in G}; N1 = len(set(sup.values()))
    k0 = math.log(n) / eps ** 2; k = math.ceil(2 * k0); lam_hat = 1
    salt = rng.random()
    while True:
        if lam_hat >= 2 * delta: return delta, cost / (k * max(stages, 1) * math.log2(n)), N1   # cap before the stage: estimate +inf
        p = min(1.0, k0 / lam_hat); stages += 1
        samp = lambda a, b: random.Random(hash((min(a, b), max(a, b), salt))).random() < p
        used = set(); forests = []
        for i in range(k):
            dc = DSU(n); fe = []
            for v in G: dc.u(v, sup[v])          # components start as super-vertices
            while True:
                comps = {}
                for v in G: comps.setdefault(dc.f(v), []).append(v)
                if len(comps) == 1: break
                merged = False; picks = []
                for c, vs in comps.items():
                    D = sum(deg[v] for v in vs) - sum(1 for v in vs for w in adj[v] if (min(v, w), max(v, w)) in used)
                    marks = [(v, w) for v in vs for w in adj[v] if dc.f(w) != c and (min(v, w), max(v, w)) not in used and samp(v, w)]
                    cost += math.sqrt(max(D, 1) / max(len(marks), 1))
                    if marks: picks.append(rng.choice(marks))
                for v, w in picks:
                    if dc.u(v, w): fe.append((min(v, w), max(v, w))); merged = True
                if not merged: break
            used |= set(fe); forests.append(fe)
        H = nx.Graph(); H.add_nodes_from(set(sup.values()))
        for e in used:
            a, b = sup[e[0]], sup[e[1]]
            if a != b: H.add_edge(a, b, weight=H[a][b]["weight"] + 1 if H.has_edge(a, b) else 1)
        lh = 0 if not nx.is_connected(H) else (nx.stoer_wagner(H)[0] if H.number_of_nodes() > 1 else 10**9)
        if lh < k: return min(delta, lh / p), cost / (k * stages * math.log2(n)), N1
        lam_hat *= 2

if __name__ == "__main__":
    eps = float(sys.argv[3]) if len(sys.argv) > 3 else 0.5; reps = int(sys.argv[4]) if len(sys.argv) > 4 else 3
    for n in map(int, sys.argv[2].split(",")):
        rng = random.Random(n); G = fam(sys.argv[1], n, rng); lam = nx.stoer_wagner(G)[0]
        runs = [run_once(G, eps, rng) for _ in range(reps)]
        est = min(r[0] for r in runs); cost = sum(r[1] for r in runs) / reps
        print(sys.argv[1], "n", n, "m", G.number_of_edges(), "lam", lam, "delta", min(d for _, d in G.degree()),
              "N1", runs[0][2], "est/lam %.3f" % (est / lam), "cost/(n k stages log n) %.3f" % (cost / n), flush=True)
        assert abs(est / lam - 1) <= 2 * eps, "estimate off"
