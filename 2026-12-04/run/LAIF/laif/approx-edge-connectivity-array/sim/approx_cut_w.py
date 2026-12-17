"""Sketch check of the weighted variant (weights 1..tau): weighted 2-out (picks proportional to weight), edge
sampling of copies Bin(w, p), successive spanning forests over entries with an available sampled copy. Each search is
charged sqrt(D/max(r,1)) (D entries, r marked entries); each weighted pick is charged sqrt(tau), each weighted degree
sqrt(tau)/eps. Reports N1 against n*tau/delta_w, estimate/lambda, and cost/(n sqrt(tau) k stages log2 n).
usage: approx_cut_w.py fam n_list tau [eps] [reps]"""
import sys, math, random, networkx as nx

class DSU:
    def __init__(s, n): s.p = list(range(n))
    def f(s, x):
        while s.p[x] != x: s.p[x] = s.p[s.p[x]]; x = s.p[x]
        return x
    def u(s, a, b): a, b = s.f(a), s.f(b); s.p[a] = b; return a != b

def fam(name, n, tau, rng):
    G = nx.Graph(); G.add_nodes_from(range(n)); h = n // 2
    if name == "ringw":            # ring of 8 cliques, random weights inside, 3 light edges between neighbours
        s = n // 8
        for c in range(8):
            for a in range(s):
                for b in range(a + 1, s): G.add_edge(c * s + a, c * s + b, weight=rng.randint(1, tau))
            for _ in range(3): G.add_edge(c * s + rng.randrange(s), ((c + 1) % 8) * s + rng.randrange(s), weight=1)
    elif name == "heavymatch":     # two halves; in each half a heavy perfect matching plus light random edges; light cross edges
        for side in (0, h):
            for a in range(0, h - 1, 2): G.add_edge(side + a, side + a + 1, weight=tau)
            for _ in range(4 * h):
                a, b = rng.sample(range(h), 2)
                if not G.has_edge(side + a, side + b): G.add_edge(side + a, side + b, weight=1)
        for _ in range(n // 8):
            a, b = rng.randrange(h), h + rng.randrange(h)
            if not G.has_edge(a, b): G.add_edge(a, b, weight=1)
    elif name == "twoclw":         # two cliques with random weights, cross edges weight tau
        for a in range(n):
            for b in range(a + 1, n):
                if (a < h) == (b < h): G.add_edge(a, b, weight=rng.randint(1, tau))
        for _ in range(4): G.add_edge(rng.randrange(h), h + rng.randrange(h), weight=tau)
    else: raise ValueError(name)
    return G

def run_once(G, tau, eps, rng):
    n = G.number_of_nodes(); adj = {v: list(G[v]) for v in G}; W = lambda a, b: G[a][b]["weight"]
    wdeg = {v: sum(W(v, x) for x in adj[v]) for v in G}; delta = min(wdeg.values())
    cost = n * math.sqrt(tau) / eps + 2 * n * math.sqrt(tau); stages = 0
    d = DSU(n)
    for v in G:
        for w in rng.choices(adj[v], weights=[W(v, x) for x in adj[v]], k=2): d.u(v, w)
    sup = {v: d.f(v) for v in G}; N1 = len(set(sup.values()))
    k0 = math.log(n) / eps ** 2; k = math.ceil(2 * k0); lam_hat = 1; salt = rng.random()
    while True:
        if lam_hat >= 4 * delta: return delta, cost, N1, delta, stages
        p = min(1.0, k0 / lam_hat); stages += 1
        copies = {}
        for a, b in G.edges():
            e = (min(a, b), max(a, b)); r = random.Random(hash((e, salt, lam_hat)))
            copies[e] = sum(r.random() < p for _ in range(W(a, b)))
        used = {}
        for i in range(k):
            dc = DSU(n)
            for v in G: dc.u(v, sup[v])
            while True:
                comps = {}
                for v in G: comps.setdefault(dc.f(v), []).append(v)
                if len(comps) == 1: break
                picks = []
                for c, vs in comps.items():
                    D = sum(len(adj[v]) for v in vs)
                    marks = [(v, w) for v in vs for w in adj[v] if dc.f(w) != c and copies[(min(v, w), max(v, w))] > used.get((min(v, w), max(v, w)), 0)]
                    cost += math.sqrt(D / max(len(marks), 1))
                    if marks: picks.append(rng.choice(marks))
                merged = False
                for v, w in picks:
                    if dc.u(v, w):
                        e = (min(v, w), max(v, w)); used[e] = used.get(e, 0) + 1; merged = True
                if not merged: break
        H = nx.Graph(); H.add_nodes_from(set(sup.values()))
        for e, c in used.items():
            a, b = sup[e[0]], sup[e[1]]
            if a != b: H.add_edge(a, b, weight=H[a][b]["weight"] + c if H.has_edge(a, b) else c)
        lh = 0 if not nx.is_connected(H) else (nx.stoer_wagner(H)[0] if H.number_of_nodes() > 1 else 10**9)
        if lh < k: return min(delta, lh / p), cost, N1, delta, stages
        lam_hat *= 2

if __name__ == "__main__":
    tau = int(sys.argv[3]); eps = float(sys.argv[4]) if len(sys.argv) > 4 else 0.5; reps = int(sys.argv[5]) if len(sys.argv) > 5 else 6
    for n in map(int, sys.argv[2].split(",")):
        rng = random.Random(n); G = fam(sys.argv[1], n, tau, rng); lam = nx.stoer_wagner(G)[0]
        runs = [run_once(G, tau, eps, rng) for _ in range(reps)]
        est = min(r[0] for r in runs); dw = runs[0][3]
        k = math.ceil(2 * math.log(n) / eps ** 2)
        norm = sum(r[1] / (n * math.sqrt(tau) * k * max(r[4], 1) * math.log2(n)) for r in runs) / reps
        print(sys.argv[1], "n", n, "tau", tau, "lam", lam, "delta_w", dw, "N1", runs[0][2], "n*tau/delta_w %.1f" % (n * tau / dw),
              "est/lam %.3f" % (est / lam), "cost/(n sqrt(tau) k stages log n) %.3f" % norm, flush=True)
        assert abs(est / lam - 1) <= eps, "estimate off"
