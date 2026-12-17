"""Exact moments of the padded k-clique-degree estimator X_v (README.md, Lemmas 1-5).

For every vertex v of a test graph we compute, by exact recursion over the chain tree
(no sampling):
  E[X_v]      must equal c_v (number of k-cliques containing v)            Lemma 1
  E[X_v^2]    <= (k-1) (2m)^{(k-2)/2} d_v c_v                              Lemma 3
  E[Q_v^2]    <= 2 + 36 b_{k-2}   (Q = number of trials, rho = 1 + sqrt 8)   Lemma 4
  E[N_v]      <= (2/theta)^{k-2} c_v / d_v   (N = completed cliques hit)   Lemma 5
  E[N_v^2]    <= k M^k E[N_v],  M = 2 sqrt 8                                Lemma 5
with theta = sqrt(mbar), mbar in {m, m/4} (the two ends of Assumption A), and theta = Delta when
Delta <= sqrt(m/4) (Theorem 2). For general theta the bounds read, with Phi = max_w |N+(w)|,
L = max(theta, Phi), rho = 1 + Phi/theta, M = 2 max(1, Phi/theta):
  E[X_v^2] <= (k-1) L^{k-2} d_v c_v,  E[Q_v^2] <= 2 + 2 b_{k-2}(rho) E_w[r_vw^2] (computed exactly),
  E[N_v] <= (2/theta)^{k-2} c_v/d_v,  E[N_v^2] <= k M^k E[N_v].
A Monte Carlo run checks unbiasedness of the sampler itself on one graph.
Run: python -I estimator_moments.py
"""
import math, random, itertools, sys
import networkx as nx

def prep(G):
    nodes = list(G.nodes())
    idx = {u: i for i, u in enumerate(nodes)}
    adj = [sorted(idx[w] for w in G[u]) for u in nodes]   # nbr(v, i) = adj[v][i]
    deg = [len(a) for a in adj]
    sets = [set(a) for a in adj]
    key = [(deg[i], i) for i in range(len(nodes))]          # degree order, ties by id
    return adj, deg, sets, key

def clique_degree(G, k):
    c = {}
    for K in nx.enumerate_all_cliques(G):
        if len(K) == k:
            for u in K: c[u] = c.get(u, 0) + 1
        elif len(K) > k:
            break
    return c

class Chain:
    def __init__(self, adj, deg, sets, key, k, theta):
        self.adj, self.deg, self.sets, self.key, self.k, self.th = adj, deg, sets, key, k, theta
    def valid(self, T, x):
        return x not in T and all(x in self.sets[u] for u in T) and self.key[T[-1]] < self.key[x]
    def stats(self, T):
        """(f, E[F^2], E[Q], E[Q^2], E[N], E[N^2]) for the ordered chain T (exact)."""
        k = self.k
        if len(T) == k:
            return (1, 1.0, 0.0, 0.0, 1.0, 1.0)
        p = min(T, key=lambda u: self.key[u])
        D = max(self.deg[p], self.th); r = math.ceil(D / self.th)
        f = 0; sF2 = 0.0; sQ = 0.0; sQ2 = 0.0; sN = 0.0; sN2 = 0.0
        for x in self.adj[p]:
            if self.valid(T, x):
                cf, cF2, cQ, cQ2, cN, cN2 = self.stats(T + (x,))
                f += cf; sF2 += cF2; sQ += cQ; sQ2 += cQ2; sN += cN; sN2 += cN2
        EY2 = D * sF2
        EF2 = EY2 / r + (1 - 1 / r) * f * f
        EZ = 1 + sQ / D; EZ2 = 1 + (2 * sQ + sQ2) / D
        EQ = r * EZ; EQ2 = r * EZ2 + r * (r - 1) * EZ * EZ
        EZn = sN / D; EZn2 = sN2 / D
        EN = r * EZn; EN2 = r * EZn2 + r * (r - 1) * EZn * EZn
        return (f, EF2, EQ, EQ2, EN, EN2)
    def vertex(self, v):
        d = self.deg[v]
        if d == 0: return (0, 0.0, 1.0, 1.0, 0.0, 0.0)
        EX = 0.0; EX2 = 0.0; EQ2 = 0.0; EN = 0.0; EN2 = 0.0
        for w in self.adj[v]:
            f, F2, Q, Q2, N, N2 = self.stats((v, w))
            EX += f; EX2 += d * F2; EQ2 += (1 + 2 * Q + Q2) / d; EN += N / d; EN2 += N2 / d
        return (EX, EX2, EQ2, EN, EN2)
    def sample(self, v, rng):
        d = self.deg[v]
        if d == 0: return 0.0
        w = self.adj[v][rng.randrange(d)]
        return d * self.sampleF((v, w), rng)
    def sampleF(self, T, rng):
        if len(T) == self.k: return 1.0
        p = min(T, key=lambda u: self.key[u])
        D = max(self.deg[p], self.th); r = math.ceil(D / self.th); tot = 0.0
        for _ in range(r):
            i = rng.random() * D
            if i < self.deg[p]:
                x = self.adj[p][int(i)]
                if self.valid(T, x): tot += D * self.sampleF(T + (x,), rng)
        return tot / r

def consts(k, rho):
    a = b = 0.0
    for _ in range(k - 2):
        a_new = 1 + rho * a; b = 2 + 2 * rho * b + a_new ** 2; a = a_new
    return b

def check(name, G, k, verbose=True):
    adj, deg, sets, key = prep(G)
    m = G.number_of_edges(); c = clique_degree(G, k); nodes = list(G.nodes())
    C = sum(c.values()) // k
    Phi = max(sum(1 for w in adj[u] if key[w] > key[u]) for u in range(len(adj)))
    assert Phi <= math.sqrt(2 * m)                                   # Fact 1
    Delta = max(deg); worst = dict(var=0.0, Q2=0.0, N=0.0, N2=0.0)
    thetas = [math.sqrt(m), math.sqrt(m / 4)] + ([Delta] if Delta <= math.sqrt(m / 4) else [])
    for th in thetas:
        ch = Chain(adj, deg, sets, key, k, th)
        Lb = max(th, Phi); rho = 1 + Phi / th; M = 2 * max(1, Phi / th); b = consts(k, rho)
        for v in range(len(adj)):
            cv = c.get(nodes[v], 0)
            EX, EX2, EQ2, EN, EN2 = ch.vertex(v)
            assert abs(EX - cv) <= 1e-9 * max(1, cv), (name, v, EX, cv)
            if deg[v]:
                Er2 = sum(math.ceil(max(min(deg[v], deg[w]), th) / th) ** 2 for w in adj[v]) / deg[v]
                if th >= math.sqrt(m / 4) - 1e-12: assert Er2 <= 18
                assert EQ2 <= 2 + 2 * b * Er2 + 1e-9, (name, v, EQ2)
            if cv:
                rv = EX2 / ((k - 1) * Lb ** (k - 2) * deg[v] * cv)
                rn = EN / ((2 / th) ** (k - 2) * cv / deg[v])
                rn2 = EN2 / (k * M ** k * EN)
                worst['var'] = max(worst['var'], rv); worst['N'] = max(worst['N'], rn)
                worst['N2'] = max(worst['N2'], rn2)
                assert rv <= 1 + 1e-9 and rn <= 1 + 1e-9 and rn2 <= 1 + 1e-9, (name, v, rv, rn, rn2)
            else:
                assert EX2 == 0 and EN == 0
            worst['Q2'] = max(worst['Q2'], EQ2)
    if verbose:
        print(f"{name:32s} k={k} n={G.number_of_nodes():5d} m={m:6d} C={C:7d} Phi={Phi:3d} "
              f"thetas={len(thetas)} var/bnd={worst['var']:.3f} maxEQ2={worst['Q2']:.2f} "
              f"EN/bnd={worst['N']:.3f} EN2/bnd={worst['N2']:.4f}")
    return C

def hub_clique(s, L):
    G = nx.complete_graph(s)
    for u in range(s):
        for j in range(L): G.add_edge(u, ('leaf', u, j))
    return G

def sociable(L, q):
    """a q-clique Q whose vertices share L common neighbours h_i (hubs with L + 2 leaves each);
    for k = q + 1 the k-cliques are Q + h_i, all L of them on one prefix (q = 2: the edge vw)."""
    G = nx.complete_graph(q)
    for i in range(L):
        for u in range(q): G.add_edge(u, ('h', i))
        for j in range(L + 2): G.add_edge(('h', i), ('l', i, j))
    return G

def wheel_k(n, k):
    """K_{k-2} joined with the cycle C_n: n k-cliques (k = 3: the wheel)."""
    G = nx.cycle_graph(n)
    for a in range(k - 2):
        for u in range(n): G.add_edge(('hub', a), u)
        for b in range(a): G.add_edge(('hub', a), ('hub', b))
    return G

def grid_diag(t, apex):
    G = nx.Graph(list(nx.grid_2d_graph(t, t).edges()) +
                 [((i, j), (i + 1, j + 1)) for i in range(t - 1) for j in range(t - 1)] +
                 [((i + 1, j), (i, j + 1)) for i in range(t - 1) for j in range(t - 1)])
    if apex:
        for u in list(G.nodes()): G.add_edge('apex', u)
    return G

def turan_planted(parts, size, planted):
    """complete multipartite K_{size,...} (no (parts+1)-clique) plus planted in-part edges."""
    G = nx.complete_multipartite_graph(*([size] * parts))
    for (p, a, b) in planted: G.add_edge(p * size + a, p * size + b)
    return G

def main():
    rng = random.Random(7)
    # Monte Carlo unbiasedness of the sampler (k = 4) on a small dense graph
    G = nx.gnp_random_graph(40, 0.45, seed=3)
    adj, deg, sets, key = prep(G); c = clique_degree(G, 4)
    ch = Chain(adj, deg, sets, key, 4, math.sqrt(G.number_of_edges()))
    v = max(range(40), key=lambda u: c.get(u, 0)); T = 20000
    est = sum(ch.sample(v, rng) for _ in range(T)) / T
    EX, EX2, *_ = ch.vertex(v); sd = math.sqrt((EX2 - EX * EX) / T)
    print(f"Monte Carlo k=4: mean {est:.2f}, exact c_v {c[v]}, sd {sd:.2f}")
    assert abs(est - c[v]) <= 5 * sd
    def fams(k):
        return [
            ("hub clique K_8 + 200 leaves each", hub_clique(8, 200)),
            ("G(300, 0.08)" if k < 5 else "G(120, 0.35)",
             nx.gnp_random_graph(300, 0.08, seed=1) if k < 5 else nx.gnp_random_graph(120, 0.35, seed=1)),
            ("Barabasi-Albert n=1500 m=4", nx.barabasi_albert_graph(1500, 4, seed=2)),
            (f"K_{k-2} join cycle C_600", wheel_k(600, k)),
            ("grid 25x25 + both diagonals" + (" + apex" if k == 5 else ""), grid_diag(25, k == 5)),
            (f"sociable {k-1}-clique, L=40 hubs", sociable(40, k - 1)),
            ("complete 4-partite K_{4x20} + 3 in-part edges",
             turan_planted(4, 20, [(0, 0, 1), (1, 2, 3), (2, 4, 5)])),
            ("powerlaw cluster n=1200", nx.powerlaw_cluster_graph(1200, 5, 0.6, seed=4)),
        ]
    for k in (3, 4, 5):
        for name, G in fams(k):
            C = check(name, G, k)
            assert C > 0, (name, k)                     # no vacuous rows
    print("all asserts passed")

if __name__ == "__main__":
    main()
