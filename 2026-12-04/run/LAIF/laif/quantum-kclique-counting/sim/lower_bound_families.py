"""Checks of the hard families behind Theorem 3 (README.md, Theorem 3).

Family E (terms m (a/k)^{k-2}/C, and m when r = 1): sets A, A', B, B' of size L = M/a, parts
S_1..S_{k-2} of size a/k. Bits (i, j), i < L, j < a: if x_ij y_ij = 0 the edges a_i a'_{i+j} and
b_{i+j} b'_i, else a_i b_{i+j} and a'_{i+j} b'_i (indices mod L). Neighbour lists are built slot by slot:
slot j < a of a_i, b_{i+j}, a'_{i+j}, b'_i belongs to bit (i, j); the remaining slots (S, or A and B for
S-vertices) are fixed.
Family B (terms n/C^{1/k} and n a^{k-1}/C): N blocks of w vertices, block i is a clique iff x_i y_i = 1,
beside a fixed k-clique-free graph of arboricity <= a.
Asserted:
  * k-clique count r (a/k)^{k-2} (resp. r binom(w, k)) when |x AND y| = r, and 0 when x, y are disjoint;
  * neighbour lists are symmetric and duplicate-free, and degrees do not depend on (x, y);
  * one-index property: every neighbour slot answer differs from the disjoint case iff its own bit index
    lies in x AND y, and every pair whose adjacency differs is attributed to exactly one index in x AND y
    (so 2 bits answer each degree, neighbour or pair query);
  * degeneracy (>= arboricity) <= a for |x AND y| <= N/2; the copy variant (M = a^2) has max degree <= 3a;
  * Family B with w the least integer with binom(w, k) >= C has between rC and r binom(w,k) cliques, w <= a.
Run: python -I lower_bound_families.py
"""
import itertools, random
from math import comb
import networkx as nx

def family_E(k, a, M, X):
    """Return (graph, neighbour lists, owner) where owner[(u, j)] is the bit index of slot j of u."""
    L = M // a; s = a // k
    S = [('s', l, t) for l in range(k - 2) for t in range(s)]
    nb = {(t, i): [] for t in ('a', 'b', 'a2', 'b2') for i in range(L)}; owner = {}
    for i in range(L):
        for j in range(a):
            I, i0 = (i + j) % L, (i - j) % L
            nb[('a', i)].append(('b', I) if (i, j) in X else ('a2', I)); owner[(('a', i), j)] = (i, j)
            nb[('b', i)].append(('a', i0) if (i0, j) in X else ('b2', i0)); owner[(('b', i), j)] = (i0, j)
            nb[('a2', i)].append(('b2', i0) if (i0, j) in X else ('a', i0)); owner[(('a2', i), j)] = (i0, j)
            nb[('b2', i)].append(('a2', I) if (i, j) in X else ('b', I)); owner[(('b2', i), j)] = (i, j)
    for i in range(L):
        nb[('a', i)] += S; nb[('b', i)] += S
    for x in S:
        nb[x] = [('a', i) for i in range(L)] + [('b', i) for i in range(L)] + [y for y in S if y[1] != x[1]]
    for u, lst in nb.items():
        assert len(set(lst)) == len(lst), ("duplicate", u)
        for v in lst: assert u in nb[v], ("asymmetric", u, v)
    G = nx.Graph([(u, v) for u, lst in nb.items() for v in lst])
    return G, nb, owner

def pair_owner(u, v, a, L):
    """The bit index a pair query (u, v) may depend on, or None if its answer is fixed."""
    for (p, q) in ((u, v), (v, u)):
        if p[0] in ('a', 'b2') and q[0] in ('b', 'a2'):   # a_i b_I, a_i a2_I, b2_i a2_I, b2_i b_I
            j = (q[1] - p[1]) % L
            if j < a: return (p[1], j)
    return None

def kcliques(G, k):
    return sum(1 for K in nx.enumerate_all_cliques(G) if len(K) == k)

def check_E(k, a, M, rng):
    L = M // a; idx = [(i, j) for i in range(L) for j in range(a)]
    G0, nb0, owner = family_E(k, a, M, set())
    assert kcliques(G0, k) == 0
    deg0 = {u: len(l) for u, l in nb0.items()}
    E0 = set(map(frozenset, G0.edges()))
    for r in (1, 3, len(idx) // 2):
        X = set(rng.sample(idx, r)); G, nb, _ = family_E(k, a, M, X)
        assert {u: len(l) for u, l in nb.items()} == deg0           # degree queries: no communication
        for (u, j), bit in owner.items():                            # neighbour queries: one index each
            assert (nb[u][j] != nb0[u][j]) == (bit in X), (u, j, bit)
        for e in set(map(frozenset, G.edges())) ^ E0:                # pair queries: one index each
            u, v = tuple(e); assert pair_owner(u, v, a, L) in X, (u, v)
        assert kcliques(G, k) == r * (a // k) ** (k - 2), (k, a, r)
        assert max(nx.core_number(G).values()) <= a                  # arboricity <= degeneracy <= a
    print(f"family E k={k} alpha={a} M={M}: n_k = r (alpha/k)^(k-2) for r up to N/2, one-index property, "
          f"degrees fixed, degeneracy {max(nx.core_number(G).values())} <= alpha, m={G.number_of_edges()}")

def family_B(k, w, N, X, a):
    G = nx.Graph()
    for c in range(3):                       # fixed k-clique-free part: disjoint copies of K_{a,a}
        for p in range(a):
            for q in range(a): G.add_edge(('L', c, p), ('R', c, q))
    for i in range(N):
        G.add_nodes_from(('blk', i, t) for t in range(w))
        if i in X:
            G.add_edges_from((('blk', i, t), ('blk', i, u)) for t, u in itertools.combinations(range(w), 2))
    return G

def check_B(k, C, N, a, rng):
    w = k
    while comb(w, k) < C: w += 1             # least w with binom(w, k) >= C
    assert w <= a
    G0 = family_B(k, w, N, set(), a); assert kcliques(G0, k) == 0
    E0 = set(map(frozenset, G0.edges()))
    for r in (1, 2):
        X = set(rng.sample(range(N), r)); G = family_B(k, w, N, X, a)
        cnt = kcliques(G, k); assert r * C <= cnt == r * comb(w, k)
        for e in set(map(frozenset, G.edges())) ^ E0:                # changes stay inside blocks of X
            u, v = tuple(e); assert u[0] == v[0] == 'blk' and u[1] == v[1] and u[1] in X
        assert max(nx.core_number(G).values()) <= a
    print(f"family B k={k} C={C}: w={w}, n_k = r binom(w,k) >= rC, degeneracy <= {a}")

def main():
    rng = random.Random(1)
    for k, a, M in ((3, 6, 72), (4, 8, 128), (5, 10, 200)):
        check_E(k, a, M, rng)
    # bounded-degree variant (Theorem 3(c)): M = a^2 per copy keeps every degree at most 3a
    for k, a in ((3, 6), (4, 8), (5, 10)):
        G, _, _ = family_E(k, a, a * a, {(0, 1)}); dmax = max(d for _, d in G.degree())
        assert dmax <= 3 * a and kcliques(G, k) == (a // k) ** (k - 2)
        print(f"family E copy k={k} alpha={a} M=alpha^2: max degree {dmax} <= 3 alpha")
    for k, C, N, a in ((3, 10, 20, 6), (4, 30, 15, 8), (5, 6, 12, 10)):
        check_B(k, C, N, a, rng)
    print("all asserts passed")

if __name__ == "__main__":
    main()
