"""Checks for README.md, Theorems 7 (undirected (5 - eps)-approximate distances) and 8 (directed reachability).

Public part P: as in gadget.py (p paths of l + 1 nodes, complete binary tree with leaves t_0..t_l, leaf t_c joined
to every c_{j,c}); the moving cut and the one-way simulation checked there apply unchanged.

(A) Theorem 7. q prime, r <= q slopes. Nodes v_(x,y) for the q^2 points of the affine plane over F_q, nodes a_(m,c)
    for the r q lines y = m x + c with slope m < r. Edge v_P - a_L iff P lies on L (the incidence graph G0, which
    has no 4-cycle). Bit b(P, L) per edge: weight K if b = 1 and 5K if b = 0, K = ceil(4(l + 2)/eps). Tree, leaf and
    s - v edges weight H = 5K + l + 3, all other edges weight 1. Update P lowers w(s, v_P) to 1.
    Asserted for every update P and every line L through P: d'(s, x_L) = K + l + 2 if b = 1 and = 5K + l + 2 if
    b = 0, and (5 - eps)(K + l + 2) < 5K + l + 2; G0 has no 4-cycle; every point lies on exactly r lines; the hop
    diameter is at most 2h + 6; the largest weight is H.
(B) Theorem 8. Network of gadget.py (all edges v_i - a_j). Arcs (marked, directed): s -> pad, v_i -> a_j iff
    M[i][j] = 1, a_j -> c_{j,0}, c_{j,c} -> c_{j,c+1}. Tree, leaf and s - v_i edges carry messages only. Update i
    adds the arc s -> v_i. Asserted: x_j = c_{j,l} has directed hop distance l + 3 if M[i][j] = 1 and is
    unreachable otherwise.
"""
import heapq, math, random
from collections import deque
from fractions import Fraction


def tree_and_paths(p, h, add):
    l = 2 ** h - 1
    for j in range(p):
        add(('a', j), ('c', j, 0), 'ac')
        for c in range(l): add(('c', j, c), ('c', j, c + 1), 'path')
    for c in range(l + 1):
        for j in range(p): add(('T', 0, c), ('c', j, c), 'tree')
    for k in range(1, h + 1):
        for idx in range(2 ** (h - k)):
            for ch in (2 * idx, 2 * idx + 1): add(('T', k, idx), ('T', k - 1, ch), 'tree')
    return l


def dijkstra(adj, s):
    d = {s: 0}; pq = [(0, s)]
    while pq:
        du, u = heapq.heappop(pq)
        if du > d[u]: continue
        for v, w in adj[u].items():
            if du + w < d.get(v, math.inf): d[v] = du + w; heapq.heappush(pq, (du + w, v))
    return d


def hops(adj, s):
    d = {s: 0}; dq = deque([s])
    while dq:
        u = dq.popleft()
        for v in adj[u]:
            if v not in d: d[v] = d[u] + 1; dq.append(v)
    return d


def plane(q, r):
    """Lines y = m x + c, m < r: index j = m q + c; returns incidence lists of points (index x q + y)."""
    pts = [[] for _ in range(q * q)]
    for m in range(r):
        for c in range(q):
            for x in range(q): pts[x * q + (m * x + c) % q].append(m * q + c)
    return pts


def check_girth(q, r, h, bits, eps, pad=2):
    pts = plane(q, r); N, p = q * q, r * q
    lines = [[] for _ in range(p)]
    for P, Ls in enumerate(pts):
        assert len(Ls) == r
        for L in Ls: lines[L].append(P)
    for P in range(N):                      # no 4-cycle: two points share at most one line
        for P2 in range(P + 1, N): assert len(set(pts[P]) & set(pts[P2])) <= 1
    l = 2 ** h - 1; c0 = l + 2
    K = math.ceil(4 * c0 / eps); H = 5 * K + l + 3
    assert (5 - Fraction(eps)) * (K + c0) < 5 * K + c0
    for P in range(N):
        adj = {}

        def add(u, v, kind, w=None):
            if w is None: w = {'ac': 1, 'path': 1, 'tree': H, 'pad': 1}[kind]
            adj.setdefault(u, {})[v] = w; adj.setdefault(v, {})[u] = w
        tree_and_paths(p, h, add)
        for k in range(pad): add('s', ('pad', k), 'pad')
        for Q in range(N):
            add('s', ('v', Q), 'sv', 1 if Q == P else H)
            for L in pts[Q]: add(('v', Q), ('a', L), 'va', K if bits[(Q, L)] else 5 * K)
        d = dijkstra(adj, 's')
        for L in pts[P]:
            want = K + c0 if bits[(P, L)] else 5 * K + c0
            assert d[('c', L, l)] == want, (q, r, h, P, L)
        assert max(w for u in adj for w in adj[u].values()) == H
        if P == 0:
            D = max(max(hops(adj, u).values()) for u in adj)
            assert D <= 2 * h + 6, D
    return N, p


def check_directed(N, p, h, M, pad=2):
    l = 2 ** h - 1
    for i in range(N):
        out = {}
        arc = lambda u, v: out.setdefault(u, set()).add(v)
        und = {}

        def add(u, v, kind):
            und.setdefault(u, set()).add(v); und.setdefault(v, set()).add(u)
            if kind in ('ac', 'path'): arc(u, v)
        tree_and_paths(p, h, add)
        for k in range(pad): add('s', ('pad', k), 'pad'); arc('s', ('pad', k))
        for a in range(N):
            add('s', ('v', a), 'sv')
            for j in range(p):
                add(('v', a), ('a', j), 'va')
                if M[a][j]: arc(('v', a), ('a', j))
        arc('s', ('v', i))
        d = {'s': 0}; dq = deque(['s'])
        while dq:
            u = dq.popleft()
            for v in out.get(u, ()):
                if v not in d: d[v] = d[u] + 1; dq.append(v)
        for j in range(p):
            if M[i][j]: assert d[('c', j, l)] == l + 3
            else: assert ('c', j, l) not in d
        assert all(v in und[u] for u in out for v in out[u])   # every arc is an edge of the network


if __name__ == "__main__":
    rng = random.Random(11); runs = 0
    for (q, r, h) in [(2, 2, 1), (3, 2, 1), (3, 3, 2), (5, 3, 2), (5, 5, 1), (7, 4, 2), (7, 7, 3)]:
        for eps in (Fraction(1, 2), Fraction(1, 10), Fraction(1, 1000)):
            for trial in range(4):
                pts = plane(q, r)
                prob = [0, 1, 0.5, 0.2][trial]
                bits = {(P, L): int(rng.random() < prob) for P in range(q * q) for L in pts[P]}
                check_girth(q, r, h, bits, eps); runs += 1
    for (N, p, h) in [(3, 3, 1), (4, 5, 2), (6, 4, 3), (5, 9, 4)]:
        for trial in range(6):
            M = [[int(rng.random() < 0.5) for _ in range(p)] for _ in range(N)]
            if trial == 0: M = [[0] * p for _ in range(N)]
            if trial == 1: M = [[1] * p for _ in range(N)]
            check_directed(N, p, h, M); runs += 1
    print('ok', runs, 'instances, all updates, all outputs')
