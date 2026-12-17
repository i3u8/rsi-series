"""Checks for directed cut queries (NOTES.md).

1. 2 c(S) = cut_U(S) + delta(S), U = A + A^T, delta = out - in.
2. Exhaustive n = 5: digraphs with the same cut function have the same (U, delta) and vice versa,
   and the same reachability relation; an acyclic digraph is alone in its class.
3. The exact learner of Theorem 2: Bernstein-Vazirani by statevector (fast Walsh-Hadamard), the
   bit-partition decomposition, coin-weighing designs checked injective, the sqrt(m) split, and
   the query count against the bound of Theorem 2.
4. Reconstruction of an orientation from (U, delta) by a flow; same reachability and SCCs.
5. The bounded-degree disjointness gadget of Theorem 5.
Run: .conda/bin/python -I sim/dircut_check.py   (one core, under a minute)
"""
import itertools, math, random
import numpy as np
import networkx as nx

rng = random.Random(1)


def rand_digraph(n, p):
    A = np.zeros((n, n), dtype=np.int64)
    for u in range(n):
        for v in range(n):
            if u != v and rng.random() < p:
                A[u, v] = 1
    return A


def dcut(A, S):  # S: boolean mask
    return int(A[S][:, ~S].sum())


def mask(n, X):
    m = np.zeros(n, dtype=bool)
    m[list(X)] = True
    return m


# ---------- 1. identity ----------
for _ in range(300):
    n = rng.randint(2, 9)
    A = rand_digraph(n, rng.random())
    U, d = A + A.T, A.sum(1) - A.sum(0)
    for _ in range(20):
        S = np.array([rng.random() < .5 for _ in range(n)])
        cutU = int(U[S][:, ~S].sum())
        assert 2 * dcut(A, S) == cutU + int(d[S].sum())
print("1 identity ok")

# ---------- 2. exhaustive n = 5 ----------
n = 5
arcs = [(u, v) for u in range(n) for v in range(n) if u != v]
subsets = list(itertools.product([0, 1], repeat=n))
M = np.array([[S[u] and not S[v] for (u, v) in arcs] for S in subsets], dtype=np.int16)
G = ((np.arange(2 ** len(arcs))[:, None] >> np.arange(len(arcs))) & 1).astype(np.int16)
C = G @ M.T                                     # cut function of every digraph
Adj = np.zeros((len(G), n, n), dtype=np.int16)
for k, (u, v) in enumerate(arcs):
    Adj[:, u, v] = G[:, k]
Ud = np.concatenate([(Adj + Adj.transpose(0, 2, 1)).reshape(len(G), -1),
                     Adj.sum(2) - Adj.sum(1)], axis=1)
R = (Adj + np.eye(n, dtype=np.int16)) > 0       # reflexive reachability by squaring
for _ in range(3):
    R = np.einsum('gij,gjk->gik', R.astype(np.int16), R.astype(np.int16)) > 0
Rf = R.reshape(len(G), -1).astype(np.int16)
nC = len(np.unique(C, axis=0))
assert nC == len(np.unique(Ud, axis=0)) == len(np.unique(np.concatenate([C, Ud], 1), axis=0))
assert nC == len(np.unique(np.concatenate([C, Rf], 1), axis=0))   # reachability is a class invariant
acyc = np.array([not (R[g] & R[g].T & ~np.eye(n, dtype=bool)).any() for g in range(len(G))])
_, inv, cnt = np.unique(C, axis=0, return_inverse=True, return_counts=True)
assert (cnt[inv.ravel()][acyc] == 1).all()       # a DAG is alone in its class
print(f"2 exhaustive n=5 ok: {len(G)} digraphs, {nC} classes, {acyc.sum()} DAGs all singletons")


# ---------- 3. exact learner ----------
class Oracle:
    def __init__(self, A):
        self.A, self.n, self.q = A, len(A), 0

    def c(self, X):  # uncounted evaluation, used inside a counted phase query
        return dcut(self.A, mask(self.n, X))

    def cutU(self, X):
        Xs = set(X)
        return self.c(X) + self.c([v for v in range(self.n) if v not in Xs])


def fwht(a):
    a = a.astype(float).copy()
    h = 1
    while h < len(a):
        for i in range(0, len(a), 2 * h):
            x, y = a[i:i + h].copy(), a[i + h:i + 2 * h].copy()
            a[i:i + h], a[i + h:i + 2 * h] = x + y, x - y
        h *= 2
    return a / len(a)


def bv_learn(orc, B, f, Mx, cost):
    """Learn a in [0, Mx]^B from the modular f(X) = sum_{x in X} a_x, bit by bit.
    Each level is one phase query = `cost` cut queries; checks that BV is exact."""
    k = len(B)
    if k == 0:
        return {}
    fv = np.array([f([B[j] for j in range(k) if (s >> j) & 1]) for s in range(2 ** k)])
    r = np.zeros(k, dtype=np.int64)
    for lev in range(max(1, math.ceil(math.log2(Mx + 1)))):
        sub = np.array([sum(r[j] for j in range(k) if (s >> j) & 1) for s in range(2 ** k)])
        g = ((fv - sub) >> lev) & 1
        amp = fwht(1 - 2 * g)
        idx = int(np.argmax(np.abs(amp)))
        assert abs(abs(amp[idx]) - 1) < 1e-9          # measurement outcome is certain
        r += np.array([((idx >> j) & 1) << lev for j in range(k)])
        orc.q += cost
    return {B[j]: int(r[j]) for j in range(k)}


def learn_counts(orc, Aset, B):  # vector (U(b, Aset))_{b in B}, Aset and B disjoint
    cA = orc.cutU(Aset)            # classical, 2 queries
    orc.q += 2
    f = lambda X: (orc.cutU(X) + cA - orc.cutU(list(X) + list(Aset))) // 2
    return bv_learn(orc, B, f, 2 * len(Aset), 8)


def good_design(P, d, n):
    """Random subsets of P, t = ceil(2 d log2(5n)) + 1 (or singletons if fewer),
    resampled until injective on all {0,1,2}-vectors of support <= d (offline, no queries)."""
    k = len(P)
    t = math.ceil(2 * d * math.log2(5 * n)) + 1
    if t >= k:
        return [[p] for p in P]
    vecs = [np.array(w) for w in itertools.product([0, 1, 2], repeat=k) if np.count_nonzero(w) <= d]
    while True:
        D = [[p for p in P if rng.random() < .5] for _ in range(t)]
        Mt = np.array([[p in Dj for p in P] for Dj in D], dtype=np.int64)
        keys = {tuple(Mt @ w) for w in vecs}
        if len(keys) == len(vecs):
            return D


def decode(D, P, vals, d):
    for w in itertools.product([0, 1, 2], repeat=len(P)):
        if np.count_nonzero(w) <= d and all(sum(w[P.index(p)] for p in Dj) == vj for Dj, vj in zip(D, vals)):
            return dict(zip(P, w))
    raise AssertionError("decode failed")


def learn_bipartite(orc, P, Q, Uhat):
    degQ = learn_counts(orc, P, Q)
    learn_counts(orc, Q, P)                       # degP, counted as in Theorem 2
    mH = sum(degQ.values())
    if mH == 0:
        return
    d = math.isqrt(mH - 1) + 1                    # ceil(sqrt(mH))
    low = [q for q in Q if degQ[q] <= d]
    high = [q for q in Q if degQ[q] > d]
    D = good_design(P, d, orc.n)
    meas = [learn_counts(orc, Dj, Q) for Dj in D]
    for q in low:
        row = decode(D, P, [mj[q] for mj in meas], d)
        for p in P:
            Uhat[p, q] = Uhat[q, p] = row[p]
    if high:
        assert len(high) <= d
        D2 = good_design(high, len(high), orc.n)
        meas2 = [learn_counts(orc, Dj, P) for Dj in D2]
        for p in P:
            row = decode(D2, high, [mj[p] for mj in meas2], len(high))
            for q in high:
                Uhat[p, q] = Uhat[q, p] = row[q]


def learn(A):
    orc, n = Oracle(A), len(A)
    Uhat = np.zeros((n, n), dtype=np.int64)
    for i in range(max(1, math.ceil(math.log2(n)))):
        P = [v for v in range(n) if not (v >> i) & 1]
        Q = [v for v in range(n) if (v >> i) & 1]
        learn_bipartite(orc, P, Q, Uhat)
    f = lambda X: orc.c(X) - orc.c([v for v in range(n) if v not in set(X)]) + (n - 1) * len(X)
    dl = bv_learn(orc, list(range(n)), f, 2 * (n - 1), 4)
    return Uhat, np.array([dl[v] - (n - 1) for v in range(n)]), orc.q


def bound(n, m):  # explicit query bound of Theorem 2
    L = math.ceil(math.log2(2 * n + 1))
    lg = math.ceil(math.log2(n))
    t = 2 * (math.ceil(2 * (math.isqrt(m) + 1) * math.log2(5 * n)) + 1)
    return lg * (2 + t) * (2 + 8 * L) + 4 * L


def orient(U, d):
    """An orientation with the given (U, delta), by a flow (any member of the class)."""
    n = len(U)
    A = (U == 2).astype(np.int64)
    one = [(u, v) for u in range(n) for v in range(u + 1, n) if U[u, v] == 1]
    for u, v in one:
        A[u, v] = 1
    ex = (A.sum(1) - A.sum(0) - d)
    assert (ex % 2 == 0).all()
    H = nx.DiGraph()
    H.add_nodes_from(range(n))
    for u, v in one:
        H.add_edge(u, v, capacity=1)
    for v in range(n):
        if ex[v] > 0:
            H.add_edge('s', v, capacity=int(ex[v] // 2))
        elif ex[v] < 0:
            H.add_edge(v, 't', capacity=int(-ex[v] // 2))
    val, flow = nx.maximum_flow(H, 's', 't') if 's' in H and 't' in H else (0, {})
    assert 2 * val == ex[ex > 0].sum()
    for u, v in one:
        if flow.get(u, {}).get(v, 0) == 1:
            A[u, v], A[v, u] = 0, 1
    assert ((A.sum(1) - A.sum(0)) == d).all() and ((A + A.T) == U).all()
    return A


def reach(A):
    return nx.to_numpy_array(nx.transitive_closure(nx.from_numpy_array(A, create_using=nx.DiGraph), reflexive=True)) > 0


worst = 0
for trial in range(40):
    n = rng.randint(3, 12)
    A = rand_digraph(n, rng.choice([.1, .3, .6, .9]))
    Uh, dh, q = learn(A)
    assert (Uh == A + A.T).all() and (dh == A.sum(1) - A.sum(0)).all()
    m = int(A.sum())
    assert q <= bound(n, max(m, 1)), (q, bound(n, m))
    B = orient(Uh, dh)
    assert (reach(B) == reach(A)).all()
    sccA = {frozenset(c) for c in nx.strongly_connected_components(nx.from_numpy_array(A, create_using=nx.DiGraph))}
    sccB = {frozenset(c) for c in nx.strongly_connected_components(nx.from_numpy_array(B, create_using=nx.DiGraph))}
    assert sccA == sccB
    worst = max(worst, q / bound(n, max(m, 1)))
print(f"3+4 learner exact on 40 digraphs, n <= 12; queries / bound <= {worst:.3f}")

# ---------- 5. disjointness gadget, max degree 3 ----------
for N in [2, 4, 8]:
    for _ in range(30):
        X = {i for i in range(N) if rng.random() < .4}
        Y = {i for i in range(N) if rng.random() < .4}
        T = nx.DiGraph()
        # out-tree from s to leaves l_i, in-tree from leaves r_i to t (heap numbering)
        for k in range(1, N):
            for c in (2 * k, 2 * k + 1):
                T.add_edge(('o', k), ('o', c)); T.add_edge(('i', c), ('i', k))
        leaf = lambda side, i: (side, N + i)
        fixed = T.copy()
        Al = [(leaf('o', i), ('v', i)) for i in X]
        Bo = [(('v', i), leaf('i', i)) for i in Y]
        T.add_edges_from(Al + Bo)
        T.add_nodes_from(('v', i) for i in range(N))
        assert nx.is_directed_acyclic_graph(T)
        assert max(dict(T.degree()).values()) <= 3
        assert nx.has_path(T, ('o', 1), ('i', 1)) == bool(X & Y)
        V = list(T.nodes)
        for _ in range(10):
            S = {v for v in V if rng.random() < .5}
            cut = lambda E: sum(1 for (a, b) in E if a in S and b not in S)
            assert cut(T.edges) == cut(fixed.edges) + cut(Al) + cut(Bo)
print("5 gadget ok")
