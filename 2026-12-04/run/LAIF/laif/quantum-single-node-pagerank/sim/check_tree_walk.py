"""Degree-free implementation of the tree-size walk with path labels (README.md, Theorem 3, Lemma B).

The walk is the one of the tree-size estimator of reference [9] of README.md (arXiv:1704.06774, Algorithm 1),
with the path labels of the backtracking walk of [10].
Checks, on trees with large degree:
 1. A fixed gate list (classical reversible gates, oracle gates, one local reflection) acting on
    path-labelled basis states implements exactly the operators R_A, R_B of 1704.06774 Sec. 3.2,
    built here independently as I - 2 sum_v |s_v><s_v|/|s_v|^2 on the edge space.
 2. The number of oracle gates in the gate list is computed by running it with counting oracles:
    a gate is an oracle gate if it calls an oracle on some basis state, and no gate calls one twice.
    The count is at most 6 in the PageRank model and 4 in the children-only model, whatever the degree.
 3. Spectral facts used by 1704.06774 (eq. (11) and Lemma 4), which do not involve the degree:
    a^2 T <= sin^-2(theta/2) <= (a^2 + h) T, and |proj of e_0 on the theta-plane|^2 >= 4/9,
    with a = sqrt(2h)/delta, T = number of edges, h = depth bound, theta = smallest nonzero phase.
The PageRank-model tests include t on a self-loop and t on a 3-cycle with an in-degree-44 hub, at depths h = 1..6.
Run: nice -n 15 .conda/bin/python -I check_tree_walk.py   (1 core, about a minute)
"""
import os
for v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[v] = "1"
import random
import numpy as np

# ---------------------------------------------------------------- oracles
class PageRankOracle:
    """Functional graph f on nodes 1..N (out-degree 1), arc-centric oracles of 2403.12648:
    indeg(v), parent(v, i) = i-th in-neighbour, child(v, 1) = f(v). No reverse-index oracle."""
    def __init__(self, f):
        self.f = f
        self.calls = 0
        self.inl = {v: [] for v in f}
        for u, w in f.items():
            self.inl[w].append(u)
        for v in self.inl:
            random.shuffle(self.inl[v])          # arbitrary in-list order
    def indeg(self, v):
        self.calls += 1
        return len(self.inl[v]) if v else 0
    def parent(self, v, i):                      # tree child of v in the backward tree
        self.calls += 1
        return self.inl[v][i - 1] if v and 1 <= i <= len(self.inl[v]) else 0
    def child(self, v, i):                       # tree parent of v
        self.calls += 1
        return self.f[v] if v and i == 1 else 0

class ChildrenOracle:
    """Rooted tree, children-only model of 1704.06774: nchildren(v), kid(v, i). Arbitrary names."""
    def __init__(self, kids, root):
        self.kids, self.root = kids, root
        self.calls = 0
    def nchildren(self, v):
        self.calls += 1
        return len(self.kids.get(v, [])) if v else 0
    def kid(self, v, i):
        self.calls += 1
        k = self.kids.get(v, [])
        return k[i - 1] if v and 1 <= i <= len(k) else 0

# ---------------------------------------------------------------- abstract operator (edge space)
def abstract_tree(children_of, root, h):
    """Unfold: tree vertices are index paths. Returns list of paths (index 0 = root) and parent map."""
    paths, node = [()], {(): root}
    q = [()]
    while q:
        P = q.pop()
        if len(P) == h:
            continue
        for i, c in enumerate(children_of(node[P]), 1):
            Q = P + (i,)
            paths.append(Q); node[Q] = c; q.append(Q)
    return paths, node

def abstract_R(paths, alpha, parity):
    """R_A (parity 0) or R_B (parity 1) of 1704.06774 Sec. 3.2 on the edge space.
    Basis index of path Q = edge into Q (for the root: the extra edge e_{T+1})."""
    idx = {P: j for j, P in enumerate(paths)}
    m = len(paths)
    R = np.eye(m)
    kids = {P: [] for P in paths}
    for P in paths[1:]:
        kids[P[:-1]].append(P)
    for P in paths:
        if len(P) % 2 != parity:
            continue
        s = np.zeros(m)
        s[idx[P]] = 1.0
        w = alpha if P == () else 1.0
        for Q in kids[P]:
            s[idx[Q]] = w
        R -= 2 * np.outer(s, s) / (s @ s)
    return R                                     # for parity 1 the root edge is untouched: R_B

# ---------------------------------------------------------------- gate engine
# basis state: tuple (k, P, X, U, L, D, C); P is a tuple of length H (0 padded).
# PageRank model: X = graph node at the end of the path.
# Children model: P holds (index, name) pairs, X unused (0); the name of the end vertex is P[k-1][1].
def apply(gates, vec, O=None, flags=None):
    """Applies the gate list. With O and flags: flags[j] is set if gate j calls an oracle on some basis
    state; a gate may call an oracle at most once per basis state (one query per gate)."""
    for j, g in enumerate(gates):
        out = {}
        if g[0] == "perm":
            f = g[1]
            for b, a in vec.items():
                before = O.calls if O is not None else 0
                nb = f(b)
                if O is not None:
                    assert O.calls - before <= 1, "gate makes more than one query"
                    if O.calls > before:
                        flags[j] = True
                assert nb not in out, "gate not injective on support"
                out[nb] = a
        else:                                    # local reflection on L, no oracle call
            refl = g[1]
            for b, a in vec.items():
                before = O.calls if O is not None else 0
                for nb, c in refl(b):
                    out[nb] = out.get(nb, 0.0) + a * c
                assert O is None or O.calls == before
        vec = {b: a for b, a in out.items() if abs(a) > 1e-14}
    return vec

def setP(P, pos, val):
    P = list(P); P[pos] = val; return tuple(P)

def reflection(alpha, parity):
    def refl(b):
        k, P, X, U, L, D, C = b
        if parity == 1 and k == 0:               # guard: R_B leaves the extra edge e_{T+1} alone (load-bearing)
            return [(b, 1.0)]
        w = np.array([1.0] + [alpha if k == 0 else 1.0] * D)
        w /= np.linalg.norm(w)
        res = [(b, 1.0 if L > D else 0.0)] if L > D else []
        if L <= D:
            for L2 in range(D + 1):
                res.append(((k, P, X, U, L2, D, C), (1.0 if L2 == L else 0.0) - 2 * w[L] * w[L2]))
        return res
    return refl

def gates_pagerank(O, alpha, parity, h):
    """Gate list for R_A / R_B in the PageRank model."""
    is_child = lambda k: k > 0 and k % 2 != parity
    def g1(b):                                   # C ^= [state is a child edge of its star]
        k, P, X, U, L, D, C = b; return (k, P, X, U, L, D, C ^ int(is_child(k)))
    def g2(b):                                   # ORACLE, ctrl C: U ^= child(X, 1) (tree parent)
        k, P, X, U, L, D, C = b; return (k, P, X, U ^ (O.child(X, 1) if C else 0), L, D, C)
    def g3(b):                                   # ctrl C: pop last index into L, k -= 1
        k, P, X, U, L, D, C = b
        if not C: return b
        return (k - 1, setP(P, k - 1, L), X, U, P[k - 1], D, C)
    def g3i(b):
        k, P, X, U, L, D, C = b
        if not C: return b
        return (k + 1, setP(P, k, L), X, U, P[k], D, C)
    def g4(b):                                   # ORACLE, ctrl C: X ^= parent(U, L) -> X = 0
        k, P, X, U, L, D, C = b; return (k, P, X ^ (O.parent(U, L) if C else 0), U, L, D, C)
    def g5(b):                                   # ctrl C: swap X, U
        k, P, X, U, L, D, C = b; return (k, P, U, X, L, D, C) if C else b
    def g6(b):                                   # C ^= [L != 0]
        k, P, X, U, L, D, C = b; return (k, P, X, U, L, D, C ^ int(L != 0))
    def g7(b):                                   # ORACLE: D ^= indeg(X), ctrl [k < h] (truncation)
        k, P, X, U, L, D, C = b; return (k, P, X, U, L, D ^ (O.indeg(X) if k < h else 0), C)
    fwd = [("perm", g1), ("perm", g2), ("perm", g3), ("perm", g4), ("perm", g5), ("perm", g6), ("perm", g7)]
    inv = [("perm", g7), ("perm", g6), ("perm", g5), ("perm", g4), ("perm", g3i), ("perm", g2), ("perm", g1)]
    return fwd + [("refl", reflection(alpha, parity))] + inv

def gates_children(O, alpha, parity, h):
    """Gate list in the children-only model: P stores (index, name) pairs, no parent oracle."""
    is_child = lambda k: k > 0 and k % 2 != parity
    name = lambda P, k: O.root if k == 0 else P[k - 1][1]   # classical read of the stack
    def g1(b):
        k, P, X, U, L, D, C = b; return (k, P, X, U, L, D, C ^ int(is_child(k)))
    def g4(b):                                   # ORACLE, ctrl C: top name ^= kid(parent name, top index)
        k, P, X, U, L, D, C = b
        if not C: return b
        j, c = P[k - 1]
        return (k, setP(P, k - 1, (j, c ^ O.kid(name(P, k - 1), j))), X, U, L, D, C)
    def g3(b):                                   # ctrl C: pop (j, 0) into L, k -= 1
        k, P, X, U, L, D, C = b
        if not C: return b
        j, c = P[k - 1]; assert c == 0
        return (k - 1, setP(P, k - 1, (L, 0)), X, U, j, D, C)
    def g3i(b):
        k, P, X, U, L, D, C = b
        if not C: return b
        j, c = P[k]
        return (k + 1, setP(P, k, (L, 0)), X, U, j, D, C)
    def g6(b):
        k, P, X, U, L, D, C = b; return (k, P, X, U, L, D, C ^ int(L != 0))
    def g7(b):                                   # ORACLE: D ^= nchildren(name), ctrl [k < h]
        k, P, X, U, L, D, C = b; return (k, P, X, U, L, D ^ (O.nchildren(name(P, k)) if k < h else 0), C)
    fwd = [("perm", g1), ("perm", g4), ("perm", g3), ("perm", g6), ("perm", g7)]
    inv = [("perm", g7), ("perm", g6), ("perm", g3i), ("perm", g4), ("perm", g1)]
    return fwd + [("refl", reflection(alpha, parity))] + inv

# ---------------------------------------------------------------- checks
def check(label, model, O, root, h, deltas=(0.5, 0.2)):
    if model == "pr":
        paths, node = abstract_tree(lambda v: [O.parent(v, i) for i in range(1, O.indeg(v) + 1)], root, h)
        enc = lambda P: (len(P), tuple(P) + (0,) * (h - len(P)), node[P], 0, 0, 0, 0)
        mk = gates_pagerank
    else:
        paths, node = abstract_tree(lambda v: O.kids.get(v, []), root, h)
        enc = lambda P: (len(P), tuple((P[i], node[P[:i + 1]]) for i in range(len(P)))
                         + ((0, 0),) * (h - len(P)), 0, 0, 0, 0, 0)
        mk = gates_children
    T = len(paths) - 1                           # edges
    dmax = max(len([Q for Q in paths if Q[:-1] == P and Q]) for P in paths[:200])
    dec = {enc(P): j for j, P in enumerate(paths)}
    for delta in deltas:
        alpha = np.sqrt(2 * h) / delta
        Rs = []
        for parity in (0, 1):
            gates = mk(O, alpha, parity, h)
            flags = [False] * len(gates)
            Rabs = abstract_R(paths, alpha, parity)
            Rimp = np.zeros_like(Rabs)
            for j, P in enumerate(paths):
                outv = apply(gates, {enc(P): 1.0}, O, flags)
                for b, a in outv.items():
                    assert b in dec, "amplitude left the valid subspace or ancilla not clean"
                    Rimp[dec[b], j] += a
            err = np.abs(Rimp - Rabs).max()
            assert err < 1e-12, err
            nq = sum(flags)                      # computed number of oracle gates per R
            assert nq <= (6 if model == "pr" else 4), nq
            Rs.append(Rabs)
        assert np.abs(Rs[0] - Rs[1]).max() > 0.1     # negative control: the comparison separates R_A from R_B
        U = Rs[1] @ Rs[0]
        ev, V = np.linalg.eig(U)
        ph = np.angle(ev)
        theta = np.min(np.abs(ph[np.abs(ph) > 1e-7]))
        x = 1 / np.sin(theta / 2) ** 2
        lo, hi = alpha ** 2 * T, (alpha ** 2 + h) * T
        assert lo * (1 - 1e-9) <= x <= hi * (1 + 1e-9), (x, lo, hi)
        sel = np.abs(np.abs(ph) - theta) < 1e-6
        Q, _ = np.linalg.qr(V[:, sel])
        ov = np.linalg.norm(Q.conj().T[:, 0]) ** 2   # e_0 = edge into root = index 0
        assert ov >= 4 / 9 - 1e-9, ov
        Test = 1 / (alpha ** 2 * np.sin(theta / 2) ** 2)
        print(f"{label:34s} T={T:5d} h={h:3d} dmax={dmax:4d} delta={delta:.1f} "
              f"oracle gates/R={nq} Test/T={Test / T:.4f} (<= {1 + h / alpha**2:.4f}) overlap={ov:.3f}")

def main():
    random.seed(1)
    # PageRank model: functional graphs, t possibly on a cycle (self-loop), unfolded to depth h.
    d = 300
    f = {1: 1}; f.update({v: 1 for v in range(2, d + 2)})            # t = 1 with self-loop, d leaves
    check("PR: self-loop star, d=300", "pr", PageRankOracle(f), 1, 3)
    K = 30
    f = {1: 1}; nxt = 2                                               # t <- K hubs <- K leaves each
    for a in range(K):
        hub = nxt; f[hub] = 1; nxt += 1
        for _ in range(K):
            f[nxt] = hub; nxt += 1
    check("PR: two-level, in-degree 31", "pr", PageRankOracle(f), 1, 3)
    N = 500                                                           # skewed random functional graph
    targets = list(range(1, 9))
    f = {v: (random.choice(targets) if random.random() < 0.5 else random.randint(1, N)) for v in range(1, N + 1)}
    t = max(range(1, N + 1), key=lambda v: sum(1 for u in f if f[u] == v))
    O = PageRankOracle(f)
    check("PR: skewed random, N=500", "pr", O, t, 3)
    # t = 1 on a 3-cycle 1 -> 2 -> 3 -> 1, hub 4 -> 1 with 44 leaves -> 4; several depths
    f = {1: 2, 2: 3, 3: 1, 4: 1}
    f.update({v: 4 for v in range(5, 49)})
    for h in (1, 2, 4, 5, 6):
        check(f"PR: 3-cycle + hub 44, h={h}", "pr", PageRankOracle(f), 1, h)
    # children-only model: broom = path of length 12, then 400 leaves; names are random integers.
    names = random.sample(range(1, 10 ** 6), 500)
    kids = {names[i]: [names[i + 1]] for i in range(12)}
    kids[names[12]] = names[13:413]
    check("CH: broom depth 13, d=400", "ch", ChildrenOracle(kids, names[0]), names[0], 13)
    kids = {}                                                         # random tree, heavy-tailed degrees
    pool, todo, used = iter(random.sample(range(1, 10 ** 6), 5000)), [], 1
    root = next(pool); todo = [(root, 0)]
    while todo and used < 700:
        v, dep = todo.pop(0)
        if dep >= 6: continue
        k = min(int(random.paretovariate(0.9)), 150)
        kids[v] = [next(pool) for _ in range(k)]; used += k
        todo += [(c, dep + 1) for c in kids[v]]
    check("CH: random heavy-tailed, depth<=6", "ch", ChildrenOracle(kids, root), root, 6)
    print("all asserts passed")

if __name__ == "__main__":
    main()
