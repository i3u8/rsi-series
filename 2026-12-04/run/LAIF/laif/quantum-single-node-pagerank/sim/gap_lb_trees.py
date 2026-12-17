"""Lower-bound family G_x with in-trees (README.md, Theorem 2(b)).

The family G_x of README Theorem 2 with two changes: the K middle nodes reach t through an in-tree, and the
y sources of a slot reach s_i through an in-tree, both with every out-degree 1 and every in-degree <= Delta.
Asserts, for several (D, K, Delta):
  - degrees, list lengths and the node set do not depend on x (x = 0 against x = e_i);
  - all in-degrees <= Delta and all out-degrees <= D;
  - only w(i) and s_i change their child lists and only v_a and z_i their parent lists, one position each
    (slot j in the list of v_a, position 0 in the list of z_i);
  - no multi-edges; every out-degree 1 when D = 1;
  - y = kappa K with the theorem's kappa = ceil(5 F^2 (1-alpha)^-(2L+1)) + 1, L = ceil(1/delta) + 1,
    and the actual tree depths L_t, L_s <= L;
  - the gap pi_x(t)/pi_0(t) >= 1 + (1-alpha)^(L_t+L_s+1) y/(1 + 4K) (analytic bound; the hub tree has < 2K nodes) and > F^2;
  - cases D <= K and D > K (fillers padded to the sinks), K = 1, D = Delta_in;
  - N = D K slots; sqrt(N)/(nD)^(1/4) is printed and asserted > 0.05.
Run: .conda/bin/python -I gap_lb_trees.py  (1 core, a few minutes)
"""
import math
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla

ALPHA = 0.2
F2 = 2.0                     # target factor F = sqrt(2): intervals [pi/F, F pi] disjoint iff ratio > F^2
RNG = np.random.default_rng(7)


def pagerank(out):
    n = len(out)
    rows, cols, vals = [], [], []
    for u, ch in enumerate(out):
        assert len(ch) >= 1
        for w in ch:
            rows.append(w); cols.append(u); vals.append(1.0 / len(ch))
    PT = sp.csr_matrix((vals, (rows, cols)), shape=(n, n))
    A = sp.identity(n, format="csc") - (1 - ALPHA) * PT.tocsc()
    return spla.spsolve(A, np.full(n, ALPHA / n))


def build(D, K, Delta, y, ones):
    """Slots i = (a, j), a < K, j < D; fillers of out-degree D (D >= 2) or one filler per slot (D = 1)."""
    out, depth = [], {}
    def new():
        out.append([]); return len(out) - 1
    def in_tree(leaves, root, cap):
        """Hang `leaves` below `root` by an in-tree of out-degree 1, root in-degree <= cap, others <= Delta.
        Returns the maximal number of edges from a leaf to the root."""
        level, L = list(leaves), 1
        while len(level) > cap:
            nxt = []
            for q in range(0, len(level), Delta):
                h = new()
                for v in level[q:q + Delta]:
                    out[v] = [h]
                nxt.append(h)
            level, L = nxt, L + 1
        for v in level:
            out[v] = [root]
        return L
    t = new(); out[t] = [t]
    V = [new() for _ in range(K)]
    n_before = len(out)
    L_t = in_tree(V, t, Delta - 1)                     # t keeps one in-slot for its self-loop
    hub = len(out) - n_before
    Wn = N_ = D * K
    if D > 1:
        Wn = max(D, K)
        wslot = lambda a, j: (a + j) % Wn
    else:
        wslot = lambda a, j: a
    W = [new() for _ in range(Wn)]
    S = [new() for _ in range(N_)]
    Z = [new() for _ in range(N_)]
    L_s = 0
    for i in range(N_):
        out[Z[i]] = [Z[i]]
        Y = [new() for _ in range(y)]
        L_s = max(L_s, in_tree(Y, S[i], Delta))
    sinks = [new() for _ in range(D)] if D > 1 else []
    for q in sinks:
        out[q] = [q]
    par_v = [[None] * D for _ in range(K)]
    for a in range(K):
        for j in range(D):
            i, b = a * D + j, wslot(a, j)
            if i in ones:
                par_v[a][j] = S[i]; out[S[i]] = [V[a]]; out[W[b]].append(Z[i])
            else:
                par_v[a][j] = W[b]; out[S[i]] = [Z[i]]; out[W[b]].append(V[a])
    q = 0
    for b in range(Wn):                                # pad fillers to out-degree exactly D, spread over sinks
        while len(out[W[b]]) < D:
            out[W[b]].append(sinks[q % len(sinks)]); q += 1
        assert len(out[W[b]]) == D
    inn = [[] for _ in out]
    for u, ch in enumerate(out):
        for w in ch:
            inn[w].append(u)
    for a in range(K):
        inn[V[a]] = par_v[a]                           # parent order of v_a = slot order
    return out, inn, dict(t=t, V=V, W=W, S=S, Z=Z, N=N_, L_t=L_t, L_s=L_s, hub=hub)


def kappa_of(L):
    """The constant of Theorem L: kappa = ceil(5 F^2 (1-alpha)^-(2L+1)) + 1."""
    return math.ceil(5 * F2 * (1 - ALPHA) ** -(2 * L + 1)) + 1


def theorem_y(D, K, Delta):
    """y = kappa K with L = ceil(1/delta) + 1, delta = ln Delta / ln n of the instance built with that y.
    The smallest L that is consistent (L >= the L implied by the resulting n) is used."""
    for L in range(2, 40):
        y = kappa_of(L) * K
        out, _, ix = build(D, K, Delta, y, set())
        delta = math.log(Delta) / math.log(len(out))
        if math.ceil(1 / delta) + 1 <= L:
            assert ix["L_t"] <= L and ix["L_s"] <= L          # depths within the theorem's L
            return y, L, delta
    raise AssertionError("no consistent L")


def check(D, K, Delta, label):
    y, L, delta = theorem_y(D, K, Delta)
    out0, inn0, ix = build(D, K, Delta, y, set())
    n, N, t = len(out0), ix["N"], ix["t"]
    if D == 1:
        assert all(len(c) == 1 for c in out0)               # out-degree 1 family
    for u, c in enumerate(out0):
        assert len(set(c)) == len(c)                         # no multi-edges
    pr0 = pagerank(out0)
    worst = math.inf
    for i_star in sorted(set(int(v) for v in RNG.integers(N, size=3)) | {0, N // 2, N - 1}):
        out1, inn1, ix1 = build(D, K, Delta, y, {i_star})
        assert len(out1) == n
        assert [len(x) for x in out0] == [len(x) for x in out1]
        assert [len(x) for x in inn0] == [len(x) for x in inn1]
        a, j = divmod(i_star, D)
        b = (a + j) % max(D, K) if D > 1 else a              # the filler w(i) of slot i
        ch_out = [u for u in range(n) if out0[u] != out1[u]]
        ch_in = [u for u in range(n) if inn0[u] != inn1[u]]
        assert set(ch_out) == {ix["W"][b], ix["S"][i_star]}, ch_out     # only w(i) and s_i change children
        assert set(ch_in) == {ix["V"][a], ix["Z"][i_star]}, ch_in       # only v_a and z_i change parents
        for u in ch_out:
            assert sum(p != q for p, q in zip(out0[u], out1[u])) == 1
        assert [q for q in range(D) if inn0[ix["V"][a]][q] != inn1[ix["V"][a]][q]] == [j]
        z = ix["Z"][i_star]
        assert [q for q in range(len(inn0[z])) if inn0[z][q] != inn1[z][q]] == [0]   # position 0 of z_i's list
        assert ix1["hub"] < 2 * K + 1                      # hub tree: fewer than 2K nodes besides the middles
        pr1 = pagerank(out1)
        gap = pr1[t] / pr0[t]
        bound = 1 + (1 - ALPHA) ** (ix1["L_t"] + ix1["L_s"] + 1) * y / (1 + 4 * K)
        assert gap >= bound - 1e-9, (gap, bound)
        assert gap > F2
        worst = min(worst, gap)
    din = max(len(x) for x in inn0); dout = max(len(x) for x in out0); m = sum(len(x) for x in out0)
    assert din <= Delta and dout == D
    Dpar = min(din, dout, math.sqrt(m))
    r = math.sqrt(N) / (n * Dpar) ** 0.25
    print(f"  [{label}] D={D} K={K} Delta={Delta} delta={delta:.3f} L={L} kappa={kappa_of(L)} "
          f"L_t={ix['L_t']} L_s={ix['L_s']} y={y} n={n} m={m} Din={din} gap>={worst:.2f} ratio={r:.3f}")
    return r, worst


if __name__ == "__main__":
    res = []
    print("G_x with in-trees, kappa and L as in Theorem L (L = ceil(1/delta) + 1, Delta_in = n^delta)")
    for D, K, Delta in [(1, 40, 40), (1, 120, 60), (2, 60, 40), (3, 60, 40), (8, 30, 40), (8, 60, 50),
                        (16, 16, 40), (32, 4, 40), (40, 1, 40), (64, 2, 64)]:
        res.append(check(D, K, Delta, "D>K" if D > K else "D<=K"))
    assert min(r for r, _ in res) > 0.05
    print(f"all asserts passed; min sqrt(N)/(nD)^(1/4) = {min(r for r, _ in res):.3f} (asserted > 0.05), "
          f"min gap = {min(w for _, w in res):.2f} (asserted > F^2 = {F2})")
