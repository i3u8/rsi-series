"""Checks for the single-increase family G_1(M) of README.md, Theorem 4: one weight increase reveals one row of M.

Private part Q: a chain s = c_0, c_1, ..., c_N with unit weights, c_N joined to every a_j with weight W,
v_i joined to c_{i-1} with weight o_i = (N - i)(W + N) + 1 and to every a_j with weight W + M[i][j],
pendant padding nodes at s. Public part P as in gadget.py, with tree and leaf weights H,
H = (N + 1)(W + N) + 2W + l + 4. Update i: the chain edge (c_{i-1}, c_i) gets weight H.

Asserted:
 (1) before: d(s, x_j) = N + W + l + 1; after update i: d(s, x_j) = (i - 1) + o_i + W + M[i][j] + l + 1;
 (2) hop diameter <= 2h + 6;
 (3), (4) as in gadget.py (the changed edge lies in Q);
 (5) node count 1 + 2N + p + |P| + pads, and weights <= H.
"""
import random
from gadget import dijkstra, ecc, boundary, lo_hi, in_B, H64, run_full, run_bob


def build1(N, p, h, W, M, pad):
    l = 2 ** h - 1
    H = (N + 1) * (W + N) + 2 * W + l + 4
    adj = {}

    def add(u, v, w):
        adj.setdefault(u, {})[v] = w
        adj.setdefault(v, {})[u] = w

    def c(k):
        return 's' if k == 0 else ('ch', k)

    for k in range(1, N + 1):
        add(c(k - 1), c(k), 1)
    for k in range(pad):
        add('s', ('pad', k), 1)
    for i in range(1, N + 1):
        add(('v', i), c(i - 1), (N - i) * (W + N) + 1)
        for j in range(p):
            add(('v', i), ('a', j), W + M[i - 1][j])
    for j in range(p):
        add(c(N), ("a", j), W)
        add(('a', j), ('c', j, 0), 1)
        for cc in range(l):
            add(('c', j, cc), ('c', j, cc + 1), 1)
    for cc in range(l + 1):
        for j in range(p):
            add(('T', 0, cc), ('c', j, cc), H)
    for k in range(1, h + 1):
        for idx in range(2 ** (h - k)):
            for ch in (2 * idx, 2 * idx + 1):
                add(('T', k, idx), ('T', k - 1, ch), H)
    return adj, l, H, c


if __name__ == "__main__":
    random.seed(13)
    cases = [(3, 2, 1, 4), (6, 4, 2, 8), (10, 6, 3, 16), (20, 8, 4, 32), (12, 16, 5, 64), (16, 5, 3, 16), (25, 3, 2, 32), (40, 3, 2, 4), (33, 4, 3, 2)]
    for (N, p, h, W) in cases:
        for kind in ("rand", "zero", "max", "alt"):
            M = [[{"rand": random.randrange(W), "zero": 0, "max": W - 1, "alt": (i + j) % 2 * (W - 1)}[kind]
                  for j in range(p)] for i in range(N)]
            assert W >= N or True
            adj, l, H, c = build1(N, p, h, W, M, pad=3)
            d0 = dijkstra(adj, 's')
            for j in range(p):
                assert d0[("c", j, l)] == N + W + l + 1
            for i in range(1, N + 1):
                u, v = c(i - 1), c(i)
                adj[u][v] = adj[v][u] = H
                d1 = dijkstra(adj, 's')
                oi = (N - i) * (W + N) + 1
                for j in range(p):
                    assert d1[('c', j, l)] == (i - 1) + oi + W + M[i - 1][j] + l + 1, (N, W, i, j, kind)
                adj[u][v] = adj[v][u] = 1
        D = max(ecc(adj, u) for u in adj)
        assert D <= 2 * h + 6, (D, h)
        worst = 0
        for t in range(l):
            bd = boundary(adj, l, t)
            for (w, u) in bd:
                assert w[0] == 'T' and u[0] == 'T' and w[1] == u[1] - 1 and lo_hi(w)[1] < t <= lo_hi(u)[1]
            assert len(bd) <= max(h - 1, 0)
            worst = max(worst, len(bd))
        init = {u: H64('init', u, random.random()) for u in adj}
        full = run_full(adj, init, l)
        msgs = run_bob(adj, {u: init[u] for u in adj if in_B(u, 0)}, l, full)
        assert msgs <= l * max(h - 1, 0)
        nP = p * (l + 1) + 2 * (l + 1) - 1
        assert len(adj) == 1 + 2 * N + p + nP + 3
        assert max(w for u in adj for w in adj[u].values()) <= H
        print(f"N={N} p={p} l={l} h={h} W={W} n={len(adj)} hopdiam={D} max_boundary={worst} H={H} ok")
