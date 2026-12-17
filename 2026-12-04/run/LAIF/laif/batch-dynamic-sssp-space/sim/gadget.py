"""Checks for the lower-bound family G(M) of README.md (batch-dynamic exact SSSP, one decrease).

Private part Q: source s, v_1..v_N, a_1..a_p, pendant padding nodes at s.
Public part P: paths c_{j,0..l} (unit weights), complete binary tree over leaves t_0..t_l (l+1 = 2^h),
leaf t_c joined to every c_{j,c}; tree and leaf edges weight H.
w(s,v_i) = H, w(v_i,a_j) = W + M[i][j] (0 <= M < W), w(a_j,c_{j,0}) = 1, H = 2W + l + 2.
Update (alpha = 1, a decrease): w(s,v_i) := 1.

Asserted:
 (1) d'(s, x_j) = W + M[i][j] + l + 2 for x_j = c_{j,l}, every i, j  (Lemma 1);
 (2) hop diameter <= 2h + 6  (all pairs BFS);
 (3) moving cut: with B_t = {c_{j,c}: c >= t} u {tree u: hi(u) >= t}, every edge (w,u) with u in B_{t+1},
     w notin B_t has w a tree node (left child of u), and there are <= h - 1 of them per round  (Lemma 2);
 (4) one-way simulation: for an arbitrary deterministic message/state rule, Bob's states computed from
     the initial states of P plus the boundary messages equal the true states on B_t for t <= l  (Lemma 2).
"""
import heapq, math, random, hashlib
from collections import deque


def build(N, p, h, W, M, pad=0):
    l = 2 ** h - 1
    H = 2 * W + l + 2
    adj = {}

    def add(u, v, w):
        adj.setdefault(u, {})[v] = w
        adj.setdefault(v, {})[u] = w

    for k in range(pad):
        add('s', ('pad', k), 1)
    for i in range(N):
        add('s', ('v', i), H)
        for j in range(p):
            add(('v', i), ('a', j), W + M[i][j])
    for j in range(p):
        add(('a', j), ('c', j, 0), 1)
        for c in range(l):
            add(('c', j, c), ('c', j, c + 1), 1)
    # tree node ('T', k, idx) covers leaves [idx*2^k, (idx+1)*2^k - 1]; leaves are k = 0
    for c in range(l + 1):
        for j in range(p):
            add(('T', 0, c), ('c', j, c), H)
    for k in range(1, h + 1):
        for idx in range(2 ** (h - k)):
            for ch in (2 * idx, 2 * idx + 1):
                add(('T', k, idx), ('T', k - 1, ch), H)
    return adj, l, H


def lo_hi(u):
    _, k, idx = u
    return idx * 2 ** k, (idx + 1) * 2 ** k - 1


def dijkstra(adj, s):
    d = {s: 0}
    pq = [(0, s)]
    while pq:
        du, u = heapq.heappop(pq)
        if du > d[u]:
            continue
        for v, w in adj[u].items():
            if du + w < d.get(v, math.inf):
                d[v] = du + w
                heapq.heappush(pq, (du + w, v))
    return d


def ecc(adj, src):
    d = {src: 0}
    q = deque([src])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if v not in d:
                d[v] = d[u] + 1
                q.append(v)
    assert len(d) == len(adj)  # connected
    return max(d.values())


def in_B(u, t):
    if u[0] == 'c':
        return u[2] >= t
    if u[0] == 'T':
        return lo_hi(u)[1] >= t
    return False  # Q nodes are never simulated by Bob


def boundary(adj, l, t):
    """edges (w -> u) with u in B_{t+1}, w notin B_t"""
    return [(w, u) for u in adj if in_B(u, t + 1) for w in adj[u] if not in_B(w, t)]


def H64(*xs):
    return hashlib.blake2b(repr(xs).encode(), digest_size=8).hexdigest()


def run_full(adj, init, T):
    """generic deterministic synchronous algorithm: msg(w->u) = f(state_w, u); new state = g(state, inbox)."""
    states = [dict(init)]
    for t in range(T):
        st = states[-1]
        new = {}
        for u in adj:
            inbox = sorted((repr(w), H64('m', st[w], u)) for w in adj[u])
            new[u] = H64('s', st[u], inbox)
        states.append(new)
    return states


def run_bob(adj, init_P, T, full_states):
    """Bob: knows initial states on B_0 = P; boundary messages are supplied (computed by Alice from full run)."""
    bob = {u: init_P[u] for u in adj if in_B(u, 0)}
    sent_bits = 0
    for t in range(T):
        new = {}
        for u in adj:
            if not in_B(u, t + 1):
                continue
            inbox = []
            for w in adj[u]:
                if in_B(w, t):
                    m = H64('m', bob[w], u)
                else:
                    m = H64('m', full_states[t][w], u)  # supplied by Alice
                    sent_bits += 1
                inbox.append((repr(w), m))
            new[u] = H64('s', bob[u], sorted(inbox))
        bob = new
        for u in bob:
            assert bob[u] == full_states[t + 1][u], (t, u)
    return sent_bits


if __name__ == "__main__":
    random.seed(11)
    for (N, p, h, W) in [(3, 2, 1, 4), (6, 4, 2, 8), (10, 6, 3, 16), (20, 8, 4, 32), (12, 16, 5, 64)]:
        M = [[random.randrange(W) for _ in range(p)] for _ in range(N)]
        adj, l, H = build(N, p, h, W, M, pad=3)
        s = 's'
        # (1) distances after the decrease
        d0 = dijkstra(adj, s)
        for j in range(p):
            assert d0[('c', j, l)] == H + W + min(M[i][j] for i in range(N)) + l + 1
        for i in range(N):
            adj[s][('v', i)] = adj[('v', i)][s] = 1
            d1 = dijkstra(adj, s)
            for j in range(p):
                assert d1[('c', j, l)] == W + M[i][j] + l + 2, (i, j)
            adj[s][('v', i)] = adj[('v', i)][s] = H
        # (2) hop diameter
        D = max(ecc(adj, u) for u in adj)
        assert D <= 2 * h + 6, (D, h)
        # (3) boundary of the moving cut
        worst = 0
        for t in range(l):
            bd = boundary(adj, l, t)
            for (w, u) in bd:
                assert w[0] == 'T' and u[0] == 'T' and w[1] == u[1] - 1 and lo_hi(w)[1] < t <= lo_hi(u)[1], (t, w, u)
            assert len(bd) <= max(h - 1, 0), (t, len(bd))
            worst = max(worst, len(bd))
        # (4) one-way simulation, T = l rounds (x_j = c_{j,l} in B_l)
        init = {u: H64('init', u, random.random()) for u in adj}
        full = run_full(adj, init, l)
        msgs = run_bob(adj, {u: init[u] for u in adj if in_B(u, 0)}, l, full)
        assert msgs <= l * max(h - 1, 0)
        print(f"N={N} p={p} l={l} h={h} W={W} n={len(adj)} hopdiam={D} max_boundary={worst} msgs={msgs} ok")
