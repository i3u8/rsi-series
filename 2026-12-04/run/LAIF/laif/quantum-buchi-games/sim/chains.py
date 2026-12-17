"""Many-round instances for Theorems 1 and 2: chains of traps that force Theta(n) rounds or
Theta(n/s) fallback attractors, plus randomly perturbed copies. Asserts correctness and bounds."""
import math, random, sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from games_sim import attr, buchi_classical, buchi_quantum, reach_quantum

def empty(n): return [[0] * n for _ in range(n)]

def chain_singletons(m):
    """u_i (P0, not B) -> u_i, b_i ; b_i (P0, B) -> u_{i-1}. One trap per round, m rounds."""
    n = 2 * m + 1; adj = empty(n); own = [0] * n; B = set()
    u = lambda i: 2 * i; b = lambda i: 2 * i - 1
    adj[u(0)][u(0)] = 1
    for i in range(1, m + 1):
        adj[u(i)][u(i)] = 1; adj[u(i)][b(i)] = 1; adj[b(i)][u(i - 1)] = 1; B.add(b(i))
    return n, adj, own, B

def chain_heavy_p0(m, s):
    """Cluster K_i of s+1 P0 non-B vertices, complete (heavy rows); K_i -> b_i in B; b_i -> K_{i-1}.
    Each round S* = K_i (case (a) of the size lemma): forces a fallback per round."""
    q = s + 1; n = m * (q + 1) + q; adj = empty(n); own = [0] * n; B = set()
    K = lambda i: list(range(i * (q + 1), i * (q + 1) + q))
    for i in range(m + 1):
        for x in K(i):
            for y in K(i): adj[x][y] = 1
        if i >= 1:
            bi = i * (q + 1) - 1; B.add(bi)
            for x in K(i): adj[x][bi] = 1
            for y in K(i - 1): adj[bi][y] = 1
    return n, adj, own, B

def chain_heavy_p1(m, s):
    """Case (b): a_1..a_q (P1, not B) -> all c_j; c_j (P0, not B) -> a_j, b_i; b_i (P0, B) -> c's of i-1.
    a's are heavy, every c_j has q priority-1 in-neighbours (not in-light), so no E_s edge."""
    q = s + 1; blk = 2 * q + 1; n = (m + 1) * blk; adj = empty(n); own = [0] * n; B = set()
    for i in range(m + 1):
        a = [i * blk + j for j in range(q)]; c = [i * blk + q + j for j in range(q)]; bi = i * blk + 2 * q
        for x in a: own[x] = 1
        for x in a:
            for y in c: adj[x][y] = 1
        for j in range(q): adj[c[j]][a[j]] = 1
        if i >= 1:
            B.add(bi)
            for y in c: adj[y][bi] = 1
            for y in range((i - 1) * blk + q, (i - 1) * blk + 2 * q): adj[bi][y] = 1
        else:
            own[bi] = 1; adj[bi][a[0]] = 1   # extra vertex of block 0, not in B
    return n, adj, own, B

def noisy(n, adj, own, B, rng, p):
    """Add each edge independently with probability p, then relabel the vertices at random."""
    adj = [row[:] for row in adj]
    for u in range(n):
        for v in range(n):
            if rng.random() < p: adj[u][v] = 1
    perm = list(range(n)); rng.shuffle(perm)
    adj2 = empty(n); own2 = [0] * n
    for u in range(n):
        own2[perm[u]] = own[u]
        for v in range(n): adj2[perm[u]][perm[v]] = adj[u][v]
    return n, adj2, own2, {perm[b] for b in B}

def check(name, inst, s_list, rng, need_fb=None):
    n, adj, own, B = inst
    W = buchi_classical(n, adj, own, B); worst = 0.0; out = []
    for s in s_list:
        Wq, fb, it, mc = buchi_quantum(n, adj, own, B, s, rng)
        assert Wq == W, (name, "mismatch", s)
        assert fb <= n / (s + 1) + 1, (name, "fallbacks", fb, n, s)
        bound = 2 * n * (6 * math.sqrt(n * (s + 1)) + 2 * math.sqrt(n) * math.log2(n))
        worst = max(worst, mc / bound); out.append((s, it, fb))
        if need_fb and s == need_fb[0]: assert fb >= need_fb[1], (name, "expected many fallbacks", fb)
    A, c, rf = reach_quantum(n, adj, own, B, rng)
    assert A == attr(n, adj, own, 0, B, set(range(n)))
    return n, len(W), out, worst, c / (n ** 1.5 * math.log2(n))

if __name__ == "__main__":
    rng = random.Random(1)
    print(check("singletons", chain_singletons(25), (1, 2, 4), rng))
    for s in (1, 2, 3):
        m = 50 // (s + 2)
        print("heavy_p0 s=%d" % s, check("heavy_p0", chain_heavy_p0(m, s), (s,), rng, need_fb=(s, m)))
        m = 50 // (2 * s + 3)
        print("heavy_p1 s=%d" % s, check("heavy_p1", chain_heavy_p1(m, s), (s,), rng, need_fb=(s, m)))
    worst = (0, 0)
    for t in range(120):
        s = rng.choice((1, 2, 3)); kind = rng.randrange(3)
        base = [chain_singletons(rng.randrange(3, 15)), chain_heavy_p0(rng.randrange(2, 8), s),
                chain_heavy_p1(rng.randrange(2, 6), s)][kind]
        inst = noisy(*base, rng, rng.choice((0.0, 0.005, 0.02, 0.05)))
        r = check("noisy", inst, (1, 2, 4, 8), rng)
        worst = (max(worst[0], r[3]), max(worst[1], r[4]))
    print("noisy chains ok; max maint/bound %.3f, max reach cost/(n^1.5 log n) %.3f" % worst)
