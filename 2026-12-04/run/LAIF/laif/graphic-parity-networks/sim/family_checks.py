"""Checks for the finiteness theorem of the README ( G_{a,b} = K_1 v K_{a,b}).
1. F0 by exhaustive 0-1 BFS on all connected graphs with n <= 4: min number of non-binary outputs is >= n - 1
   (non-edge pairs allowed as free binary outputs), and the invariant NB + bin >= dim E on random circuits.
2. Final optimisation and algebra of the theorem in exact arithmetic over a grid.
3. Random perfect networks with heavy terms (weight >= 3) on small G_{a,b}; family_bound.analyse in both orientations.
usage: family_checks.py [f0] [algebra] [heavy]"""
import sys, os, random, itertools
from fractions import Fraction as Fr
from collections import deque
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
wt = lambda x: bin(x).count("1")

def f0_bfs(n, edges):
    need = {(1 << u) | (1 << v): k for k, (u, v) in enumerate(edges)}
    start = (tuple(1 << i for i in range(n)), 0); full = (1 << len(edges)) - 1
    dist = {start: 0}; dq = deque([start]); best = None
    while dq:
        st = dq.popleft(); rows, cov = st; d = dist[st]
        if rows == start[0] and cov == full: return d      # 0-1 BFS: first pop of the goal is optimal
        for c in range(n):
            for t in range(n):
                if c == t: continue
                new = rows[t] ^ rows[c]; w = 0 if wt(new) == 2 else 1
                st2 = (rows[:t] + (new,) + rows[t + 1:], cov | (1 << need[new]) if new in need else cov)
                if dist.get(st2, 99) > d + w:
                    dist[st2] = d + w; (dq.append if w else dq.appendleft)(st2)
    return best

def rank(vs):
    b = []
    for v in vs:
        for x in b: v = min(v, v ^ x)
        if v: b.append(v)
    return len(b)

def f0():
    import networkx as nx
    for n in (2, 3, 4):
        for G in nx.graph_atlas_g():
            if len(G) == n and nx.is_connected(G):
                d = f0_bfs(n, list(G.edges())); assert d is not None and d >= n - 1, (n, list(G.edges()), d)
                print("F0 n=%d m=%d: min non-binary outputs %d >= %d" % (n, G.number_of_edges(), d, n - 1))
    rng = random.Random(1)                     # invariant J: NB_t + bin_t >= dim span(even terms seen so far)
    for _ in range(3000):
        n = rng.randint(2, 8); rows = [1 << i for i in range(n)]; ev = []; nb = 0
        for _ in range(60):
            c, t = rng.sample(range(n), 2); rows[t] ^= rows[c]
            if wt(rows[t]) != 2: nb += 1
            if wt(rows[t]) % 2 == 0: ev.append(rows[t])
            assert nb + sum(wt(r) == 2 for r in rows) >= rank(ev)
    print("F0 invariant NB + bin >= dim E: ok on 3000 random circuits")

def algebra():
    for a in range(1, 41):
        for b in range(1, 121):
            f = lambda S: b + 1 + S - min(3 * S, a + Fr(b - 1 - S, 2))
            Sx = Fr(2 * a + b - 1, 7); val = Fr(5 * b + 9 - 4 * a, 7)
            assert f(Sx) == val
            assert all(f(Fr(k, 7)) >= val for k in range(0, 7 * (a + b) + 8))      # min over a fine grid of S >= 0
            # sum delta <= 3(a+b) - ab  and  >= val   <=>   7ab <= 25a + 16b - 9
            assert (val <= 3 * (a + b) - a * b) == (7 * a * b <= 25 * a + 16 * b - 9)
    lo = [(a, b) for a in range(3, 60) for b in range(a, 600) if 7*a*b <= 25*a + 16*b - 9 and 7*a*b <= 25*b + 16*a - 9]
    assert lo == [(3, b) for b in range(3, 14)] + [(4, b) for b in range(4, 8)] + [(5, 5), (5, 6)], lo
    # integer version: S integer, V3 integer
    io = [(a, b) for a in range(3, 12) for b in range(a, 40)
          if all(min(b + 1 + S - min(3 * S, (2 * a + b - 1 - S) // 2) for S in range(0, a + b + 1)) <= 3 * (x + y) - x * y
                 for (a, b, x, y) in ((a, b, a, b), (b, a, a, b)))]
    print("algebra ok; open pairs:", lo); print("with integer S, V3:", io)

def rand_perfect(a, b, rng, budget=200000, heavy=True):
    """randomised DFS for a perfect network of G_{a,b}; heavy outputs tried first"""
    n, z = a + b + 1, a + b
    E = {(1 << i) | (1 << j) for i in range(a) for j in range(a, a + b)} | {(1 << z) | (1 << i) for i in range(z)}
    ident = tuple(1 << i for i in range(n)); m = len(E); path = []; cnt = [0]
    def dfs(rows, cov, nb):
        if len(cov) == m and rows == ident: return True
        cnt[0] += 1
        if cnt[0] > budget or sum(r != (1 << i) for i, r in enumerate(rows)) > nb: return False
        mv = []
        for c in range(n):
            for t in range(n):
                if c == t: continue
                new = rows[t] ^ rows[c]
                if wt(new) == 2:
                    if new in E and new not in cov: mv.append((rng.random() + 1, c, t, new))
                elif nb > 0: mv.append((rng.random() + (0 if heavy and wt(new) >= 3 else 1.2), c, t, new))
        for _, c, t, new in sorted(mv):
            path.append((c, t))
            if dfs(rows[:t] + (new,) + rows[t + 1:], cov | {new} if wt(new) == 2 else cov, nb - (wt(new) != 2)): return True
            path.pop()
        return False
    return list(path) if dfs(ident, frozenset(), n - 1) else None

def heavy():
    from family_bound import analyse, graph
    from gpn import check_net
    rng = random.Random(7); stats = {}
    for a, b, tries in [(1, 1, 30), (1, 2, 200), (1, 3, 200), (2, 2, 400), (2, 3, 400), (2, 4, 150), (3, 3, 150), (3, 4, 40)]:
        seen = set()
        for _ in range(tries):
            net = rand_perfect(a, b, rng)
            if net is None or tuple(net) in seen: continue
            seen.add(tuple(net)); assert check_net(graph(a, b), net)
            r = analyse(a, b, net)
            sw = lambda i: i + b if i < a else (i - a if i < a + b else i)       # exchange the roles of A and B
            r2 = analyse(b, a, [(sw(c), sw(t)) for c, t in net]); assert r2["weights"] == r["weights"]
            k = (a, b); st = stats.setdefault(k, dict(nets=0, heavy=0, w4=0, maxw=0, v3=0, smax=0))
            st["nets"] += 1; st["heavy"] += any(w >= 3 for w in r["weights"]); st["w4"] += any(w >= 4 for w in r["weights"])
            st["maxw"] = max([st["maxw"]] + r["weights"]); st["v3"] += r["v3"]; st["smax"] = max(st["smax"], r["s"])
        print("G_{%d,%d}:" % (a, b), stats.get((a, b)), flush=True)

if __name__ == "__main__":
    if "f0" in sys.argv: f0()
    if "algebra" in sys.argv: algebra()
    if "heavy" in sys.argv: heavy()
