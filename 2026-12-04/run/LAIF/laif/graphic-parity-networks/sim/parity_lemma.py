"""Checks for the parity lemma of the README (perfect graphic parity networks).
Lemma P: in a perfect network (m + n - 1 gates, identity at the end) of a connected graph
  (a) no gate has a non-binary input and a non-binary output,
  (b) every non-binary term on a wire has odd weight,
  (c) every gate with binary input and binary output is a triangle gate (input, control, output = a triangle),
  (d) the potential Phi = NB + bin - dim E is 0 after every gate, forwards and for the reversed circuit.
1. known: the stored networks of G_{3,3}, G_{3,4}.
2. random: random perfect networks of small G_{a,b} (generator of family_checks.py, heavy outputs first).
3. exhaustive [nmax, default 4]: for every connected graph with n <= nmax, every state (rows, covered edges, budget)
   that lies on some perfect network is found by exhaustive search without any use of the lemma; (a), (b), (c) are
   asserted on all of them.
4. the pairs: (a-2)(b-2) <= 2 with a, b >= 3 leaves (3,3), (3,4) (and (4,3)).
usage: parity_lemma.py [known] [random] [exhaustive [nmax]] [pairs]"""
import sys, os, random
sys.setrecursionlimit(10000)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
wt = lambda x: bin(x).count("1")

def rank(vs):
    b = []
    for v in vs:
        for x in b: v = min(v, v ^ x)
        if v: b.append(v)
    return len(b)

def lemma_on_net(n, edges, net):
    """asserts (a)-(d) on one perfect network; edges = set of bit masks"""
    ident = [1 << i for i in range(n)]
    states = [list(ident)]
    for c, t in net: r = list(states[-1]); r[t] ^= r[c]; states.append(r)
    assert states[-1] == ident and len(net) == len(edges) + n - 1
    kinds = dict(BB=0, BN=0, NB=0, NN=0)
    for (c, t), s0, s1 in zip(net, states, states[1:]):
        f, r, o = s0[t], s0[c], s1[t]
        kinds["BN"[wt(f) != 2] + "BN"[wt(o) != 2]] += 1
        assert not (wt(f) != 2 and wt(o) != 2)                                    # (a)
        for x in (f, o):
            if wt(x) != 2: assert wt(x) % 2 == 1 and wt(r) % 2 == 1               # (b) and odd control
            else: assert x in edges
        if wt(f) == 2 and wt(o) == 2: assert r in edges and wt(f | o | r) == 3    # (c)
    assert kinds["BN"] == kinds["NB"] == n - 1 and kinds["BB"] == len(edges) - (n - 1)
    for seq in (states, states[::-1]):                                            # (d)
        ev, nb = [], 0
        for s0, s1 in zip(seq, seq[1:]):
            o = [y for x, y in zip(s0, s1) if x != y][0]
            nb += wt(o) != 2
            ev += [x for x in s1 if wt(x) % 2 == 0]
            assert nb + sum(wt(x) == 2 for x in s1) == rank(ev)
    return kinds

def fam_edges(a, b):
    z = a + b
    return {(1 << i) | (1 << j) for i in range(a) for j in range(a, a + b)} | {(1 << z) | (1 << i) for i in range(z)}

def known():
    import family_bound as fb
    for (a, b, U), s in fb.NETS.items():
        if s is None: net = [(fb.REL[c], fb.REL[t]) for c, t in fb.W33]
        else: w = list(map(int, s.split())); net = list(zip(w[::2], w[1::2]))
        k = lemma_on_net(a + b + 1, fam_edges(a, b), net)
        zb = 1 << (a + b); rows = [1 << i for i in range(a + b + 1)]; gz = zn = 0   # ledger of Theorem C
        for c, t in net:
            f = rows[t]; rows[t] ^= rows[c]; o = rows[t]
            gz += wt(f) != 2 and wt(o) == 2 and bool(o & zb); zn += wt(f) == 2 and bool(f & zb) and wt(o) != 2
            zz = wt(f) == 2 and wt(o) == 2 and bool(f & zb) and bool(o & zb); zn += zz
        assert gz >= 1 and zn >= 1 and a * b <= 2 * (a + b) - gz - zn
        print("known G_{%d,%d} U=%s: ok" % (a, b, U), k, "gamma_z=%d, zN+zz=%d" % (gz, zn))

def rand():
    from family_checks import rand_perfect
    rng = random.Random(53)
    for a, b, tries in [(1, 2, 200), (1, 3, 200), (2, 2, 400), (2, 3, 300), (2, 4, 100), (3, 3, 100)]:
        seen = set(); heavy = 0
        for _ in range(10 * tries):
            net = rand_perfect(a, b, rng, budget=3000, heavy=rng.random() < 0.5)
            if net is None or tuple(net) in seen: continue
            seen.add(tuple(net)); lemma_on_net(a + b + 1, fam_edges(a, b), net)
            rows = [1 << i for i in range(a + b + 1)]; h = 0
            for c, t in net: rows[t] ^= rows[c]; h |= wt(rows[t]) >= 3
            heavy += h
        print("random G_{%d,%d}: %d networks (%d with a weight-3+ term), lemma ok" % (a, b, len(seen), heavy), flush=True)

def exhaustive(nmax):
    """all states on perfect networks, by memoised search that knows nothing of the lemma"""
    import networkx as nx
    for G in nx.graph_atlas_g():
        n = len(G)
        if n < 2 or n > nmax or not nx.is_connected(G): continue
        edges = {(1 << u) | (1 << v): k for k, (u, v) in enumerate(G.edges())}; m = len(edges)
        ident = tuple(1 << i for i in range(n)); full = (1 << m) - 1; memo = {}; good_states = [0]; good_gates = [0]
        def ok(rows, cov, nb):                     # can (rows, cov, nb) be completed to a perfect network?
            if cov == full and nb == 0: return rows == ident
            key = (rows, cov, nb)
            if key in memo: return memo[key]
            memo[key] = False                      # no cycles: every gate uses up an edge or one unit of nb
            res = False
            if sum(r != ident[i] for i, r in enumerate(rows)) <= nb:
                for c in range(n):
                    for t in range(n):
                        if c == t: continue
                        f = rows[t]; o = f ^ rows[c]
                        if wt(o) == 2:
                            if o not in edges or cov >> edges[o] & 1: continue
                            nxt = (rows[:t] + (o,) + rows[t + 1:], cov | 1 << edges[o], nb)
                        else:
                            if nb == 0: continue
                            nxt = (rows[:t] + (o,) + rows[t + 1:], cov, nb - 1)
                        if ok(*nxt):
                            res = True; good_gates[0] += 1
                            assert not (wt(f) != 2 and wt(o) != 2), (list(G.edges()), rows, c, t)          # (a)
                            if wt(f) == 2 and wt(o) == 2: assert rows[c] in edges                          # (c)
            if res:
                good_states[0] += 1
                assert all(wt(r) == 2 or wt(r) % 2 == 1 for r in rows), (list(G.edges()), rows)            # (b)
            memo[key] = res
            return res
        per = ok(ident, 0, n - 1)
        tri = sum(1 for u, v in G.edges() if set(G[u]) & set(G[v]))
        if per: assert m - tri <= n - 1          # Cor. T: at most n - 1 edges outside triangles
        if tri == 0: assert per == (m == n - 1)  # triangle-free: perpane iff tree
        print("n=%d m=%d %s: perpane=%s, states on perfect networks %d, gates %d, searched %d" %
              (n, m, sorted(G.edges()), per, good_states[0], good_gates[0], len(memo)), flush=True)

def pairs():
    lo = [(a, b) for a in range(3, 200) for b in range(a, 2000) if a * b <= 2 * (a + b) - 2]
    assert lo == [(3, 3), (3, 4)]
    assert all((a * b <= 2 * (a + b) - 2) == ((a - 2) * (b - 2) <= 2) for a in range(1, 60) for b in range(1, 60))
    print("pairs 3 <= a <= b with ab <= 2(a+b) - 2:", lo)

if __name__ == "__main__":
    if "known" in sys.argv: known()
    if "random" in sys.argv: rand()
    if "exhaustive" in sys.argv:
        i = sys.argv.index("exhaustive"); exhaustive(int(sys.argv[i + 1]) if len(sys.argv) > i + 1 and sys.argv[i + 1].isdigit() else 4)
    if "pairs" in sys.argv: pairs()
