"""Classical simulation of the quantum blocking-flow matroid intersection algorithm (NOTES.md, Thm Q1).

Every Grover search is replaced by an exact search that is counted with its domain size.
Checks on random small matroid pairs (brute force optimum):
  L1  (exists c in L: S-c+b in I)  <=>  S-L+b in I        (S in I, b not in S, L subset S nonempty)
  L2  d(s,x) <= 2k+1  <=>  S - Y_{<=2k} + x in I1          (implicit odd layers)
  output is a common independent set of maximum size; distance grows by >=2 per phase;
  phases <= 2*ceil(sqrt r)+2; per phase n-domain searches <= 2*layers + 4|S0|*ceil(log2 r)+... (see asserts).
"""
import itertools, math, random

def gf2_indep(vecs):
    basis = []
    for v in vecs:
        for b in basis:
            v = min(v, v ^ b)
        if v == 0:
            return False
        basis.append(v)
    return True

def linear(n, d, rng):
    vs = [rng.randrange(0, 1 << d) for _ in range(n)]
    return lambda S: gf2_indep([vs[e] for e in S])

def partition(n, rng):
    k = rng.randint(1, n)
    blk = [rng.randrange(k) for _ in range(n)]
    cap = [rng.randint(0, 2) for _ in range(k)]
    def f(S):
        cnt = {}
        for e in S:
            cnt[blk[e]] = cnt.get(blk[e], 0) + 1
            if cnt[blk[e]] > cap[blk[e]]:
                return False
        return True
    return f

def graphic(n, rng):
    v = rng.randint(2, 5)
    ed = [(rng.randrange(v), rng.randrange(v)) for _ in range(n)]
    def f(S):
        par = list(range(v))
        def find(a):
            while par[a] != a:
                par[a] = par[par[a]]; a = par[a]
            return a
        for e in S:
            a, b = find(ed[e][0]), find(ed[e][1])
            if a == b:
                return False
            par[a] = b
        return True
    return f

def rand_matroid(n, rng):
    t = rng.randrange(3)
    return linear(n, rng.randint(1, 5), rng) if t == 0 else partition(n, rng) if t == 1 else graphic(n, rng)

def brute_r(n, I1, I2):
    for k in range(n, -1, -1):
        for S in itertools.combinations(range(n), k):
            if I1(S) and I2(S):
                return k
    return 0

def bfs_true(n, S, I1, I2):
    """Exact distances from s in the exchange graph G(S) (CLSSW orientation)."""
    S = set(S); INF = 10**9
    d = {e: INF for e in range(n)}; d['t'] = INF
    frontier = [e for e in range(n) if e not in S and I1(S | {e})]
    for e in frontier: d[e] = 1
    dist = 1
    while frontier:
        nxt = []
        for a in frontier:
            if a not in S:
                if I2(S | {a}) and d['t'] == INF: d['t'] = dist + 1
                outs = [b for b in S if I2((S - {b}) | {a})]
            else:
                outs = [b for b in range(n) if b not in S and I1((S - {a}) | {b})]
            for b in outs:
                if d[b] == INF:
                    d[b] = dist + 1; nxt.append(b)
        frontier = nxt; dist += 1
    return d

class Counter:
    def __init__(s): s.n_search = 0; s.r_search = 0

def group_find(U, test, C):
    """all u in U with test({u}) via binary splitting; test(U') = OR over U'. Counts n-domain searches."""
    out = []
    def rec(part):
        C.n_search += 1
        if not test(part): return
        if len(part) == 1: out.append(part[0]); return
        h = len(part) // 2
        rec(part[:h]); rec(part[h:])
    if U: rec(list(U))
    return out

def phase(n, S, I1, I2, C, rng=None):
    S = set(S); S0 = frozenset(S); r_now = len(S)
    # BFS with implicit odd layers
    Yle = set(); Ylayers = {}   # even index -> set
    prefix = {}                 # odd i -> Y_{<= i-1}
    k = 0; dt = None
    while True:
        i = 2 * k + 1; prefix[i] = frozenset(Yle)
        inX = lambda x, Y=frozenset(Yle): x not in S and I1((S - Y) | {x})
        C.n_search += 1
        if any(inX(x) and I2(S | {x}) for x in range(n)):
            dt = i + 1; break
        U = sorted(S - Yle)
        new = group_find(U, lambda Up: any(inX(x) and I2((S - set(Up)) | {x}) for x in range(n)), C)
        if not new: return S, None, 0
        Ylayers[i + 1] = set(new); Yle |= set(new); k += 1
    # check L2 against true BFS
    dtrue = bfs_true(n, S, I1, I2)
    assert dtrue['t'] == dt, (dtrue['t'], dt)
    def d0(x):  # implicit exact odd distance
        for i in sorted(prefix):
            if I1((S0 - prefix[i]) | {x}): return i
        return None
    for x in range(n):
        if x in S0: continue
        if dtrue[x] < dt:  # BFS reached that far
            assert d0(x) == dtrue[x], (x, d0(x), dtrue[x])
    for i, Y in Ylayers.items():
        for y in Y: assert dtrue[y] == i
    # DFS blocking flow
    removed = set(); paths = 0; nsearch_dfs0 = C.n_search
    pushes_c = 0
    def Lodd(i):
        return [x for x in range(n) if x not in S0 and x not in removed and d0(x) == i]
    def Leven(i):
        return [c for c in Ylayers.get(i, ()) if c not in removed]
    stack = []
    while True:
        l = len(stack)
        if l % 2 == 0:   # at s or c in S; search x in L_{l+1}
            a = stack[-1] if stack else None
            def arc(x): return I1(S | {x}) if a is None else I1((S - {a}) | {x})
            def fwd(x):
                if l + 1 == dt - 1: return I2(S | {x})
                L2 = Leven(l + 2)
                return bool(L2) and I2((S - set(L2)) | {x})
            C.n_search += 1
            cand = [x for x in Lodd(l + 1) if arc(x) and fwd(x)]
            if cand:
                stack.append(rng.choice(cand) if rng else cand[0])
                if l + 1 == dt - 1:   # augment
                    P = stack
                    for j, e in enumerate(P):
                        if j % 2 == 0: S.add(e)
                        else: S.remove(e)
                    assert I1(S) and I2(S)
                    removed |= set(P); stack = []; paths += 1
            else:
                if a is None: break
                removed.add(a); stack.pop()
        else:            # at x not in S; search c in L_{l+1}
            x = stack[-1]
            C.r_search += 1
            cand = [c for c in Leven(l + 1) if I2((S - {c}) | {x})]
            if cand:
                stack.append(rng.choice(cand) if rng else cand[0]); pushes_c += 1
            else:
                removed.add(x); stack.pop()
    assert paths >= 1
    assert pushes_c <= len(S0)
    assert C.n_search - nsearch_dfs0 <= 2 * len(S0) + paths + 1
    d_new = bfs_true(n, S, I1, I2)['t']
    assert d_new >= dt + 2 or d_new >= 10**9, (dt, d_new)
    return S, dt, paths

def run(n, I1, I2, rng=None):
    C = Counter(); S = set(); ph = 0; nper = []
    while True:
        before = C.n_search
        S2, dt, p = phase(n, S, I1, I2, C, rng)
        if dt is None: break
        ph += 1; S = S2; nper.append((C.n_search - before, dt))
    return S, ph, C, nper

def main():
    rng = random.Random(20261201)
    worst = 0.0; tested = 0
    for trial in range(1500):
        n = rng.randint(1, 9)
        I1, I2 = rand_matroid(n, rng), rand_matroid(n, rng)
        # L1 on random S
        for _ in range(5):
            S = set(e for e in range(n) if rng.random() < 0.5)
            if not I1(tuple(S)): continue
            for b in range(n):
                if b in S: continue
                for L in [set(rng.sample(sorted(S), k)) for k in range(1, len(S) + 1)]:
                    lhs = any(I1(tuple((S - {c}) | {b})) for c in L)
                    assert lhs == I1(tuple((S - L) | {b}))
        f1 = lambda T: I1(tuple(T)); f2 = lambda T: I2(tuple(T))
        S, ph, C, nper = run(n, f1, f2)
        r = brute_r(n, I1, I2)
        assert len(S) == r and f1(S) and f2(S), (len(S), r)
        if r:
            assert ph <= 2 * math.ceil(math.sqrt(r)) + 2, (ph, r)
            lg = max(1, math.ceil(math.log2(r + 1)))
            for ns, dt in nper:
                # BFS: dt/2 layers, each 1 sink search + group tests; DFS <= 2r+... ; generous closed form
                assert ns <= 2 * dt + 4 * r * lg + 3 * r + 2, (ns, dt, r)
            worst = max(worst, C.n_search / (r * lg * math.sqrt(r) + 1))
        tested += 1
    print("instances", tested, "max n-searches/(r^1.5 log r)", round(worst, 2), "OK")

def classical_r(n, I1, I2):
    """Reference optimum: repeated shortest augmenting paths with explicit BFS parents."""
    S = set()
    while True:
        par = {}; frontier = [e for e in range(n) if e not in S and I1(S | {e})]
        for e in frontier: par[e] = None
        end = None
        while frontier and end is None:
            nxt = []
            for a in frontier:
                if a not in S and I2(S | {a}): end = a; break
                outs = [b for b in S if I2((S - {b}) | {a})] if a not in S else \
                       [b for b in range(n) if b not in S and I1((S - {a}) | {b})]
                for b in outs:
                    if b not in par: par[b] = a; nxt.append(b)
            frontier = nxt
        if end is None: return len(S)
        v = end
        while v is not None:
            S ^= {v}; v = par[v]
        assert I1(S) and I2(S)

def bipartite(nl, nr, m, rng, path=False):
    """ground set = edges of a bipartite graph; M1, M2 partition matroids by endpoint."""
    if path:
        ed = [(i // 2, (i + 1) // 2) for i in range(m)]
        rng.shuffle(ed)
    else:
        ed = [(rng.randrange(nl), rng.randrange(nr)) for _ in range(m)]
    def side(k):
        return lambda S: len({ed[e][k] for e in S}) == len(S)
    return len(ed), side(0), side(1)

def main_large():
    """r >= 8 so that phases <= 2*ceil(sqrt r)+2 can fail; random out-arc choices."""
    rng = random.Random(7); worst = 0.0; cnt = 0; maxr = 0
    for trial in range(160):
        t = trial % 4
        if t == 0:
            n, f1, f2 = bipartite(14, 14, rng.randint(24, 40), rng)
        elif t == 1:
            n, f1, f2 = bipartite(0, 0, rng.randint(24, 40), rng, path=True)
        elif t == 2:
            n = rng.randint(24, 36); a = linear(n, rng.randint(9, 12), rng); b = linear(n, rng.randint(9, 12), rng)
            f1 = lambda T, a=a: a(tuple(T)); f2 = lambda T, b=b: b(tuple(T))
        else:
            n = rng.randint(24, 36); a = linear(n, rng.randint(9, 12), rng)
            nn, _, g = bipartite(12, 12, n, rng)
            f1 = lambda T, a=a: a(tuple(T)); f2 = g
        S, ph, C, nper = run(n, f1, f2, rng)
        r = classical_r(n, f1, f2)
        assert len(S) == r and f1(S) and f2(S), (len(S), r)
        if r >= 8:
            cnt += 1; maxr = max(maxr, r)
            assert ph <= 2 * math.ceil(math.sqrt(r)) + 2, (ph, r)
            worst = max(worst, ph / math.sqrt(r))
    assert cnt >= 100
    print("large: instances with r>=8:", cnt, "max r", maxr, "max phases/sqrt(r)", round(worst, 2), "OK")

if __name__ == "__main__":
    main()
    main_large()
