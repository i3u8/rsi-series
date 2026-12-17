"""Numerical check of `CutDuality` (lean/SsspFlow/TheoremD.lean) with the definitions of the Lean files:
dual (PlanarMap), double (Disks), split / glue / nodeReturn (Splice), CutPath, k0, k1, Γ (CutMap),
lamD (Live), walkDist (Crossing), cutVals (TheoremD). Random planar maps with loops, parallel edges
and zero lengths, cut paths with m = 0 included."""
import heapq, itertools, random, sys

def orbits(perm, dom):
    seen, comp = set(), {}
    for x in dom:
        if x in seen: continue
        y, i = x, len(set(comp.values()))
        cid = x
        while y not in seen:
            seen.add(y); comp[y] = cid; y = perm[y]
    return comp

class Rot:
    def __init__(self, darts, rev, rot):
        self.darts, self.rev, self.rot = darts, rev, rot
        self.rotinv = {v: k for k, v in rot.items()}
        self.vert = orbits(rot, darts)                     # Vertex: rot orbits
    def tail(self, x): return self.vert[x]
    def head(self, x): return self.vert[self.rev[x]]
    def face(self, x): return self.rotinv[self.rev[x]]       # facePerm = revPerm.trans rot.symm
    def dual(self): return Rot(self.darts, self.rev, {x: self.rev[self.rot[x]] for x in self.darts})
    def double(self):
        D = [(d, b) for d in self.darts for b in (False, True)]
        rev = {(d, b): (self.rev[d], not b) for d, b in D}
        rot = {(d, b): ((self.rot[d], False) if b else (d, True)) for d, b in D}
        return Rot(D, rev, rot)
    def split(self, G):
        def ret(x):                                         # nodeReturn = firstReturn rot Γ
            if x not in G: return x
            y = self.rot[x]
            while y not in G: y = self.rot[y]
            return y
        nr = {x: ret(x) for x in self.darts}
        nrinv = {v: k for k, v in nr.items()}
        return Rot(self.darts, self.rev, {x: self.rot[nrinv[x]] for x in self.darts})  # rot * ν, ν = nr⁻¹
    def walkdist(self, g, u, v):
        dist, pq = {u: 0}, [(0, u)]
        out = {}
        for x in self.darts: out.setdefault(self.tail(x), []).append(x)
        while pq:
            d, a = heapq.heappop(pq)
            if d > dist[a]: continue
            for x in out.get(a, []):
                b, nd = self.head(x), d + g(x)
                if nd < dist.get(b, float("inf")): dist[b] = nd; heapq.heappush(pq, (nd, b))
        return dist.get(v, float("inf"))
    def genus_ok(self):
        V = len(set(self.vert.values())); E = len(self.darts) // 2
        F = len(set(orbits({x: self.face(x) for x in self.darts}, self.darts).values()))
        return V - E + F == 2

def random_map(rng, n, extra):
    # random tree, then edges inserted between two corners of one face (keeps genus 0)
    rev, rot, nd = {}, {}, 0
    rot_at = {0: []}
    def new_edge(a, b):                                     # darts at vertices a, b
        nonlocal nd
        x, y = nd, nd + 1; nd += 2; rev[x], rev[y] = y, x
        return x, y
    order = {0: []}
    for v in range(1, n):
        u = rng.randrange(v); x, y = new_edge(u, v)
        order[u].insert(rng.randrange(len(order[u]) + 1), x); order[v] = [y]
    for v, L in order.items():
        for i, x in enumerate(L): rot[x] = L[(i + 1) % len(L)]
    R = Rot(list(rev), dict(rev), dict(rot))
    for _ in range(extra):
        a = rng.choice(R.darts)
        face = [a]; y = R.face(a)
        while y != a: face.append(y); y = R.face(y)
        b = rng.choice(face)                                 # corners: insert after a and after b
        x, y = nd, nd + 1; nd += 2
        rev2 = dict(R.rev); rev2[x], rev2[y] = y, x
        rot2 = dict(R.rot)
        if a == b:
            rot2[x] = y; rot2[y] = R.rot[a]; rot2[a] = x       # loop in one corner
        else:
            rot2[x] = R.rot[a]; rot2[a] = x; rot2[y] = R.rot[b]; rot2[b] = y
        R2 = Rot(R.darts + [x, y], rev2, rot2)
        if R2.genus_ok(): R = R2
    assert R.genus_ok()
    return R

def shortest_dual_path(Dl, w, s, t):
    # Dijkstra in Dl over darts; returns vertex list and dart list (simple)
    dist, par, pq = {s: 0}, {}, [(0, s)]
    out = {}
    for x in Dl.darts: out.setdefault(Dl.tail(x), []).append(x)
    while pq:
        d, a = heapq.heappop(pq)
        if d > dist[a]: continue
        for x in out.get(a, []):
            b = Dl.head(x)
            if d + w[x] < dist.get(b, float("inf")): dist[b] = d + w[x]; par[b] = x; heapq.heappush(pq, (dist[b], b))
    es, v = [], t
    while v != s: x = par[v]; es.append(x); v = Dl.tail(x)
    es.reverse()
    vs = [s] + [Dl.head(x) for x in es]
    assert len(set(vs)) == len(vs)
    return vs, es, dist[t]

def check(H, w, cs, ct):
    Dl = H.dual()
    assert H.tail(cs) != H.tail(ct)
    vs, es, plen = shortest_dual_path(Dl, w, Dl.tail(cs), Dl.tail(ct))
    m = len(es)
    k0 = lambda t: (es[t], False) if t < m else (ct, True)
    k1 = lambda t: (cs, True) if t == 0 else (H.rev[es[t - 1]], False)   # R.rev = H.rev
    Gam = {k0(t) for t in range(m + 1)} | {k1(t) for t in range(m + 1)}
    cut = Dl.double().split(Gam)
    g = lambda z: w[z[0]]
    lam = [cut.walkdist(g, cut.tail(k0(t)), cut.tail(k1(t))) for t in range(m + 1)]
    verts = sorted(set(H.vert.values())); s, t = H.tail(cs), H.tail(ct)
    best = min(sum(w[x] for x in H.darts if H.tail(x) in S and H.head(x) not in S)
               for r in range(len(verts) + 1) for S0 in itertools.combinations(verts, r)
               for S in [set(S0)] if s in S and t not in S)
    return min(lam), best, m, lam

def main(trials, seed):
    rng = random.Random(seed); stats = {"m0": 0, "loops": 0, "par": 0, "zero": 0}
    for i in range(trials):
        H = random_map(rng, rng.randint(2, 8), rng.randint(0, 9))
        w = {}
        for x in H.darts:
            if x not in w: w[x] = w[H.rev[x]] = rng.choice([0, 1, 1, 2, 3, 5])
        cs, ct = rng.sample(H.darts, 2)
        if H.tail(cs) == H.tail(ct): continue
        lmin, best, m, lam = check(H, w, cs, ct)
        assert lmin == best, (i, lmin, best, m, lam)
        stats["m0"] += m == 0
        stats["loops"] += any(H.tail(x) == H.head(x) for x in H.darts)
        stats["zero"] += 0 in w.values()
        pairs = [(H.tail(x), H.head(x)) for x in H.darts]
        stats["par"] += len(pairs) != len(set(pairs))
    print("ok", trials, stats)

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 2000, int(sys.argv[2]) if len(sys.argv) > 2 else 1)
