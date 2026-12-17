"""Linear-time create step for Klee's Coverage in rank space, checked against brute force.

Instance: base [0,G_k) per dimension k (integer cells), boxes = d half-open integer intervals.
simplify(): slab elimination with cascades in O(d(n + sum G)) operations (no sorting, no union-find),
then compression of the eliminated cells.  children(): the weighted cut of [1, 2] into h pieces, clipping,
simplify, null padding to the weight budget.  Asserts:
  (1) simplify agrees with the naive fixpoint and with brute force coverage;
  (2) the simplified instance has no slab and every box has a (d-2)-face in the open base;
  (3) operation count <= C * d * (n + sum G)  (linearity);
  (4) weight shrink w(child) <= w(parent) / h^(2/d) and #boxes(child) <= w(child)
      (the invariant the padding needs);
  (5) the full recursion (create = cut + simplify) decides coverage correctly.
"""
import itertools, math, random
STATS = dict(simplify=0, elim=0, cascade=0, children=0)

def covered_brute(G, boxes):
    d = len(G)
    for c in itertools.product(*[range(g) for g in G]):
        if not any(all(b[k][0] <= c[k] < b[k][1] for k in range(d)) for b in boxes):
            return False
    return True

def simplify(G, boxes):
    """Returns (True, None, ops) if covered, else (False, (G', boxes'), ops)."""
    d, ops = len(G), 0
    STATS["simplify"] += 1
    if any(g == 0 for g in G): return True, None, 0
    B = [b for b in boxes if all(b[k][0] < b[k][1] for k in range(d))]
    n = len(B)
    L = [0]*d; R = [g-1 for g in G]; reach = [0]*d; rreach = [g for g in G]
    maxR = [[-1]*g for g in G]; minL = [[g+1]*g for g in G]
    elim = [[] for _ in range(d)]
    # counting sort by lo ascending and by hi descending (rank space)
    byl, byr = [], []
    for k in range(d):
        bl = [[] for _ in range(G[k]+1)]; br = [[] for _ in range(G[k]+1)]
        for i, b in enumerate(B): bl[b[k][0]].append(i); br[b[k][1]].append(i); ops += 2
        byl.append([i for lst in bl for i in lst]); byr.append([i for lst in reversed(br) for i in lst])
        ops += 2*G[k]
    pl = [0]*d; pr = [0]*d; lok = [[False]*d for _ in range(n)]; rok = [[False]*d for _ in range(n)]
    cnt = [0]*n; queue = []; done = [False]*n

    def advance(k):
        nonlocal ops
        while L[k] <= R[k] and reach[k] > L[k]:
            L[k] += 1; ops += 1
            if L[k] < G[k]: reach[k] = max(reach[k], maxR[k][L[k]])
        while R[k] >= L[k] and rreach[k] <= R[k]:
            R[k] -= 1; ops += 1
            if R[k] >= 0: rreach[k] = min(rreach[k], minL[k][R[k]])
        if L[k] > R[k]: return True
        while pl[k] < n and B[byl[k][pl[k]]][k][0] <= L[k]:
            i = byl[k][pl[k]]; pl[k] += 1; lok[i][k] = True; ops += 1
            if rok[i][k]: cnt[i] += 1; queue.append(i)
        while pr[k] < n and B[byr[k][pr[k]]][k][1] >= R[k]+1:
            i = byr[k][pr[k]]; pr[k] += 1; rok[i][k] = True; ops += 1
            if lok[i][k]: cnt[i] += 1; queue.append(i)
        return False

    def eliminate(k, a, b):
        nonlocal ops
        ops += 1; elim[k].append((a, b))
        if a <= L[k]: reach[k] = max(reach[k], b)
        else: maxR[k][a] = max(maxR[k][a], b)
        if b-1 >= R[k]: rreach[k] = min(rreach[k], a)
        else: minL[k][b-1] = min(minL[k][b-1], a)
        return advance(k)

    for k in range(d):
        if advance(k): return True, None, ops
    while queue:
        i = queue.pop(); ops += 1
        if cnt[i] == d: return True, None, ops
        if cnt[i] == d-1 and not done[i]:
            done[i] = True; STATS["elim"] += 1
            if sum(1 for k in range(d) if B[i][k][0] == 0 and B[i][k][1] == G[k]) < d-1: STATS["cascade"] += 1
            j = next(k for k in range(d) if not (lok[i][k] and rok[i][k]))
            if eliminate(j, B[i][j][0], B[i][j][1]): return True, None, ops
    # compression: P[k][c] = number of alive cells < c
    P = []
    for k in range(d):
        diff = [0]*(G[k]+1)
        for a, b in elim[k]: diff[a] += 1; diff[b] -= 1; ops += 1
        run, pk = 0, [0]
        for c in range(G[k]):
            run += diff[c]; pk.append(pk[-1] + (run == 0)); ops += 1
        P.append(pk)
    G2 = tuple(P[k][G[k]] for k in range(d))
    B2 = []
    for i, b in enumerate(B):
        ops += 1
        if done[i]: continue
        nb = tuple((P[k][b[k][0]], P[k][b[k][1]]) for k in range(d))
        if all(lo < hi for lo, hi in nb): B2.append(nb)
    return False, (G2, B2), ops

def naive_covered(G, boxes):
    """Naive slab fixpoint with explicit alive cells, then brute force on what is left."""
    d = len(G); alive = [[True]*g for g in G]
    changed = True
    while changed:
        changed = False
        for b in boxes:
            cov = [all(not alive[k][c] for c in range(G[k]) if not (b[k][0] <= c < b[k][1])) for k in range(d)]
            if all(cov): return True
            if sum(cov) == d-1:
                j = cov.index(False)
                for c in range(b[j][0], b[j][1]):
                    if alive[j][c]: alive[j][c] = False; changed = True
    if any(not any(a) for a in alive): return True
    for c in itertools.product(*[[x for x in range(G[k]) if alive[k][x]] for k in range(d)]):
        if not any(all(b[k][0] <= c[k] < b[k][1] for k in range(d)) for b in boxes):
            return False
    return True

def faces(G, boxes, rot):
    """Interior (d-2)-faces: list of (weight exponent numerator i+j with names 1..d, axis-1 position or None)."""
    d = len(G); out = []
    for b in boxes:
        inner = [[e for e in b[k] if 0 < e < G[k]] for k in range(d)]
        for p, q in itertools.combinations(range(d), 2):
            name = lambda x: (x - rot) % d + 1
            for ep in inner[p]:
                for eq in inner[q]:
                    pos = ep if p == rot else (eq if q == rot else None)
                    out.append((name(p) + name(q), pos))
    return out

def weight(G, boxes, rot, h):
    return sum(h ** (s / len(G)) for s, _ in faces(G, boxes, rot))

def children(G, boxes, rot, h):
    """Weighted cut orthogonal to physical axis rot, pieces then simplified (one call each)."""
    d = len(G); STATS["children"] += 1
    F = sorted((pos, h ** (s/d)) for s, pos in faces(G, boxes, rot) if pos is not None)
    W = sum(w for _, w in F); cuts, s, idx = [], 0.0, 0
    while idx < len(F):
        e = F[idx][0]; g = 0.0
        while idx < len(F) and F[idx][0] == e: g += F[idx][1]; idx += 1
        if s + g > W / h * (1 + 1e-12): cuts.append(e); s = 0.0   # tolerance: float ties
        else: s += g
    assert len(cuts) <= h - 1, (len(cuts), h, W, F)
    vs = [0] + cuts + [G[rot]]
    out = []
    for lo, hi in zip(vs, vs[1:]):
        if lo >= hi: continue
        Gk = list(G); Gk[rot] = hi - lo
        Bk = []
        for b in boxes:
            a, c = max(b[rot][0], lo), min(b[rot][1], hi)
            if a < c: Bk.append(tuple((a-lo, c-lo) if k == rot else b[k] for k in range(d)))
        out.append((tuple(Gk), Bk))
    return out, W

def check_instance(G, boxes, h, rng, depth=0):
    """Recursive classical D&C; asserts the create-step invariants; returns covered?"""
    d = len(G)
    cov, simp, ops = simplify(G, boxes)
    n = len(boxes)
    assert ops <= 12 * d * (n + sum(G)) + 10, (ops, n, G)
    if cov: return True
    G2, B2 = simp
    rot = depth % d
    for b in B2:   # no slab, nonempty: at least two non-covering dims
        assert sum(1 for k in range(d) if not (b[k][0] == 0 and b[k][1] == G2[k])) >= 2
    w = weight(G2, B2, rot, h)
    assert len(B2) <= w + 1e-9
    if not B2: return False
    if len(B2) <= 3 or depth > 12: return covered_brute(G2, B2)
    kids, _ = children(G2, B2, rot, h)
    res = False
    for Gk, Bk in kids:
        ck, sk, _ = simplify(Gk, Bk)
        if not ck:   # weight shrink holds for the simplified child, names rotated by one
            assert weight(sk[0], sk[1], (rot + 1) % d, h) <= w / h ** (2/d) + 1e-6
        res = (not check_instance(Gk, Bk, h, rng, depth + 1)) or res
    return not res

def rand_box(G, rng, pfull=0.45):
    b = []
    for g in G:
        if rng.random() < pfull: b.append((0, g))
        else:
            lo = rng.randrange(g); b.append((lo, rng.randrange(lo+1, g+1)))
    return tuple(b)

if __name__ == "__main__":
    rng = random.Random(7)
    for t in range(4000):
        d = rng.choice([2, 3, 4]); pfull = rng.choice([0.15, 0.45])
        G = tuple(rng.randrange(1, (9 if d == 2 else 7) if d < 4 else 5) for _ in range(d))
        boxes = [rand_box(G, rng, pfull) for _ in range(rng.randrange(1, 26 if pfull < 0.3 else 14))]
        truth = covered_brute(G, boxes)
        cov, simp, _ = simplify(G, boxes)
        assert naive_covered(G, boxes) == truth
        assert (cov or covered_brute(*simp)) == truth, (G, boxes)
        assert check_instance(G, boxes, h=rng.choice([2, 4, 9]), rng=rng) == truth, (G, boxes)
    print("stats over random instances:", STATS); STATS["elim"] = 0
    # linearity on a cascade chain: X_i = [i,i+1) x [i,M) x [0,M) becomes a slab only after y < i is
    # eliminated, Y_i = [i+1,M) x [i,i+1) x [0,M) only after x <= i is eliminated; 2m eliminations in
    # sequence, shuffled order, plus m random distractor boxes.  Leaves x,y in [m, M) alive.
    for m in [1000, 4000, 16000]:
        d = 3; M = 2*m; G = (M, M, M)
        boxes = [((i, i+1), (i, M), (0, M)) for i in range(m)] + [((i+1, M), (i, i+1), (0, M)) for i in range(m)]
        boxes += [((a, a+1), (b, b+1), (0, M)) for a, b in ((rng.randrange(m, M), rng.randrange(m, M)) for _ in range(m))]
        rng.shuffle(boxes); n = len(boxes); STATS["elim"] = 0
        cov, simp, ops = simplify(G, boxes)
        assert not cov and STATS["elim"] == 2*m and simp[0][:2] == (M-m, M-m)
        assert ops <= 12 * d * (n + sum(G)), ops
        print(f"chain m={m}: n={n}, eliminations={STATS['elim']}, ops={ops}, ops/(d(n+sumG))={ops/(d*(n+sum(G))):.2f}")
    print("ok: 4000 random instances (d=2..4): simplify = naive fixpoint = brute force; "
          "no slabs left; |B| <= w; w(child) <= w/h^(2/d); recursion correct; ops linear")
