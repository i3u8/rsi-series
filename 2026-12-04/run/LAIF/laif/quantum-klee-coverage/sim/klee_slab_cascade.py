"""Check: slab elimination with cascades for Klee's Coverage in near-linear time
(after sorting), against a naive fixpoint. Grid cells [0,G)^d, box = half-open cell ranges."""
import random

def naive(boxes, G, d):
    alive = [[True]*G for _ in range(d)]          # cells of Gamma not yet eliminated, per dim
    while True:
        if any(not any(a) for a in alive):
            return True, alive
        changed = False
        for b in boxes:
            cov = [all(not alive[k][c] for c in range(G) if not (b[k][0] <= c < b[k][1])) for k in range(d)]
            if all(cov):
                return True, alive
            if sum(cov) == d-1:
                j = cov.index(False)
                for c in range(b[j][0], b[j][1]):
                    if alive[j][c]:
                        alive[j][c] = False; changed = True
        if not changed:
            return False, alive

def fast(boxes, G, d):
    n = len(boxes)
    alive = [[True]*G for _ in range(d)]
    L = [0]*d; R = [G-1]*d                       # leftmost / rightmost alive cell
    byl = [sorted(range(n), key=lambda i: boxes[i][k][0]) for k in range(d)]
    byr = [sorted(range(n), key=lambda i: -boxes[i][k][1]) for k in range(d)]
    pl = [0]*d; pr = [0]*d
    lok = [[False]*d for _ in range(n)]; rok = [[False]*d for _ in range(n)]
    cnt = [0]*n; queue = []; ops = 0
    def advance(k):
        nonlocal ops
        while L[k] < G and not alive[k][L[k]]: L[k] += 1; ops += 1
        while R[k] >= 0 and not alive[k][R[k]]: R[k] -= 1; ops += 1
        if L[k] > R[k]: return True
        while pl[k] < n and boxes[byl[k][pl[k]]][k][0] <= L[k]:
            i = byl[k][pl[k]]; pl[k] += 1; lok[i][k] = True; ops += 1
            if rok[i][k]: cnt[i] += 1; queue.append(i)
        while pr[k] < n and boxes[byr[k][pr[k]]][k][1] >= R[k]+1:
            i = byr[k][pr[k]]; pr[k] += 1; rok[i][k] = True; ops += 1
            if lok[i][k]: cnt[i] += 1; queue.append(i)
        return False
    for k in range(d):
        if advance(k): return True, alive, ops
    done = [False]*n
    while queue:
        i = queue.pop()
        if cnt[i] == d: return True, alive, ops
        if cnt[i] == d-1 and not done[i]:
            done[i] = True
            j = next(k for k in range(d) if not (lok[i][k] and rok[i][k]))
            for c in range(boxes[i][j][0], boxes[i][j][1]):   # union-find in the real version
                alive[j][c] = False; ops += 1
            if advance(j): return True, alive, ops
    return False, alive, ops

def rand_box(G, d, rng):
    b = []
    for _ in range(d):
        if rng.random() < 0.5: lo, hi = 0, G                      # full extent, makes slabs likely
        else:
            lo = rng.randrange(G); hi = rng.randrange(lo+1, G+1)
        b.append((lo, hi))
    return b

rng = random.Random(1)
for t in range(3000):
    d = rng.choice([2, 3, 4]); G = rng.randrange(1, 9); n = rng.randrange(1, 12)
    boxes = [rand_box(G, d, rng) for _ in range(n)]
    c1, a1 = naive(boxes, G, d); c2, a2, _ = fast(boxes, G, d)
    assert c1 == c2, (boxes, G, d)
    if not c1: assert a1 == a2, (boxes, G, d)
print("ok: 3000 random instances, cascade fixpoint matches")
