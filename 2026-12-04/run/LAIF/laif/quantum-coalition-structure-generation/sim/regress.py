# Regression tests for many-block profiles and for Lemma A (packing into at most 7 units at beta = 1/4).
#  (1) k equal blocks, exact optimal grouping tree (sub-multisets = counts): at beta = 1/4 every k <= 80 costs
#      <= log2 1.95; at beta = 1/5, nine blocks of n/9 cost 1.0294 > 1 (the table must reach n/4).
#  (2) Lemma A on random profiles with up to 80 blocks: units <= 7, every unit is a free leaf, and
#      Phi(units) <= log2 1.95; for <= 8 blocks also C_beta(profile) <= Phi(units) by exact grouping trees.
import math, random, sys
from functools import lru_cache
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from cert import opt_tree, setparts, LOG2C, C0

def eqcost(k, beta):
    """grouping-tree cost of k equal blocks of size 1/k; free = one block or size <= beta. Exact (all trees)
    for k <= 20; for k > 20 only nodes with at most 4 children, which is an upper bound on the optimum."""
    P = k if k <= 20 else 4
    @lru_cache(None)
    def c(j):
        if j == 1 or j/k <= beta + 1e-12: return 0.0
        best = 1e18
        def parts(r, m, q):
            if r == 0: yield (); return
            if q == 0: return
            for i in range(min(r, m), 0, -1):
                for p in parts(r-i, i, q-1): yield (i,)+p
        for p in parts(j, j-1, P):
            h = 0.5*sum(i/k*math.log2(j/i) for i in p)
            if h < best: best = min(best, h + max(c(i) for i in p))
        return best
    return c(k)

def pack(sizes, beta):
    """Lemma A: big blocks (> beta) stay; the others go first fit decreasing into bins of total <= beta,
    then the two smallest bins are merged while their total is <= beta."""
    big = [s for s in sizes if s > beta]; bins = []
    for s in sorted((s for s in sizes if s <= beta), reverse=True):
        for i in range(len(bins)):
            if bins[i] + s <= beta: bins[i] += s; break
        else: bins.append(s)
    while len(bins) >= 2:
        bins.sort()
        if bins[0] + bins[1] > beta: break
        bins = [bins[0]+bins[1]] + bins[2:]
    return big, bins

def C_direct(sz, beta):  # exact optimal grouping tree over the blocks (<= 8 blocks)
    K = len(sz); tot = {m: sum(sz[i] for i in range(K) if m >> i & 1) for m in range(1, 1 << K)}
    memo = {}
    def c(m):
        if m in memo: return memo[m]
        idx = [i for i in range(K) if m >> i & 1]
        if len(idx) == 1 or tot[m] <= beta: memo[m] = 0.0; return 0.0
        s = tot[m]; best = 1e18
        for p in setparts(idx):
            if len(p) < 2: continue
            gs = [sum(1 << i for i in g) for g in p]
            h = 0.5*sum(tot[g]*math.log2(s/tot[g]) for g in gs)
            if h < best: best = min(best, h + max(c(g) for g in gs))
        memo[m] = best; return best
    return c((1 << K)-1)

def run():
    assert abs(eqcost(5, 0.25) - C0) < 1e-12
    w = max(eqcost(k, 0.25) for k in range(2, 81))
    assert w <= LOG2C and abs(w - C0) < 1e-12, w          # worst equal profile at beta = 1/4 is k = 5
    e9 = eqcost(9, 0.2); assert e9 > 1.029, e9              # beta = 1/5 fails: 2^{1.0294 n}
    assert eqcost(9, 0.25) < C0 and eqcost(7, 0.25) < C0
    random.seed(11); worst = 0.0; direct = 0
    for t in range(3000):
        K = random.choice([random.randint(2, 8), random.randint(9, 80)])
        mode = t % 4
        if mode == 0: x = [random.random() for _ in range(K)]
        elif mode == 1: x = [random.random()**4 for _ in range(K)]
        elif mode == 2: x = [1.0]*K                                     # equal blocks
        else: x = [random.choice([1.0, 0.5, 0.3]) + 0.01*random.random() for _ in range(K)]
        s = sum(x); x = [a/s for a in x]
        big, bins = pack(x, 0.25); u = big + bins
        assert len(u) <= 7 and abs(sum(u)-1) < 1e-9
        assert all(b <= 0.25 for b in bins) and all(a > 0.25 for a in big)
        assert all(bins[i]+bins[j] > 0.25 for i in range(len(bins)) for j in range(i))
        phi = opt_tree(sorted(u, reverse=True))[0] if len(u) > 1 else 0.0
        assert phi <= LOG2C, (x, u, phi); worst = max(worst, phi)
        if K <= 8:
            assert C_direct(x, 0.25) <= phi + 1e-12; direct += 1
    print("equal blocks: worst %.6f at k=5 (beta=1/4), nine blocks at beta=1/5: %.4f; "
          "Lemma A: 3000 profiles (K<=80), %d direct, worst Phi(units) %.6f <= %.6f"
          % (w, e9, direct, worst, LOG2C))

if __name__ == "__main__":
    run()
