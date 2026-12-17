# Brute-force check of the algorithm of Theorem 1 on small n with random real values.
# Quantum maximum finding is replaced by an exhaustive maximum. For every k <= 7 and every size vector
# a_1 >= ... >= a_k (sum n), the tree T_a of cert.opt_tree is evaluated: a node searches all ordered tuples of
# disjoint sets with the sizes of its children; leaf i reads v(X) if a_i > n/4 and the table f(X) if a_i <= n/4.
# Asserts: output = 3^n subset DP; every node's search space has multinomial size; every returned value
# is at most f (soundness); the units of Lemma 2 built from an optimal partition reach f exactly;
# the table filled by the per-entry recurrence equals the DP with consistent argmax pointers; and the
# three-way identity f(S) = max_{|P|,|R| <= s/2} f(P) + v(B) + f(R).
import itertools, math, random, sys
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from cert import opt_tree
from regress import pack
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 0)

def lmult(s, gs): return (math.lgamma(s+1)-sum(math.lgamma(g+1) for g in gs))/math.log(2)
def dp_all(n, v):
    f = [0.0]*(1 << n); arg = [0]*(1 << n)
    for S in range(1, 1 << n):
        low = S & -S; rest = S ^ low; best = -1e300; T = rest
        while True:
            B = T | low
            if v[B]+f[S ^ B] > best: best = v[B]+f[S ^ B]; arg[S] = B
            if T == 0: break
            T = (T-1) & rest
        f[S] = best
    return f, arg
def parts_le(n, k, m=None):
    m = n if m is None else m
    if n == 0: yield (); return
    if k == 0: return
    for a in range(min(n, m), 0, -1):
        for p in parts_le(n-a, k-1, a): yield (a,)+p
def leaves(t): return [t] if isinstance(t, int) else [x for c in t for x in leaves(c)]

def evaluate(n, v, f, a, tree, S):
    """exhaustive version of the quantum search over the tree; returns max value over all tuples."""
    beta_n = n//4
    def ev(t, X):
        if isinstance(t, int): return v[X] if a[t] > beta_n else f[X]
        sizes = [sum(a[i] for i in leaves(c)) for c in t]
        elems = [e for e in range(n) if X >> e & 1]; best = -1e300; cnt = 0
        def rec(rem, j, acc):
            nonlocal best, cnt
            if j == len(t): cnt += 1; best = max(best, acc); return
            for Y in itertools.combinations([e for e in elems if rem >> e & 1], sizes[j]):
                Ym = sum(1 << e for e in Y); rec(rem ^ Ym, j+1, acc + ev(t[j], Ym))
        rec(X, 0, 0.0)
        assert abs(math.log2(cnt) - lmult(sum(sizes), sizes)) < 1e-9
        assert best <= f[X] + 1e-6*max(1, abs(f[X]))
        return best
    return ev(tree, S)

def run(n, trials):
    for t in range(trials):
        v = [0.0]+[random.uniform(-10, 10)*random.choice([1, 1e6]) for _ in range((1 << n)-1)]
        if t % 3 == 2:  # many small blocks in the optimum: the table leaves are needed
            v = [0.0]+[(random.uniform(5, 10) if bin(B).count('1') <= 2 else random.uniform(-10, 0))
                       for B in range(1, 1 << n)]
        f, arg = dp_all(n, v); full = (1 << n)-1
        # table rows used by the algorithm: |X| <= n/4, recomputed by the per-entry recurrence
        for X in range(1, 1 << n):
            if bin(X).count('1') <= n//4:
                B = arg[X]; assert B & X == B and (X & -X) & B and abs(v[B]+f[X ^ B]-f[X]) < 1e-6*max(1, abs(f[X]))
        best = -1e300
        for k in range(1, 8):
            for a in parts_le(n, k):
                if len(a) != k: continue
                if k == 1: val = v[full]
                else:
                    tree = opt_tree([x/n for x in a])[1]; val = evaluate(n, v, f, a, tree, full)
                best = max(best, val)
        assert abs(best - f[full]) <= 1e-9*max(1, abs(f[full])), (best, f[full])
        # Lemma 2 on an optimal partition: units <= 7, and the tuple of units reaches f
        blocks = []; S = full
        while S: blocks.append(arg[S]); S ^= arg[S]
        big = [B for B in blocks if 4*bin(B).count('1') > n]; small = [B for B in blocks if B not in big]
        bins = []
        for B in sorted(small, key=lambda B: -bin(B).count('1')):
            for i in range(len(bins)):
                if 4*(bin(bins[i]).count('1')+bin(B).count('1')) <= n: bins[i] |= B; break
            else: bins.append(B)
        merged = True
        while merged and len(bins) >= 2:
            merged = False; bins.sort(key=lambda B: bin(B).count('1'))
            if 4*(bin(bins[0]).count('1')+bin(bins[1]).count('1')) <= n: bins = [bins[0] | bins[1]]+bins[2:]; merged = True
        units = big+bins; assert len(units) <= 7
        assert abs(sum((v[U] if 4*bin(U).count('1') > n else f[U]) for U in units) - f[full]) <= 1e-9*max(1, abs(f[full]))
        # three-way identity
        best = -1e300
        for B in range(1, 1 << n):
            rest = full ^ B; T = rest
            while True:
                P, R = T, rest ^ T
                if 2*bin(P).count('1') <= n and 2*bin(R).count('1') <= n: best = max(best, f[P]+v[B]+f[R])
                if T == 0: break
                T = (T-1) & rest
        assert abs(best-f[full]) <= 1e-9*max(1, abs(f[full]))
    print("n=%d: %d random instances OK" % (n, trials))

if __name__ == "__main__":
    run(4, 30); run(5, 30); run(6, 15); run(7, 6); run(8, 3)
