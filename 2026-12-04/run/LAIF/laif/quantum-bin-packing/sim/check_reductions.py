"""Brute-force checks of the reductions of Corollary 6 of README.md to the load model:
- Q||Cmax: machine j with speed v_j finishes by T iff its total processing requirement is at most T v_j, so the
  decision at T is the load model with C_j = floor(T v_j), s_ij = p_i; the least candidate T = (sum of a subset)/v_j
  that passes is the optimal makespan.
- R||Cmax with zero and forbidden entries: the transform s' = (n+1)s + 1, C' = (n+1)T + n keeps the fitting sets.
- Multiple Knapsack: a trash bin K+1 with sizes p_i and capacity sum(p) - P* is feasible iff profit P* is reachable.
Feasibility in the load model is Reach([n]) != {} (Lemma 7(b))."""
import itertools, random, sys, os
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_load as cl

def model(n, caps, sizes):                      # sizes[i][j-1] (None = forbidden), caps[j-1]; no side dimensions
    K = len(caps)
    return cl.Inst(n, K, [0] + list(caps), [()] * (K + 1), [[None] + list(r) for r in sizes], [[()] * (K + 1) for _ in range(n)])

def fits(I): return bool(cl.reach(I, range(I.n), I.start()))

def run(trials, seed):
    rng = random.Random(seed); cq = cr = ck = 0
    for _ in range(trials):
        n = rng.randint(1, 6); m = rng.randint(1, 3)
        # Q||Cmax
        p = [rng.randint(1, 6) for _ in range(n)]; v = [rng.randint(1, 3) for _ in range(m)]
        opt = min(max(Fr(sum(p[i] for i in range(n) if a[i] == j), v[j]) for j in range(m))
                  for a in itertools.product(range(m), repeat=n))
        cands = sorted({Fr(sum(F), v[j]) for j in range(m) for r in range(n + 1) for F in itertools.combinations(p, r)})
        dec = {T: fits(model(n, [int(T * v[j]) for j in range(m)], [[p[i]] * m for i in range(n)])) for T in cands}
        assert all(dec[T] == (opt <= T) for T in cands) and min(T for T in cands if dec[T]) == opt, "Q||Cmax"
        cq += 1
        # R||Cmax with zeros and forbidden pairs, positivity transform
        P = [[rng.choice([None, 0, 0, 1, 2, 3, 4, 5]) for _ in range(m)] for _ in range(n)]
        if any(all(x is None for x in row) for row in P): continue
        def ok(T):
            for a in itertools.product(range(m), repeat=n):
                if all(P[i][a[i]] is not None for i in range(n)) and \
                   all(sum(P[i][j] for i in range(n) if a[i] == j) <= T for j in range(m)): return True
            return False
        for T in range(0, 12):
            S = [[None if x is None else (n + 1) * x + 1 for x in row] for row in P]
            assert fits(model(n, [(n + 1) * T + n] * m, S)) == ok(T), "R||Cmax transform"
        cr += 1
        # Multiple Knapsack via the trash bin
        K = m; w = [rng.randint(1, 8) for _ in range(n)]; pr = [rng.randint(1, 9) for _ in range(n)]
        W = [rng.randint(0, 12) for _ in range(K)]
        best = 0
        for a in itertools.product(range(K + 1), repeat=n):           # 0 = not packed
            if all(sum(w[i] for i in range(n) if a[i] == j) <= W[j - 1] for j in range(1, K + 1)):
                best = max(best, sum(pr[i] for i in range(n) if a[i]))
        tot = sum(pr)
        for Pstar in range(0, tot + 2):
            if tot - Pstar < 0: assert Pstar > best; continue              # negative capacity: infeasible
            I = model(n, W + [tot - Pstar], [[w[i]] * K + [pr[i]] for i in range(n)])
            assert fits(I) == (Pstar <= best), ("Multiple Knapsack", Pstar, best)
        ck += 1
    return cq, cr, ck

if __name__ == "__main__":
    cq, cr, ck = run(int(sys.argv[1]) if len(sys.argv) > 1 else 300, 4)
    print(f"ok: Q||Cmax on {cq}, R||Cmax transform on {cr}, Multiple Knapsack on {ck} random instances (n <= 6, m <= 3)")
