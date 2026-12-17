"""Brute-force check of the colored four-piece identity of Theorem 3 of README.md on small instances.
For a coloring R and a family F_R(D) given by allowed (red, blue) count pairs D:
  V(R) = min over X (|X| = a+b, |X & R| = rX) of merge(sigma_X, tau_Y), Y = U \\ X, where
  sigma_X = min over A subset X (|A| = a, |A & R| = rA) of Ext_{X\\A}(dp_F(A))       (Lemma 4, Lemma 3)
  tau_Y   = min over C subset Y (|C| = c) of Ext_C(dp(Y\\C))                         (Lemma 3, reversed side)
Asserts: V(R) >= OPT for every R (every value is a real packing), and V(R) = OPT whenever R satisfies the coloring
conditions for the bin-by-bin order of a fixed optimal packing (red counts of X*, A*, and F_R(D) supports A*'s order)."""
import itertools, random, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_identities import dp_all, ext_bridge, merge, restricted_dp, partitions, instance, mask

def opt_packing(n, s, C):
    best = None
    for p in partitions(list(range(n))):
        if all(sum(s[i] for i in B) <= C for B in p) and (best is None or len(p) < len(best)): best = p
    return best

def popcount(m): return bin(m).count("1")

def V(n, s, C, dp, R, D, a, b, c, rX, rA):
    full = (1 << n) - 1; Rm = mask(R)
    fam = {m for m in range(1 << n) if (popcount(m & Rm), popcount(m & ~Rm)) in D} | {0}
    dF = restricted_dp(n, s, C, fam)
    best = None
    for X in itertools.combinations(range(n), a + b):
        Xm = mask(X)
        if popcount(Xm & Rm) != rX: continue
        sig = None
        for A in itertools.combinations(X, a):
            Am = mask(A)
            if popcount(Am & Rm) != rA or dF.get(Am) is None: continue
            v = ext_bridge(dF[Am], [i for i in X if i not in A], s, C, dp)
            sig = v if sig is None or v < sig else sig
        if sig is None: continue
        Y = [i for i in range(n) if not Xm >> i & 1]; tau = None
        for Cs in itertools.combinations(Y, c):
            v = ext_bridge(dp[full & ~Xm & ~mask(Cs)], list(Cs), s, C, dp)
            tau = v if tau is None or v < tau else tau
        val = merge(sig, tau, C)
        best = val if best is None or val < best else best
    return best

def run(trials, seed):
    rng = random.Random(seed); hits = tot = 0
    while tot < trials:
        n, s, C = instance(rng, 8)
        if n < 4: continue
        dp = dp_all(n, s, C); OPT = dp[(1 << n) - 1][0]
        a = rng.randint(1, n - 2); b = rng.randint(0, n - a - 1); c = rng.randint(0, n - a - b - 1)
        P = opt_packing(n, s, C); rng.shuffle(P)
        order = [i for B in P for i in rng.sample(B, len(B))]                    # bin-by-bin order
        A_star, X_star = order[:a], order[:a + b]
        for _ in range(6):
            r = rng.randint(0, n); R = rng.sample(range(n), r)
            D = {(i, j) for i in range(n + 1) for j in range(n + 1) if rng.random() < .7}
            if rng.random() < .3: D = {(i, j) for i in range(n + 1) for j in range(n + 1)}
            rX = sum(1 for i in X_star if i in R) if rng.random() < .8 else rng.randint(0, a + b)
            rA = sum(1 for i in A_star if i in R) if rng.random() < .8 else rng.randint(0, a)
            v = V(n, s, C, dp, R, D, a, b, c, rX, rA)
            assert v is None or v >= OPT, (s, C, v, OPT)                          # soundness
            pre = [(sum(1 for i in A_star[:t] if i in R), t - sum(1 for i in A_star[:t] if i in R)) for t in range(1, a + 1)]
            good = (sum(1 for i in X_star if i in R) == rX and sum(1 for i in A_star if i in R) == rA
                    and all(q in D for q in pre))
            if good:
                assert v == OPT, (s, C, R, a, b, c, v, OPT); hits += 1             # completeness
            tot += 1
    return tot, hits

if __name__ == "__main__":
    t, h = run(int(sys.argv[1]) if len(sys.argv) > 1 else 400, 7)
    print(f"ok: {t} (instance, coloring) pairs, soundness on all, completeness on {h} good colorings")
