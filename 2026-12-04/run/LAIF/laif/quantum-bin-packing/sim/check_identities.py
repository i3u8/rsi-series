"""Checks of README.md against brute force on random instances: the next-fit DP (Lemma 1), the merge identity
(Lemma 2), the segment identity (Lemma 3), the DP restricted to a set family (Lemma 4), and the whole algorithm of
Theorem 1 with each quantum minimum finding replaced by an exhaustive minimum, for even and odd n."""
import itertools, random, sys
INF = None                                               # +infinity: no supported order

def partitions(items):
    if not items: yield []; return
    first, rest = items[0], items[1:]
    for p in partitions(rest):
        for i in range(len(p)): yield p[:i] + [[first] + p[i]] + p[i+1:]
        yield [[first]] + p

def brute(X, s, C):
    """(OPT(X), least bin load over packings of X into OPT(X) bins); (0, C) for the empty set."""
    if not X: return (0, C)
    best = None
    for p in partitions(list(X)):
        loads = [sum(s[i] for i in B) for B in p]
        if max(loads) <= C:
            v = (len(p), min(loads))
            best = v if best is None or v < best else best
    return best

def ext(st, size, C):
    b, l = st
    return (b, l + size) if l + size <= C else (b + 1, size)

def dp_all(n, s, C):
    dp = {0: (0, C)}
    for m in range(1, 1 << n):
        dp[m] = min(ext(dp[m & ~(1 << i)], s[i], C) for i in range(n) if m >> i & 1)
    return dp

def ext_classical(st, W, s, C):
    """lexmin over orders of W of next-fit from state st (classical DP over the subcube of W)."""
    best = {0: st}
    for m in range(1, 1 << len(W)):
        best[m] = min(ext(best[m & ~(1 << j)], s[W[j]], C) for j in range(len(W)) if m >> j & 1)
    return best[(1 << len(W)) - 1]

def mask(S): return sum(1 << i for i in S)

def ext_bridge(st, W, s, C, dp):
    """Lemma 3: lexmin over F subset W with l + s(F) <= C of dp(W\\F) shifted, or (b, l + s(W)) for F = W."""
    b, l = st; Wm = mask(W); out = []
    for r in range(len(W) + 1):
        for F in itertools.combinations(W, r):
            sF = sum(s[i] for i in F)
            if b == 0 and F: continue                   # no open bin
            if l + sF > C: continue
            Z = Wm & ~mask(F)
            if Z == 0: out.append((b, l + sF) if b else (0, C))
            else: out.append((b + dp[Z][0], dp[Z][1]))
    return min(out)

def merge(a, c, C):
    return a[0] + c[0] - (1 if a[0] and c[0] and a[1] + c[1] <= C else 0)

def algorithm(n, s, C, dp, levels):
    """Theorem 1 schedule with exhaustive minima: table for |Y| <= levels[0]; level sizes levels[0] < ... < n//2."""
    U = list(range(n)); a = levels[0]
    def dpq(X):                                          # X: tuple of items, |X| in levels
        k = len(X)
        if k <= a: return dp[mask(X)]                    # QRAM table
        kp = max(L for L in levels if L < k)
        assert k - kp <= a                               # segment items all fit the table
        best = None
        for Y in itertools.combinations(X, kp):
            W = [i for i in X if i not in Y]
            v = ext_bridge(dpq(Y), W, s, C, dp)
            best = v if best is None or v < best else best
        return best
    h = n // 2                                           # odd n: the complement has ceil(n/2) items, a level too
    assert h in levels and n - h in levels
    return min(merge(dpq(S), dpq(tuple(i for i in U if i not in S)), C) for S in itertools.combinations(U, h))

def nf(order, s, C, st=(0, None)):
    st = (0, C) if st[1] is None else st
    for i in order: st = ext(st, s[i], C)
    return st

def restricted_dp(n, s, C, fam):
    """Lemma 4: dp_F over the family fam (set of masks containing 0); None = +infinity."""
    d = {0: (0, C)}
    for m in sorted(fam, key=lambda x: bin(x).count("1")):
        if m == 0: continue
        c = [ext(d[m & ~(1 << i)], s[i], C) for i in range(n) if m >> i & 1 and d.get(m & ~(1 << i)) is not None]
        d[m] = min(c) if c else INF
    return d

def supported_min(n, s, C, fam):
    best = INF
    for order in itertools.permutations(range(n)):
        pre = 0; ok = True
        for i in order:
            pre |= 1 << i
            if pre not in fam: ok = False; break
        if ok:
            v = nf(order, s, C); best = v if best is None or v < best else best
    return best

def instance(rng, nmax):
    n = rng.randint(1, nmax); C = rng.choice([1, 2, 3, 4, 5, 8, 10, 13, 20, 64])
    mode = rng.random()
    if mode < .15: s = [rng.randint(1, C)] * n                                  # all sizes equal
    elif mode < .25: s = [rng.choice([1, C]) for _ in range(n)]
    elif mode < .35: s = [rng.randint((C + 1) // 2, C) for _ in range(n)]           # large items
    elif mode < .55: s = [rng.randint(1, C) for _ in range(n)]
    elif mode < .8: s = [rng.randint(1, max(1, C // 2)) for _ in range(n)]
    else: s = [rng.randint(1, max(1, C // 4)) for _ in range(n)]
    return n, s, C

def run(trials, nmax, seed):
    rng = random.Random(seed); cnt = 0; fams = 0
    for t in range(trials):
        n, s, C = instance(rng, nmax)
        dp = dp_all(n, s, C); full = (1 << n) - 1
        for m in range(1 << n):                            # Lemma 1
            X = [i for i in range(n) if m >> i & 1]
            assert dp[m] == brute(X, s, C), (s, C, X)
        OPT = dp[full][0]
        for k in range(n + 1):                             # Lemma 2, every split size k
            v = min(merge(dp[mask(S)], dp[full & ~mask(S)], C) for S in itertools.combinations(range(n), k))
            assert v == OPT, (s, C, k)
        for _ in range(4):                                 # Lemma 3, random segments and start states
            W = [i for i in range(n) if rng.random() < .6]
            b = rng.randint(0, 3); l = C if b == 0 else rng.randint(1, C)
            assert ext_classical((b, l), W, s, C) == ext_bridge((b, l), W, s, C, dp), (s, C, W, b, l)
        for p in range(n + 1):                             # chain identity: dp(X) = min_|Y|=p Ext(dp Y)
            v = min(ext_classical(dp[mask(Y)], [i for i in range(n) if i not in Y], s, C) for Y in itertools.combinations(range(n), p))
            assert v == dp[full], (s, C, p)
        if n >= 4:                                         # whole algorithm with a small schedule
            h = n // 2; a = max(1, h // 2)
            levels = sorted(set([a, n - h] + [L for L in range(a + 1, h + 1) if L == h or rng.random() < .5]))
            if all(levels[i + 1] - levels[i] <= a for i in range(len(levels) - 1)):
                assert algorithm(n, s, C, dp, levels) == OPT, (s, C, levels); cnt += 1
        if n <= 7:                                         # Lemma 4 on random families, and min over a cover
            full = (1 << n) - 1
            for _ in range(3):
                if rng.random() < .5:
                    fam = {0, full} | {m for m in range(1, full) if rng.random() < .4}
                else:                                      # unions of 1 to 3 random chains
                    fam = {0}
                    for _ in range(rng.randint(1, 3)):
                        pre = 0
                        for i in rng.sample(range(n), n): pre |= 1 << i; fam.add(pre)
                d = restricted_dp(n, s, C, fam)
                assert d[full] == supported_min(n, s, C, fam), (s, C)
                assert d[full] is None or d[full] >= dp[full]
                fams += 1
    return cnt, fams

if __name__ == "__main__":
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    c, f = run(trials, 8, 1)
    print(f"ok: {trials} instances (n <= 8, C in 1..64), Lemmas 1-3 and chain identity; "
          f"full algorithm on {c} (odd and even n); Lemma 4 on {f} families")
