"""Checks for Theorem 7, Propositions 8 and 9 of the README (Klee's coverage and measure).

(a) Recurrence of Theorem 7 with h(l) = 2^ceil(sqrt(log2 l)) chosen per level:
    T(l) = c sqrt(h) (T(ceil(l/h^{2/d})) + log h) + A h l, base case l <= 6 (ceilings ignored in log space), initial budget
    l0 >= 2d(d-1) h(l0)^2 n.  Asserts log2(T/n^{max(1,d/4)}) <= K_d sqrt(log2 n) for d = 4..7 and n up to
    2^4096; with a constant h the excess grows linearly in log n (a factor n^eps).
(b) Max-3-SAT (>= t satisfied clauses) -> K-partite 3-uniform K-hyperclique, one instance per split
    (t_T)_T of clause counts over triples T of variable groups.  Brute force on random formulas.
(c) Prefix covering design (d, d+1, 3) -> coverage in R^d: uncovered unit cells <-> K-hypercliques
    one to one, so the union volume is U^d - #hypercliques.
"""
import itertools, math, random

# (a) ------------------------------------------------------------------------------------------
def hof(lg):                                                 # log2 h(l) for log2 l = lg
    return math.ceil(math.sqrt(max(lg, 1.0)))

def log2_T(n_log2, d, c=2.0, A=1.0, const_logh=None):
    """log2 of the unrolled recurrence with h chosen per level (or a constant h)."""
    H = (lambda lg: const_logh) if const_logh else hof
    l0 = n_log2
    for _ in range(50):                                      # fixed point l0 >= 2d(d-1) h(l0)^2 n
        l0 = math.log2(2*d*(d-1)) + 2*H(l0) + n_log2
    terms, mult, lg = [], 0.0, l0                            # mult = log2 of prod (c sqrt h_j)
    while lg > math.log2(6):
        lh = H(lg)
        terms.append(mult + math.log2(A) + lh + lg)          # create step at this level, all calls
        mult += math.log2(c) + lh/2
        lg = max(lg - (2/d)*lh, 0.0)                         # log2 of l/h^{2/d} (ceiling ignored in log space)
    terms.append(mult)                                       # leaves of constant size
    mx = max(terms)
    return mx + math.log2(sum(2.0 ** (t - mx) for t in terms))

for d in range(4, 8):
    e = max(1.0, d/4)
    ratios = []
    for nl in [64, 256, 1024, 4096]:
        ratios.append((log2_T(nl, d) - e*nl) / math.sqrt(nl))
    K = max(ratios)
    assert K < 4 * d and ratios[-1] <= ratios[0] + 1e-9, ratios      # O(sqrt log n), not growing
    e1, e2 = (log2_T(nl, d, const_logh=20) - e*nl for nl in (1024, 4096))
    assert e2 - e1 > 0.5 * (4096 - 1024) * (d/2) / 20 * math.log2(2.0)   # constant h: factor n^eps
    print(f"(a) d={d}: log2(T/n^{e:g})/sqrt(log2 n) = " + ", ".join(f"{r:.2f}" for r in ratios))

# (b) ------------------------------------------------------------------------------------------
def max3sat_via_hyperclique(nv, clauses, t, K):
    groups = [list(range(g, nv, K)) for g in range(K)]       # K groups of variables
    gid = {v: g for g, vs in enumerate(groups) for v in vs}
    triples = list(itertools.combinations(range(K), 3))
    owner = []                                               # each clause -> a triple of groups containing its vars
    for cl in clauses:
        gs = sorted({gid[abs(l)-1] for l in cl})
        owner.append(next(T for T in triples if set(gs) <= set(T)))
    m_T = {T: sum(1 for o in owner if o == T) for T in triples}
    assigns = [list(itertools.product([False, True], repeat=len(vs))) for vs in groups]
    def count(T, us):                                        # satisfied clauses owned by T
        val = {}
        for g, u in zip(T, us):
            for v, b in zip(groups[g], u): val[v] = b
        return sum(1 for cl, o in zip(clauses, owner) if o == T and any(val[abs(l)-1] == (l > 0) for l in cl))
    found = False
    for split in itertools.product(*[range(m_T[T]+1) for T in triples]):
        if sum(split) < t: continue
        target = dict(zip(triples, split))
        # hyperedge {u_a, u_b, u_c} iff count = target; search a K-hyperclique by brute force
        for f in itertools.product(*[range(len(a)) for a in assigns]):
            if all(count(T, [assigns[g][f[g]] for g in T]) == target[T] for T in triples):
                found = True; break
        if found: break
    return found

rng = random.Random(5)
for trial in range(25):
    K = 4; nv = rng.choice([4, 5, 6]); m = rng.randrange(2, 6)
    clauses = [tuple(rng.choice([1, -1]) * v for v in rng.sample(range(1, nv+1), 3)) for _ in range(m)]
    best = max(sum(1 for cl in clauses if any(a[abs(l)-1] == (l > 0) for l in cl))
               for a in itertools.product([False, True], repeat=nv))
    for t in (best, best + 1):
        assert max3sat_via_hyperclique(nv, clauses, t, K) == (t <= best)
print("(b) Max-3-SAT -> 4-hyperclique reduction: 25 random formulas, both thresholds: ok")

# (c) ------------------------------------------------------------------------------------------
def pcd_coverage_count(d, n, E):
    """Design s_i = (i, d+1), K = d+1, alpha = 3. Coordinate value = base-n pair (v[1], v[2]) in [0, n^2)."""
    U = n * n
    full = (0, U)
    I1 = lambda a: (a*n, a*n + n)                             # prefix of length 1 fixed to a
    I2 = lambda a, b: (a*n + b, a*n + b + 1)                  # prefix of length 2 fixed to (a, b)
    Ilt = lambda a, b: (a*n, a*n + b)                         # first = a, second < b
    Igt = lambda a, b: (a*n + b + 1, a*n + n)                 # first = a, second > b
    def box(**dims):
        return tuple(dims.get(f"x{k}", full) for k in range(d))
    boxes = []
    K = d + 1
    for a, b, c in itertools.combinations(range(K), 3):       # edge-checking boxes
        for fa, fb, fc in itertools.product(range(n), repeat=3):
            if frozenset(((a, fa), (b, fb), (c, fc))) in E: continue
            if c < d:                                       # a, b, c are dims, prefixes of length 1
                boxes.append(box(**{f"x{a}": I1(fa), f"x{b}": I1(fb), f"x{c}": I1(fc)}))
            else:                                           # c = d+1 (index d): prefix length 2 in dim a
                boxes.append(box(**{f"x{a}": I2(fa, fc), f"x{b}": I1(fb)}))
    for i in range(1, d):                                     # consistency of element d+1 (second entries)
        for a, u, b in itertools.product(range(n), repeat=3):
            if u > 0: boxes.append(box(x0=I2(a, u), **{f"x{i}": Ilt(b, u)}))
            if u < n-1: boxes.append(box(x0=I2(a, u), **{f"x{i}": Igt(b, u)}))
    assert len(boxes) <= (math.comb(K, 3) + 2*(d-1)) * n**3
    unc = 0
    for cell in itertools.product(range(U), repeat=d):
        if not any(all(bx[k][0] <= cell[k] < bx[k][1] for k in range(d)) for bx in boxes): unc += 1
    hc = sum(1 for f in itertools.product(range(n), repeat=K)
             if all(frozenset(((a, f[a]), (b, f[b]), (c, f[c]))) in E for a, b, c in itertools.combinations(range(K), 3)))
    return unc, hc, U**d - unc

for trial in range(12):
    d = 3 if trial < 8 else 4; n = 3 if d == 3 else 2; K = d + 1
    E = {frozenset(((a, x), (b, y), (c, z))) for a, b, c in itertools.combinations(range(K), 3)
         for x, y, z in itertools.product(range(n), repeat=3) if rng.random() < 0.8}
    unc, hc, vol = pcd_coverage_count(d, n, E)
    assert unc == hc, (unc, hc)
print("(c) (d, d+1, 3) design reduction, d = 3, 4: #uncovered cells = #hypercliques (volume = U^d - #HC): ok")
