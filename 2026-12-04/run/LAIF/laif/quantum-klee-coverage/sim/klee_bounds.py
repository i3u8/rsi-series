"""Parameter bookkeeping for quantum Klee's Coverage (README: Theorems 3 and 5, Proposition 6).

(a) Padding constant: the weight of an interior (d-2)-face is h^{(i+j)/d} <= h^{2-1/d}, a box has at most
    4*C(d,2) such faces, so w(a) <= kappa(h)*|a| needs kappa = 2d(d-1)h^{2-1/d}; then
    m = h^{2/d}/kappa < 1 for every h >= 1, d >= 2 (the padded size does not shrink).
    Repair: instance length = weight budget, null padding  ->  m = h^{2/d}.
(b) Recurrence T(n) <= c sqrt(h) T(n/h^{2/d}) + A n: exponent alpha(h) = log(c sqrt h)/log(h^{2/d}),
    T = O(n) if alpha < 1, else O(n^alpha); alpha -> d/4 as h -> infinity.
(c) Lower-bound exponents: unconditional query exponent 1 in every d (Surjectivity [2n-2] -> [n] needs
    Omega(n) quantum queries, 1008.2422), and for d = 5..7 the conditional gamma_d/2 > 1 under the
    quantum 3-uniform hyperclique hypothesis (gamma_d from prefix covering designs, 2303.08612).
(d) Small checks of the reductions: 1D Surjectivity embedding, d-clique -> coverage in R^d, and the
    (3, 3g, 2g+1) and (d, d+1, 3) prefix covering designs.
"""
import itertools, math
from fractions import Fraction

# (a)
for d in range(2, 9):
    for h in [2, 10, 10**3, 10**6, 10**12]:
        kappa = 2*d*(d-1)*h**(2 - 1/d)
        assert h**(2/d) / kappa < 1
print("(a) m = h^(2/d)/kappa(h) < 1 for d = 2..8, all tested h")

# (b)
def alpha(d, h, c):
    return (math.log(c) + 0.5*math.log(h)) / ((2/d)*math.log(h))
c = 4.0
print("(b) d  alpha(h=1e6) alpha(h=1e30) alpha(h=1e300)  -> d/4   T(n)")
for d in range(2, 9):
    a = [alpha(d, 10.0**e, c) for e in (6, 30, 300)]
    assert a[0] > a[1] > a[2] > d/4 and a[2] - d/4 < 0.01
    T = "O(n) after O(n log n) sorting" if d <= 3 else f"n^({d}/4+eps)"
    if d <= 3:   # some constant h gives alpha < 1, so the create term dominates
        h_needed = c**(2*d/(4-d))
        assert alpha(d, h_needed*1.0001, c) < 1
    print(f"   {d}  {a[0]:.4f}      {a[1]:.4f}        {a[2]:.4f}        {d/4:.4f}  {T}")

# (c) gamma_d from Table 1 of 2303.08612 (best known prefix covering designs)
gamma = {3: Fraction(3, 2), 4: Fraction(40, 21), 5: Fraction(40, 18), 6: Fraction(18, 7), 7: Fraction(3)}
assert abs(float(gamma[4]) - 1.90476) < 1e-5 and abs(float(gamma[5]) - 2.22222) < 1e-5
assert abs(float(gamma[6]) - 2.5714) < 1e-4
print("(c) d  quantum upper  classical  unconditional lower  conditional lower (gamma_d/2, d >= 5)")
for d in range(2, 8):
    up = 1 if d <= 3 else d/4
    lo = max(1.0, float(gamma[d]) / 2) if d >= 5 else 1.0
    assert lo <= up + 1e-12
    if d <= 3: assert up == lo                      # tight up to polylog factors
    if d >= 5: assert float(gamma[d]) / 2 > 1       # the conditional bound only matters for d >= 5
    cond = f"{float(gamma[d])/2:.4f}" if d >= 5 else "-"
    print(f"   {d}  {up:.4f}{'' if d <= 3 else '+eps'}       {d/2:.1f}        1 (queries)          {cond}")

# (d1) 1D Surjectivity embedding: x in [R]^n is onto iff unit intervals [x_i, x_i+1) cover [0, R)
#      (1008.2422 uses n = 2R - 2; one box query = one query to x)
for n, R in [(4, 2), (5, 3), (6, 3), (6, 4)]:
    for x in itertools.product(range(R), repeat=n):
        assert (set(x) == set(range(R))) == all(any(xi <= p < xi+1 for xi in x) for p in range(R))

# (d2) d-clique -> coverage in R^d: for each pair (a,b) of coordinates and each non-edge (u,v)
#      (including u = v) a box fixing x_a = u, x_b = v.  Uncovered cell <=> d-clique.
def clique_cover(nv, E, d):
    boxes = []
    for a, b in itertools.combinations(range(d), 2):
        for u in range(nv):
            for v in range(nv):
                if u == v or frozenset((u, v)) not in E:
                    boxes.append(tuple((u, u+1) if k == a else (v, v+1) if k == b else (0, nv) for k in range(d)))
    return boxes
import random
rng = random.Random(3)
for t in range(300):
    nv, d = rng.randrange(2, 6), rng.choice([3, 4])
    E = {frozenset(p) for p in itertools.combinations(range(nv), 2) if rng.random() < 0.6}
    has = any(all(frozenset(p) in E for p in itertools.combinations(S, 2)) for S in itertools.combinations(range(nv), d))
    boxes = clique_cover(nv, E, d)
    assert len(boxes) <= math.comb(d, 2) * nv * nv
    unc = any(not any(all(b[k][0] <= c[k] < b[k][1] for k in range(d)) for b in boxes)
              for c in itertools.product(range(nv), repeat=d))
    assert unc == has

# (d3) prefix covering designs (Definition 1 of 2303.08612)
def is_pcd(seqs, K, alpha_):
    occ = {}
    for i, s in enumerate(seqs):
        for l, x in enumerate(s, 1): occ.setdefault(x, []).append(l)
    for x, ls in occ.items():
        if len(ls) > 1 and min(ls) + max(ls) > alpha_ + 1: return False
    for T in itertools.combinations(range(1, K+1), 3):
        best = min((sum(max([0] + [l for l, y in enumerate(s, 1) if y in sel]) for s, sel in zip(seqs, choice))
                    for choice in itertools.product(*[[set(c) for c in powerset(T) if set(c) <= set(s)] for s in seqs])
                    if set().union(*choice) >= set(T)), default=10**9)
        if best > alpha_: return False
    return True
def powerset(T):
    return [c for r in range(len(T)+1) for c in itertools.combinations(T, r)]
for g in range(1, 4):
    A = list(range(1, g+1)); B = list(range(g+1, 2*g+1)); C = list(range(2*g+1, 3*g+1))
    seqs = [A + B[::-1], B + C[::-1], C + A[::-1]]
    assert is_pcd(seqs, 3*g, 2*g+1) and not is_pcd(seqs, 3*g, 2*g)
for d in range(3, 6):
    assert is_pcd([[i, d+1] for i in range(1, d+1)], d+1, 3)
print("(d) Surjectivity embedding, clique reduction (300 graphs), prefix covering designs: ok")
