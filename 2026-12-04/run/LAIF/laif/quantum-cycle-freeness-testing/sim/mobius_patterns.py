"""Checks Step 2 of the proof of Theorem 3 (README) on a small domain: colored multigraphs on 5 vertices with c = 2 colors,
each color class a partial matching (the domain D of the hard distribution, down-closed).
 (a) The functions G -> [F subset of G], F in D, are a basis of the functions on D (zeta matrix invertible).
 (b) For random functions r on D that vanish on every forest, the unique coefficients c_F with
     r = sum_F c_F [F subset of G] vanish on every forest pattern F (so only patterns of cycle rank >= 1 remain).
 (c) Hand-checked pattern probabilities of the hard distribution (formal, ell blocks, M ambient vertices):
     2-cycle (colors 1,2) ell/(M-ell)^2, path u-v-w (colors 1,2) 1/(M-ell)^2, triangle (colors 1,2,3) ell/(M-ell)^3:
     the power of ell is the cycle rank, here checked by exact Monte-Carlo-free enumeration for small M."""
import itertools, random
from fractions import Fraction
import numpy as np

V = range(5)


def partial_matchings(vs):
    vs = list(vs)
    if not vs:
        return [frozenset()]
    v, rest = vs[0], vs[1:]
    out = [m for m in partial_matchings(rest)]                       # v unmatched
    for u in rest:
        out += [m | {frozenset((v, u))} for m in partial_matchings([w for w in rest if w != u])]
    return out


PM = partial_matchings(V)
D = [(a, b) for a in PM for b in PM]                                   # color 1, color 2


def edges(G):
    return [(tuple(e), j) for j, m in enumerate(G) for e in m]


def cycle_rank(G):
    E = edges(G); par = {v: v for v in V}
    def f(x):
        while par[x] != x:
            x = par[x]
        return x
    beta = 0
    for (a, b), _ in E:
        ra, rb = f(a), f(b)
        if ra == rb:
            beta += 1
        else:
            par[ra] = rb
    return beta


def sub(F, G):
    return F[0] <= G[0] and F[1] <= G[1]


Z = np.array([[1.0 if sub(F, G) else 0.0 for F in D] for G in D])
assert np.linalg.matrix_rank(Z) == len(D)                                                     # (a)
forest = [cycle_rank(G) == 0 for G in D]
rng = random.Random(7)
for _ in range(20):
    r = np.array([0.0 if fo else rng.random() for fo in forest])
    c = np.linalg.solve(Z, r)
    assert max(abs(c[i]) for i in range(len(D)) if forest[i]) < 1e-9                         # (b)
print(f"(a),(b): |D| = {len(D)}, forests {sum(forest)}, zeta invertible, forest coefficients vanish (20 random r)")


def W_exact(M, ell, verts, pattern):
    """Exact probability that every colored edge of the pattern occurs, formal process: each visible vertex picks
    a block uniformly; within a block of size s = M/ell, each color is a uniform perfect matching. Prescribed
    edges of one color are disjoint, so Pr = prod over colors of prod_{a=1}^{r} 1/(s - 2a + 1), all in one block."""
    s = M // ell; tot = Fraction(0)
    for blocks in itertools.product(range(ell), repeat=len(verts)):
        bl = dict(zip(verts, blocks))
        if any(bl[u] != bl[v] for (u, v), _ in pattern):
            continue
        p = Fraction(1, ell ** len(verts))
        for j in {j for _, j in pattern}:
            for a in range(1, sum(1 for _, jj in pattern if jj == j) + 1):
                p *= Fraction(1, s - 2 * a + 1)
        tot += p
    return tot


for M, ell in [(12, 1), (12, 2), (24, 3), (24, 4)]:
    assert W_exact(M, ell, "uv", [(("u", "v"), 1), (("u", "v"), 2)]) == Fraction(ell, (M - ell) ** 2)
    assert W_exact(M, ell, "uvw", [(("u", "v"), 1), (("v", "w"), 2)]) == Fraction(1, (M - ell) ** 2)
    assert W_exact(M, ell, "uvw", [(("u", "v"), 1), (("v", "w"), 2), (("u", "w"), 3)]) == Fraction(ell, (M - ell) ** 3)
print("(c): 2-cycle, path, triangle pattern probabilities match ell^beta / (M - ell)^e")
