"""Theorems 6 and 8 (README, Hamiltonian motifs): exponent comparison, stopping rule and lower-bound family.
Part 1: with n = N, m = N^b (1 <= b <= 2), n_F = N^a (0 <= a <= k b/2), costs as exponents of N, all capped at
n + m (exponent max(1, b)), since both algorithms can read the whole graph:
  classical [12]        : min(max(1 - a/k, k b/2 - a), max(1, b))
  Theorem 6 (quantum)   : min(max(1 - g, k b/4 - a/2), max(1, b)),  g = min((1 + a)/(k + 1), b/2)
  Theorem 8 (quantum LB): 1/2 - a/(2k), only where it is proved: b >= 2a/k (m at least the size of one block) for
                          non-bipartite F, and in addition b <= 3/2 for F = C_4.
Asserts Theorem 6 <= classical; Theorem 6 >= Theorem 8 where proved; g >= a/k; the first term of Theorem 6 is k/(k+1)
times the classical first term when g is not capped; and Theorem 6 is strictly below the classical bound exactly when
a < k b/2 and k b/2 - a < 2 max(1, b).
Part 2: Family B of Theorem 8. A block K_w has binom(w, k) n_F(K_k) copies of F; forests have none; a complete
bipartite base has no copy of a non-bipartite F and does have copies of C_4.
Part 3: the stopping rule of the search in Theorem 6 with M = 20 sqrt(B/nbar) iterations of amplitude estimation.
Run: nice -n 15 perl -e 'alarm 120; exec @ARGV' python -I sim/hm_bounds.py
"""
import itertools, math, random


def expo(k, a, b):
    cap = max(1, b)
    C = min(max(1 - a / k, k * b / 2 - a), cap)
    g = min((1 + a) / (k + 1), b / 2)
    A1, A2 = 1 - g, k * b / 4 - a / 2
    A = min(max(A1, A2), cap)
    L = 0.5 - a / (2 * k)
    return C, g, A1, A2, A, L


def part1():
    nbetter = ntot = 0
    for k in range(3, 9):
        for b in [1 + i / 20 for i in range(21)]:
            for a in [j / 40 * k * b / 2 for j in range(41)]:
                C, g, A1, A2, A, L = expo(k, a, b)
                ntot += 1
                assert A <= C + 1e-12, (k, a, b)
                assert g >= a / k - 1e-12 and g <= b / 2 + 1e-12
                if b >= 2 * a / k - 1e-12: assert A >= L - 1e-12
                if (1 + a) / (k + 1) <= b / 2:
                    assert abs(A1 - k / (k + 1) * (1 - a / k)) < 1e-12
                better = A < C - 1e-9
                cond = a < k * b / 2 - 1e-9 and k * b / 2 - a < 2 * max(1, b) - 1e-9
                assert better == cond, (k, a, b, A, C)
                nbetter += better
    print(f"Part 1: {ntot} grid points; Theorem 6 <= classical everywhere, strictly below at {nbetter} points, exactly "
          f"where n_F < m^(k/2) and m^(k/2)/n_F < (n+m)^2")
    for k, b, lbl in [(4, 1.5, "C_4 range b <= 3/2"), (5, 1.5, "non-bipartite")]:
        print(f"  k={k}, m = n^{b}, n_F = n^a ({lbl}):  a  classical  Thm 6  Thm 8")
        for a in [0, 0.5, 1, 1.5, 2, 2.5, 3]:
            if a > k * b / 2: continue
            C, g, A1, A2, A, L = expo(k, a, b)
            Ls = f"{L:5.3f}" if b >= 2 * a / k - 1e-12 else "  -  "
            print(f"   {a:4.1f}  {C:9.3f}  {A:5.3f}  {Ls}")


def copies(F, k, adj):
    n = len(adj); out = set()
    for S in itertools.combinations(range(n), k):
        for p in itertools.permutations(S):
            es = frozenset(frozenset((p[x], p[y])) for x, y in F)
            if all(tuple(e)[1] in adj[tuple(e)[0]] for e in es): out.add(es)
    return out


def part2():
    rng = random.Random(3)
    motifs = {"C3": ([(0, 1), (1, 2), (2, 0)], 3, False), "C4": ([(i, (i + 1) % 4) for i in range(4)], 4, True),
              "C4+chord": ([(i, (i + 1) % 4) for i in range(4)] + [(0, 2)], 4, False),
              "C5": ([(i, (i + 1) % 5) for i in range(5)], 5, False),
              "C5+chord": ([(i, (i + 1) % 5) for i in range(5)] + [(0, 2)], 5, False),
              "K4": ([(x, y) for x in range(4) for y in range(x + 1, 4)], 4, False)}
    K33 = [set() for _ in range(6)]
    for x in range(3):
        for y in range(3, 6): K33[x].add(y); K33[y].add(x)
    for name, (F, k, bip) in motifs.items():
        inK = len(copies(F, k, [set(range(k)) - {i} for i in range(k)]))
        for w in range(k, k + 3):
            got = len(copies(F, k, [set(range(w)) - {i} for i in range(w)]))
            assert got == math.comb(w, k) * inK and got >= math.comb(w, k)
        for _ in range(5):                                    # random forest on 9 vertices: no copy
            n = 9; adj = [set() for _ in range(n)]
            for v in range(1, n):
                if rng.random() < 0.8:
                    u = rng.randrange(v); adj[u].add(v); adj[v].add(u)
            assert not copies(F, k, adj)
        nb = len(copies(F, k, K33))
        assert (nb > 0) == bip
        print(f"Part 2: {name:8s} copies in K_k = {inK:2d}; K_w has binom(w,k)*{inK}; forests none; K_3,3 has {nb}")


def part3(c=20):
    for eps_cls in [0.1]:                                     # per-copy bias (1 +- eps_cls) of the sampler
        for ratio in [4.0001, 8, 100, 1e4]:                   # nbar / n_F > 4: must continue
            nbar = 1.0; nF = nbar / ratio
            for B in [1e3, 1e9]:
                P = (1 + eps_cls) * nF / B; M = c * math.sqrt(B / nbar)
                nhat = B * (P + 2 * math.pi * math.sqrt(P) / M + math.pi ** 2 / M ** 2)
                assert nhat < nbar / 2, (ratio, nhat)
        for ratio in [1, 0.5, 1e-2, 1e-4]:                    # nbar / n_F <= 1: must stop
            nbar = 1.0; nF = nbar / ratio
            for B in [1e3, 1e9]:
                if nF > B: continue
                P = (1 - eps_cls) * nF / B; M = c * math.sqrt(B / nbar)
                nhat = B * (P - 2 * math.pi * math.sqrt(P) / M - math.pi ** 2 / M ** 2)
                assert nhat >= nbar / 2, (ratio, nhat)
    print(f"Part 3: stopping rule holds with M = {c} sqrt(B/nbar) (continue for nbar > 4 n_F, stop for nbar <= n_F)")


if __name__ == "__main__":
    part1(); part2(); part3()
    print("all hm_bounds checks passed")
