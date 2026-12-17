"""Truncation regime of the traversal and the (1,2)-TSP lower bound.

Forces small truncation thresholds K so that Lemma 2(iii) and both sides of (*) are tested
with truncated traversals, and checks TSP >= max(n, 2n - 2 mu - 1) for (1,2)-metrics whose
distance-1 graph is an odd cycle.
"""
import itertools, math, os, sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mst_estimator as M

rng = np.random.default_rng(5); fired = 0
for name, gen in M.GENS.items():
    for n in (60, 150):
        d = gen(n, rng); mst = M.mst_weight(d); Wt = d[0].max(); eps = 0.1
        for K in (1, 2, 3, 6):
            for i in range(0, 200, 3):
                t = eps * Wt / n * (1 + eps) ** i
                if t > 2 * Wt: break
                ct, lt = M.components(d, t); ct1, lt1 = M.components(d, (1 + eps) * t)
                D = set(); f = np.zeros(n)
                for p in range(n):
                    for _ in range(3):
                        R, E, tr = M.traverse(d, p, t, eps, K, rng)
                        if tr: D.add(lt1[p])
                        else:   # Lemma 2(i): sandwich
                            assert E[lt == lt[p]].all() and not (E & (lt1 != lt1[p])).any()
                            f[p] = 1 / E.sum()
                fired += bool(D)
                assert len(D) * (K + 1) <= 1 + 2 * mst / (eps * t) + 1e-9, (name, n, K, i)  # Lemma 2(iii)
                assert f.sum() <= ct + 1e-9                                                  # (*) upper
                assert f[[p for p in range(n) if lt1[p] not in D]].sum() >= ct1 - len(D) - 1e-9  # (*) lower
assert fired > 100, fired
print("levels with truncation:", fired, "- Lemma 2(i),(iii) and (*) hold")

for n in (5, 7, 9):   # distance-1 graph = odd cycle C_n, maximum matching (n-1)/2
    d = np.full((n, n), 2.0); np.fill_diagonal(d, 0)
    for i in range(n): d[i, (i + 1) % n] = d[(i + 1) % n, i] = 1
    tsp = min(sum(d[t[i], t[(i + 1) % n]] for i in range(n))
              for t in [(0,) + p for p in itertools.permutations(range(1, n))])
    mu = (n - 1) // 2
    assert tsp == n and tsp >= max(n, 2 * n - 2 * mu - 1) and tsp < 2 * n - 2 * mu
print("(1,2)-TSP lower bound max(n, 2n-2mu-1) holds on odd cycles")
