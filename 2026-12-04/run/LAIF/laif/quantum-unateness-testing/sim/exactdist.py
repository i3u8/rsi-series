"""Exact distance to unateness of the address gadget (Theorem 2) for a = 4, independent of the
proof's counting argument.

For Boolean f the distance to monotonicity equals the size of a maximum matching in the graph of
violated pairs (x < y, f(x) = 1, f(y) = 0), divided by 2^n. The distance to unateness is the
minimum of this over all 2^n orientations sigma, applied to f(x xor sigma). For 12 random
orientation maps o of a 2-to-1 gadget it asserts that the distance is exactly C * 2^{n-a-1} points,
C the number of conflicting colours.
Run: nice -n 15 env OMP_NUM_THREADS=1 python -I exactdist.py
"""
import os
import sys

import numpy as np

sys.setrecursionlimit(10000)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lemma_checks import gadget_table  # noqa: E402

def dist_mono(F, n):
    N = 1 << n
    ones = [x for x in range(N) if F[x] == 1]
    adj = {x: [y for y in range(N) if F[y] == 0 and (x & y) == x and x != y] for x in ones}
    match = {}
    def aug(x, seen):
        for y in adj[x]:
            if y in seen: continue
            seen.add(y)
            if y not in match or aug(match[y], seen):
                match[y] = x; return True
        return False
    return sum(aug(x, set()) for x in ones)

def dist_unate(F, n):
    N = 1 << n
    best = N
    for s in range(N):
        G = np.array([F[x ^ s] for x in range(N)])
        best = min(best, dist_mono(G, n))
    return best

rng = np.random.default_rng(3)
a, m = 4, 6
seen_c = set()
for trial in range(12):
    perm = rng.permutation(m); h = np.empty(m, int)
    for c in range(3): h[perm[2*c]] = h[perm[2*c+1]] = c
    o = rng.integers(0, 2, m)
    C = sum(o[perm[2*c]] != o[perm[2*c+1]] for c in range(3))
    F, n = gadget_table(a, h, o, 3)
    d = dist_unate(F, n)
    assert d == C * (1 << (n - a - 1)), (d, C)
    seen_c.add(int(C))
print("conflict counts covered", sorted(seen_c), "exact distance = C*2^(n-a-1) points: OK")
