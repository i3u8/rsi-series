"""Matrix-query count T per start vertex for several eps. Lemma 5.1 of proof.md gives E[T] = O~(n)
per start, with no 1/eps factor: only n of the n + s slots of a V2 vertex cost a matrix query.
Run: python -I per_start_T.py   (1 core, < 1 min)"""
import math, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from matching_test import HOracle, rand_graph
rng = random.Random(5)
for n in (40, 80):
    A = rand_graph(n, 2 * n, rng)
    for eps in (0.5, 0.2, 0.1, 0.05, 0.02):
        s = int(10 * n / eps); T = G = 0; R = 200
        for t in range(R):
            O = HOracle(A, s, seed=31 * t + n); O.VO((1, rng.randrange(n))); T += O.T; G += O.G
        assert T / R <= 4 * n * math.log2(n), (n, eps, T / R)         # E[T] = O~(n)
        print(f"n={n} eps={eps:5.2f} s={s:6d} meanT={T/R:7.1f} T/n={T/R/n:5.2f} T/(n/eps)={T/R/(n/eps):6.3f} meanG={G/R:5.2f}")
