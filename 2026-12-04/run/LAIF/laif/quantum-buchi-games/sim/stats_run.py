"""Statistics: iterations and fallbacks of the threshold-s algorithm; maintenance cost scaling."""
import math, random, sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from games_sim import rand_game, buchi_quantum, buchi_classical
rng = random.Random(7)
mi = mf = 0
for t in range(400):
    n = rng.randrange(6, 41); own, B, adj = rand_game(n, rng)
    W = buchi_classical(n, adj, own, B)
    for s in (1, 3):
        Wq, fb, it, mc = buchi_quantum(n, adj, own, B, s, rng); assert Wq == W
        mi = max(mi, it); mf = max(mf, fb)
print("max iterations", mi, "max fallbacks", mf)
for n in (40, 80, 160):
    for s in (2, 8, 32):
        own, B, adj = rand_game(n, random.Random(n * 100 + s))
        _, fb, it, mc = buchi_quantum(n, adj, own, B, s, rng)
        print(n, s, "iters", it, "fallbacks", fb, "maint/(n^1.5 sqrt(s+1)) = %.2f" % (mc / (n ** 1.5 * math.sqrt(s + 1))))
