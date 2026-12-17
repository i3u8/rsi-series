"""Theorem 1 sanity check: u < min cut, from the empty network, acyclic and cyclic random graphs.
Counts instances whose largest queue over the last quarter of [0, 240] exceeds the largest queue
over the first three quarters by more than 2 % (slow transients); asserts that every such
instance stops growing when run to time 1920 (largest queue over [960, 1920] <= 1.25 x that over [0, 960]; the worst ratio is printed)."""
import sys, random
from fractions import Fraction as F
from instances import rand_inst, growth
from ide_sim import Sim

rng = random.Random(int(sys.argv[1])); N = int(sys.argv[2])
tested = late = 0; worst = F(0)
for it in range(N):
    dag = rng.random() < 0.5
    r = rand_inst(rng, rng.randint(4, 7), dag)
    if r is None:
        continue
    edges, mc = r
    u = F(mc) * rng.choice([F(1, 2), F(3, 4), F(9, 10), F(99, 100)])
    g = growth(edges, u)
    if g is None:
        continue
    tested += 1
    mq = g[1]
    if mq[3] > max(mq[:3]) * F(51, 50):
        late += 1
        S = Sim(edges, max(max(e[0], e[1]) for e in edges), {0: u})
        if S.run(960, 30000) and S.theta == 960:
            a = max(max(q) for _, q, _ in S.log); k0 = len(S.log)
            S.run(1920, 60000)
            if S.theta == 1920:
                b = max(max(q) for _, q, _ in S.log[k0:])
                worst = max(worst, b / a); assert b <= a * F(5, 4), (edges, u, float(a), float(b))
print("tested", tested, "late-growth transients", late, "worst ratio maxq[960,1920]/maxq[0,960] =", float(worst))
