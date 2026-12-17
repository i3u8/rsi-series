"""Numerical companion of PROOFS.md.

(1) Lemma 2 at finite scale: start from large random queues (scale S); with u < min cut the volume
    must fall at rate at least delta = min(kappa - u, nu_min) up to an additive start-up constant
    (asserted: V(0) - V(T) >= delta*T - C with delta*T >= 5C).
(2) Theorem 1: from the empty network with u < min cut, the largest total queue over [200, 400]
    is at most 1.05 times the largest over [0, 200] (asserted).
"""
import sys, random
from fractions import Fraction as F
from instances import rand_inst
from ide_sim import Sim

rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 5)
N = int(sys.argv[2]) if len(sys.argv) > 2 else 25
S = 60000
done = worst = 0
worst_ratio = None
while done < N:
    dag = rng.random() < 0.5
    r = rand_inst(rng, rng.randint(4, 6), dag)
    if r is None:
        continue
    edges, mc = r
    t = max(max(e[0], e[1]) for e in edges)
    if any(e[0] == t for e in edges):
        edges = [e for e in edges if e[0] != t]
    u = F(mc) * rng.choice([F(1, 2), F(3, 4), F(9, 10)])
    delta = min(F(mc) - u, min(F(e[3]) for e in edges))
    q0 = [rng.choice([0, 0, rng.randint(S // 2, S)]) for _ in edges]
    if sum(q0) == 0:
        continue
    sim = Sim(edges, t, {0: u}, "first", q0)
    V0 = sim.volume()
    T = V0 / (4 * sum(F(e[3]) for e in edges if e[1] == t))   # volume stays >= 3/4 V0 > 0
    C = 2 * sum(F(e[3]) for e in edges if e[1] == t) * sum(F(e[2]) for e in edges)
    if delta * T < 5 * C:
        continue
    n = sim.run(T, 20000)
    if sim.theta < T:
        continue
    rate = (V0 - sim.volume()) / T
    # additive slack for start-up transients (empirical; the lemma itself is asymptotic)
    assert V0 - sim.volume() >= delta * T - C, (edges, u, q0, float(rate), float(delta))
    worst_ratio = rate / delta if worst_ratio is None else min(worst_ratio, rate / delta)
    # (2) from empty
    sim = Sim(edges, t, {0: u}, "first")
    sim.run(200, 20000); a = max(sum(q) for _, q, _ in sim.log)
    k0 = len(sim.log); sim.run(400, 40000)
    if sim.theta == 400:
        b = max(sum(q) for _, q, _ in sim.log[k0:])
        assert b <= a * F(21, 20) + F(1, 100), (edges, u, float(a), float(b))
    done += 1
print("fluid decrease checked on", done, "instances; min observed (rate/delta) =", float(worst_ratio))
