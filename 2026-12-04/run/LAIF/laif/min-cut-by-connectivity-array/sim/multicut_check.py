"""Theorem 5 check: on the 2-out quotient Q with T+1 capped-scan forests H, every feasible partition g of the parts
with cost_H(g) <= T has cost_Q(g) = cost_H(g), and min_H = min_Q whenever min_Q <= T. Brute force over partitions.
usage: multicut_check.py trials seed"""
import sys, random, itertools
import networkx as nx
from dense_cut import planted
from quotient_scan import parts_by_sampling, capped_scan

def set_partitions(items):
    if not items: yield []; return
    first, rest = items[0], items[1:]
    for p in set_partitions(rest):
        for i in range(len(p)): yield p[:i] + [[first] + p[i]] + p[i + 1:]
        yield [[first]] + p

def cost(edges, lab): return sum(1 for a, b in edges if lab[a] != lab[b])

if __name__ == "__main__":
    trials, seed = int(sys.argv[1]), int(sys.argv[2]); rng = random.Random(seed); done = 0; hits = 0
    while done < trials:
        n = rng.choice([60, 90]); G = planted(rng, n, rng.choice([4, 5, 6]), rng.choice([0.5, 0.7]), rng.randint(1, 3))
        if min(d for _, d in G.degree()) == 0: continue
        comp, t = parts_by_sampling(G, rng, 2)
        if not 3 <= t <= 8: continue
        QE = [(comp[u], comp[v]) for u, v in G.edges() if comp[u] != comp[v]]
        R = [tuple(rng.sample(range(t), 2)) for _ in range(rng.randint(1, 3))]   # demands between parts
        for T in (1, 2, 4, 8):
            F, _ = capped_scan(G, comp, t, T + 1, rng); HE = [e for Fi in F for e in Fi]
            best_H = best_Q = None
            for P in set_partitions(list(range(t))):
                lab = {x: i for i, B in enumerate(P) for x in B}
                if any(lab[a] == lab[b] for a, b in R): continue
                cH, cQ = cost(HE, lab), cost(QE, lab)
                assert cH <= cQ
                if cH <= T: assert cQ == cH, (T, cH, cQ)          # certificate: cheap H-partitions are exact
                best_H = cH if best_H is None else min(best_H, cH); best_Q = cQ if best_Q is None else min(best_Q, cQ)
            if best_Q <= T: assert best_H == best_Q; hits += 1
            else: assert best_H > T
        done += 1
    print("Theorem 5 checks passed:", done, "instances; stages with optimum <= T:", hits)
