"""Random test instances (strongly connected to the sink, random transit times and capacities) and a
volume-growth measure, used by check_fluid.py and check_bounded_lt.py."""

import os, sys, random
os.environ["OMP_NUM_THREADS"] = "1"
from fractions import Fraction as F
import networkx as nx
from ide_sim import Sim


def rand_inst(rng, n, dag=True, maxtau=3, maxnu=3, p=0.5):
    nodes = list(range(n))  # 0 = s, n-1 = t
    edges = []
    for a in range(n - 1):
        for b in range(1, n):
            if a == b or (dag and a > b):
                continue
            if rng.random() < p:
                edges.append((a, b, rng.randint(1, maxtau), rng.randint(1, maxnu)))
    G = nx.DiGraph()
    for a, b, tau, nu in edges:
        G.add_edge(a, b, capacity=nu)
    if 0 not in G or n - 1 not in G or not nx.has_path(G, 0, n - 1):
        return None
    # keep only nodes on s-t paths
    keep = nx.descendants(G, 0) & nx.ancestors(G, n - 1) | {0, n - 1}
    edges = [e for e in edges if e[0] in keep and e[1] in keep]
    G = G.subgraph(keep)
    mc = nx.maximum_flow_value(G, 0, n - 1)
    return edges, mc


def growth(edges, u, T=240, tiebreak="first", max_phases=4000):
    S = Sim(edges, max(max(e[0], e[1]) for e in edges), {0: u}, tiebreak)
    marks = [F(T) * k / 4 for k in range(1, 5)]
    vols, mq, phases = [], [], 0
    for m in marks:
        k0 = len(S.log)
        phases += S.run(m, max_phases - phases)
        if S.theta < m:
            return None
        vols.append(S.volume())
        mq.append(max(max(q) for _, q, _ in S.log[k0:]))
    return vols, mq
