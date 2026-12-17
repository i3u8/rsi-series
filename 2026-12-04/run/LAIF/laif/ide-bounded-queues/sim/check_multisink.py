"""Proposition 8 (PROOFS.md, Section 12): several sinks, one bottleneck layer. Layers S -> A -> B -> T, access edges
S -> A and egress edges B -> T with capacity 1000 (ample), bottleneck edges A -> B with capacities 1 to 3; two to four
commodities (s_i in S, t_i in T) at 0.8 of the largest concurrent flow. Discrete-time approximation of IDE
(step dt, FIFO point queues, labels recomputed every step, ties split evenly), so the asserts allow O(dt) and
O(transit) slack. Asserts:
 (a) from large random initial queues (total 2000) the potential Psi = sum_e q_e^2/(2 nu_e) never rises by more than
     the transit slack between samples, and the queues drain within 1.3 times the fluid drain bound
     sqrt(Psi_0) / (eps sqrt(nu_min / 2)) of the proof (eps = 0.2) plus 500;
 (b) from the empty network the largest volume on [T/2, T] is at most 5% above that on [0, T/2].
Usage: check_multisink.py seed N"""
import sys, random
from collections import deque
import heapq
import numpy as np
import networkx as nx
from scipy.optimize import linprog


def labels(n, E, c, t):
    d = [float("inf")] * n; d[t] = 0.0
    rin = [[] for _ in range(n)]
    for k, (v, w, _, _) in enumerate(E): rin[w].append(k)
    h = [(0.0, t)]
    while h:
        dv, w = heapq.heappop(h)
        if dv > d[w]: continue
        for k in rin[w]:
            v = E[k][0]
            if dv + c[k] < d[v] - 1e-12:
                d[v] = dv + c[k]; heapq.heappush(h, (d[v], v))
    return d


def max_concurrent(n, E, comms):
    """largest lam such that lam * demands is routable (edge-flow LP)"""
    m, K = len(E), len(comms)
    nv = K * m + 1  # x[i,e], lam
    A_eq, b_eq = [], []
    for i, (s, t, r) in enumerate(comms):
        for v in range(n):
            if v == t: continue
            row = np.zeros(nv)
            for k, (a, b, _, _) in enumerate(E):
                if a == v: row[i * m + k] += 1
                if b == v: row[i * m + k] -= 1
            if v == s: row[-1] = -r
            A_eq.append(row); b_eq.append(0)
    A_ub, b_ub = [], []
    for k in range(m):
        row = np.zeros(nv)
        for i in range(K): row[i * m + k] = 1
        A_ub.append(row); b_ub.append(E[k][3])
    cvec = np.zeros(nv); cvec[-1] = -1
    res = linprog(cvec, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=[(0, None)] * nv)
    return res.x[-1] if res.status == 0 else 0.0


def run(n, E, comms, T, dt=0.05, sample=50, q0=None, inflow=None):
    m, K = len(E), len(comms)
    lag = [max(1, int(round(e[2] / dt))) for e in E]
    queue = [deque() for _ in range(m)]
    qlen = [0.0] * m
    pipe = [deque([np.zeros(K)] * lag[k]) for k in range(m)]
    out = [[] for _ in range(n)]
    for k, (v, w, _, _) in enumerate(E): out[v].append(k)
    vol, trace = 0.0, []
    if q0:
        for k, items in q0.items():
            for i, a in items:
                queue[k].append([i, a]); qlen[k] += a; vol += a
    for step in range(int(T / dt)):
        c = [E[k][2] + qlen[k] / E[k][3] for k in range(m)]
        L = [labels(n, E, c, t) for (_, t, _) in comms]
        arrive = np.zeros((n, K))
        for k in range(m):
            arrive[E[k][1]] += pipe[k].popleft()
        for i, (s, t, r) in enumerate(comms):
            rr = r if inflow is None else inflow(i, step * dt)
            arrive[s, i] += rr * dt; vol += rr * dt
        for i, (_, t, _) in enumerate(comms):
            vol -= arrive[t, i]; arrive[t, i] = 0
        for v in range(n):
            for i in range(K):
                a = arrive[v, i]
                if a <= 0: continue
                best = min(c[k] + L[i][E[k][1]] for k in out[v])
                act = [k for k in out[v] if c[k] + L[i][E[k][1]] <= best + 1e-9]
                for k in act:
                    queue[k].append([i, a / len(act)]); qlen[k] += a / len(act)
        for k in range(m):
            cap, sent = E[k][3] * dt, np.zeros(K)
            while cap > 1e-15 and queue[k]:
                co = queue[k][0]; x = min(cap, co[1])
                sent[co[0]] += x; co[1] -= x; cap -= x; qlen[k] -= x
                if co[1] <= 1e-15: queue[k].popleft()
            pipe[k].append(sent)
        if step % sample == 0:
            trace.append((step * dt, vol, list(qlen)))
    return trace


def layered(rng):
    nS, nA, nB, nT = rng.randint(2, 3), rng.randint(2, 4), rng.randint(2, 4), rng.randint(2, 3)
    S = list(range(nS)); A = [nS + k for k in range(nA)]; B = [nS + nA + k for k in range(nB)]; T = [nS + nA + nB + k for k in range(nT)]
    E = []
    for a in A:
        for b in B:
            if rng.random() < 0.6: E.append((a, b, rng.randint(1, 3), rng.choice([1, 2, 3])))
    bott = list(range(len(E)))
    for s in S:
        for a in A:
            if rng.random() < 0.6: E.append((s, a, 1, 1000.0))
    for b in B:
        for t in T:
            if rng.random() < 0.6: E.append((b, t, 1, 1000.0))
    return nS + nA + nB + nT, E, bott, S, T


def instance(rng):
    while True:
        n, E, bott, S, T = layered(rng)
        G = nx.DiGraph([(e[0], e[1]) for e in E]); G.add_nodes_from(range(n))
        pairs = [(s, t) for s in S for t in T if nx.has_path(G, s, t)]
        if len(pairs) < 2:
            continue
        rng.shuffle(pairs)
        comms = [(s, t, rng.uniform(0.5, 2)) for s, t in pairs[:rng.randint(2, 4)]]
        lam = max_concurrent(n, E, comms)
        if lam > 1e-6:
            return n, E, bott, G, [(s, t, r * lam * 0.8) for s, t, r in comms]


if __name__ == "__main__":
    rng = random.Random(int(sys.argv[1])); N = int(sys.argv[2]); V0 = 2000.0
    for it in range(N):
        n, E, bott, G, comms = instance(rng)
        q0 = {}
        for k in bott:
            ok = [i for i, (_, t, _) in enumerate(comms) if nx.has_path(G, E[k][1], t)]
            if ok:
                q0[k] = [(rng.choice(ok), rng.random())]
        tot = sum(a for x in q0.values() for _, a in x)
        q0 = {k: [(i, a * V0 / tot) for i, a in x] for k, x in q0.items()}
        psi0 = sum(sum(a for _, a in x) ** 2 / (2 * E[k][3]) for k, x in q0.items())
        Tdrain = (psi0 ** 0.5) / (0.2 * (min(E[k][3] for k in bott) / 2) ** 0.5)   # fluid drain bound, eps = 0.2
        tr = run(n, E, comms, int(1.3 * Tdrain) + 500, dt=0.1, sample=50, q0=q0)
        psi = [sum(q[k] ** 2 / (2 * E[k][3]) for k in range(len(E))) for _, _, q in tr]
        noise = 50.0 * sum(E[k][3] for k in bott)
        rise = max(psi[j + 1] - psi[j] for j in range(len(psi) - 1))
        assert rise <= noise, (it, rise, noise, psi[0])                                    # (a)
        assert sum(tr[-1][2]) <= 0.02 * V0, (it, sum(tr[-1][2]))
        tr = run(n, E, comms, 2000, dt=0.1, sample=10)
        V = [v for _, v, _ in tr]; half = len(V) // 2
        assert max(V[half:]) <= 1.05 * max(V[:half]) + 1e-9                                # (b)
        print(it, "Psi0 %.0f final queue %.2f, peak volume %.2f / %.2f" % (psi[0], sum(tr[-1][2]), max(V[:half]), max(V[half:])), flush=True)
    print("seed %s: %d instances OK" % (sys.argv[1], N))
