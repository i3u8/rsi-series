"""Theorems 6 and 7 (README, Hamiltonian motifs): exact output distribution of the two samplers of [12]
(low copies and mixed copies), followed step by step, with an idealized degree structure that returns every vertex v
with d(v) > gamma with probability exactly d(v)/(2 mbar). All probabilities are exact fractions (mbar is a perfect
square, so the steps with probability 1/sqrt(mbar) are exact). Asserts, for every copy f of F:
  low copies   (all degrees <= gamma): Pr[f] = 1/(n gamma^(k-1) kappa_F)
  mixed copies (some degree > gamma):  Pr[f] = 1/(2^(2k-1) mbar^(k/2) kappa_F)
and Pr = 0 for every other output, for several gamma <= sqrt(mbar), including gamma above n_F^(1/k).
These are the per-copy probabilities that the quantum algorithms amplify. Not tested here: the sampled degree
structure of [12] (its (1 +- eps) bias), amplitude estimation and amplification, and the search over guesses.
Run: nice -n 15 perl -e 'alarm 600; exec @ARGV' python -I sim/hm_samplers.py
"""
import itertools, math, random
from fractions import Fraction as Fr


def copies(F, k, adj):
    """All copies of F (k vertices, edge list on 0..k-1) as frozensets of edges (subgraphs, not induced)."""
    n = len(adj); out = set()
    for S in itertools.combinations(range(n), k):
        for p in itertools.permutations(S):
            es = frozenset(frozenset((p[a], p[b])) for a, b in F)
            if all(b in adj[a] for a, b in (tuple(e) for e in es)):
                out.add(es)
    return out


def ham_cycles(es):
    """Hamiltonian cycles of the subgraph es, each as a frozenset of edges."""
    vs = sorted(set().union(*es)); k = len(vs); out = set()
    for p in itertools.permutations(vs[1:]):
        cyc = (vs[0],) + p
        ce = frozenset(frozenset((cyc[i], cyc[(i + 1) % k])) for i in range(k))
        if ce <= es: out.add(ce)
    return out


def compositions(k):
    for cuts in itertools.product([0, 1], repeat=k - 1):
        x, c = [], 1
        for b in cuts:
            if b: x.append(c); c = 1
            else: c += 1
        x.append(c); yield tuple(x)


def nu_cycle(ce, deg, gamma, sm):
    """nu(c): number of (start, direction, composition) that give a path cover of c (Definition 3.5 of [1])."""
    vs = sorted(set().union(*ce)); k = len(vs)
    nb = {v: [u for e in ce if v in e for u in e if u != v] for v in vs}
    tot = 0
    for s in vs:
        for first in nb[s]:
            order = [s, first]
            while len(order) < k:
                order.append([u for u in nb[order[-1]] if u != order[-2]][0])
            for x in compositions(k):
                i, ok = 0, True
                for xq in x:
                    path = order[i:i + xq]; i += xq
                    if deg[path[0]] <= gamma or (xq == 1 and deg[path[0]] <= sm): ok = False; break
                    if any(deg[u] > sm for u in path[1:]): ok = False; break
                if ok: tot += 1
    return tot


def run(n, edges, F, k, gamma, sm):
    adj = [set() for _ in range(n)]
    for a, b in edges: adj[a].add(b); adj[b].add(a)
    deg = [len(a) for a in adj]; nbrs = [sorted(a) for a in adj]
    mbar = sm * sm
    assert 2 * len(edges) <= mbar and gamma <= sm
    cps = copies(F, k, adj)
    Kk = [set(range(k)) - {i} for i in range(k)]
    c0 = frozenset(frozenset((i, (i + 1) % k)) for i in range(k))
    kappa = sum(1 for f in copies(F, k, Kk) if c0 <= f)            # kappa_F: copies in K_k containing one fixed cycle
    hF = len(ham_cycles(next(iter(copies(F, k, Kk)))))              # h_F: Hamiltonian cycles of one copy
    nu = {f: sum(nu_cycle(c, deg, gamma, sm) for c in ham_cycles(f)) for f in cps}

    def finish(seq, pr, out):
        """seq: vertex sequence around the sampled cycle; apply steps 4-5 (select copy, return w.p. 1/nu or 1/(2k h))."""
        k_ = len(seq)
        ce = frozenset(frozenset((seq[i], seq[(i + 1) % k_])) for i in range(k_))
        sub = set(seq)
        cand = [f for f in cps if set().union(*f) == sub and ce <= f]
        for f in cand:
            q = out.get(f, Fr(0))
            out[f] = q + pr / kappa * pr_ret(f)

    # low sampler
    low = {}
    def pr_ret_low(f): return Fr(1, hF * 2 * k)
    pr_ret = pr_ret_low
    for v1 in range(n):
        if deg[v1] > gamma: continue
        stack = [((v1,), Fr(1, n))]
        while stack:
            seq, pr = stack.pop()
            if len(seq) == k:
                if len(set(seq)) == k and seq[0] in adj[seq[-1]]: finish(seq, pr, low)
                continue
            for u in nbrs[seq[-1]]:                       # index j in [gamma], j <= d: each neighbour 1/gamma
                if deg[u] > gamma: continue
                stack.append((seq + (u,), pr / gamma))
    # mixed sampler
    mixed = {}
    pr_ret = lambda f: Fr(1, nu[f])
    ncomp = 2 ** (k - 1)
    for x in compositions(k):
        partial = [((), Fr(1, ncomp))]
        for xq in x:
            new = []
            for seq, pr in partial:
                for v in range(n):
                    if deg[v] <= gamma: continue
                    p = pr * Fr(deg[v], 2 * mbar)
                    if xq == 1:
                        if deg[v] <= sm: continue
                        new.append((seq + (v,), p * Fr(sm, deg[v])))
                        continue
                    paths = [((v,), p)]
                    for y in range(1, xq):
                        nxt = []
                        for pth, pp in paths:
                            w = pth[-1]
                            step = Fr(1, deg[w]) if y == 1 else Fr(1, sm)
                            for u in nbrs[w]:
                                if deg[u] > sm: continue
                                nxt.append((pth + (u,), pp * step / 2))
                        paths = nxt
                    new += [(seq + pth, pp) for pth, pp in paths]
            partial = new
        bounds = list(itertools.accumulate(x))
        for seq, pr in partial:
            if len(set(seq)) != k: continue
            if all(seq[(b) % k] in adj[seq[b - 1]] for b in bounds):   # last of path q adjacent to first of q+1
                finish(seq, pr, mixed)
    want_low = Fr(1, n * gamma ** (k - 1) * kappa)
    want_mix = Fr(1, 2 ** (2 * k - 1) * sm ** k * kappa)
    nl = nm = 0
    for f in cps:
        isl = all(deg[v] <= gamma for v in set().union(*f))
        assert low.get(f, 0) == (want_low if isl else 0), ("low", f, low.get(f))
        assert mixed.get(f, 0) == (0 if isl else want_mix), ("mixed", f, mixed.get(f), want_mix, nu[f])
        nl += isl; nm += not isl
    assert set(low) <= cps and set(mixed) <= cps
    return len(cps), nl, nm, kappa, hF


def graph(rng, n, p, hubs, sparse=0):
    """Random dense part on n - sparse vertices with hubs, plus a sparse part on the last `sparse` vertices
    (a cycle with one chord and one edge to the dense part), so that low copies occur."""
    d = n - sparse
    E = {(a, b) for a in range(d) for b in range(a + 1, d) if rng.random() < p}
    if sparse:
        cyc = list(range(d, n))
        E |= {(min(cyc[i], cyc[(i + 1) % sparse]), max(cyc[i], cyc[(i + 1) % sparse])) for i in range(sparse)}
        E |= {(cyc[0], cyc[2]), (d - 1, cyc[1])}
    for h in hubs:
        E |= {(min(h, b), max(h, b)) for b in range(d) if b != h and rng.random() < 0.85}
    return sorted(E)


if __name__ == "__main__":
    rng = random.Random(7)
    motifs = {"C4": ([(0, 1), (1, 2), (2, 3), (3, 0)], 4),
              "C4+chord": ([(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)], 4),
              "K4": ([(a, b) for a in range(4) for b in range(a + 1, 4)], 4),
              "C5": ([(i, (i + 1) % 5) for i in range(5)], 5),
              "C5+chord": ([(i, (i + 1) % 5) for i in range(5)] + [(0, 2)], 5),
              "C3": ([(0, 1), (1, 2), (2, 0)], 3)}
    runs = tot_low = tot_mixed = 0
    for name, (F, k) in motifs.items():
        for trial in range(4 if k < 5 else 2):
            n = (8 if k < 5 else 7) + (k if trial < 2 else 0)
            E = graph(rng, n, 0.35, [0] if trial % 2 else [0, 1], sparse=k if trial < 2 else 0)
            m = 2 * len(E)
            sm = math.isqrt(m - 1) + 1
            for gamma in sorted({2, 3, max(2, sm // 2)}):
                if gamma > sm: continue
                tot, nl, nm, kap, h = run(n, E, F, k, gamma, sm)
                runs += 1; tot_low += nl; tot_mixed += nm
                print(f"{name:9s} n={n} m={m:3d} sqrt(mbar)={sm} gamma={gamma}: copies {tot:4d} (low {nl}, mixed {nm}), "
                      f"kappa={kap}, h={h}")
    assert tot_low > 0 and tot_mixed > 0
    print(f"{runs} runs, {tot_low} low and {tot_mixed} mixed copies; every copy has exactly the stated probability")
    print("all hm_samplers checks passed")
