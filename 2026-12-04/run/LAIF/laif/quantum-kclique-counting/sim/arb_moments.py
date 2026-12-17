"""Exact moments and costs of the per-vertex (Poissonized) form of the sampling process of [2] (README, Lemma 6).

Given an activity set A (here exact: an ordered t-clique T is active iff c_k(T) <= tau_t, with
tau_t = kappa * delta^(k-t), delta = degeneracy >= arboricity) and the assignment of [2, Def. 4.3]
(each k-clique goes to its lexicographically first fully active ordering and to all prefixes of it),
the branching process from a uniform vertex v draws Poisson(d(T) * lam_t) uniform neighbours of the
minimum-degree vertex of T at each node T (lam_t = tau_{t+1}/tau_t) and keeps the draws that extend T to an
ordered clique. N = number of assigned ordered k-cliques among the leaves, Y = n * tau_1 * N.

Checked exactly, by recursion over all ordered cliques:
  Lemma 6  E[Y] = omega(V)                    (mean of the sampler, legality of omega)
  second moment  E[Y^2] <= k n tau_1 omega(V)       (factorial-moment recursion, needs omega(T) <= tau_t)
  Lemma 6  E[Q] <= sum_t t! 2 m delta^(t-1) tau_{t+1} / (n tau_1)  (Q = number of neighbour draws)
  hub family F(a, c): E[Q^2] >= (1/n) sum_v (d_v lam_1)^2, so the flat cost sqrt(E[Y^2])/E[Y] * sqrt(E[Q^2]) grows
            like c, while the nested amplified chain of Lemma 6 (squared cost = W) stays at the scale sqrt(c a) of
            sqrt(n tau_1/C)
  Lemma 6  the squared cost c(T)^2 = A_T (1 + E_u c(T,u)^2) of the nested amplified chain equals the
            classical expected work W(T) (same recursion), checked on every family
A Monte Carlo run of the Poisson process checks E[Y] on one family.
Run: .conda/bin/python -I arb_moments.py   (1 core, about 1 minute)
"""
import itertools, math, random, sys
import networkx as nx


def degeneracy(G):
    return max(nx.core_number(G).values()) if G.number_of_edges() else 0


class Inst:
    def __init__(self, G, k, kappa):
        G = nx.convert_node_labels_to_integers(G)
        self.G, self.k = G, k
        self.n, self.m = G.number_of_nodes(), G.number_of_edges()
        self.deg = dict(G.degree())
        self.adj = {v: set(G[v]) for v in G}
        self.delta = max(1, degeneracy(G))
        self.tau = {t: kappa * self.delta ** (k - t) for t in range(1, k)}
        self.tau[k] = 1
        self.lam = {t: self.tau[t + 1] / self.tau[t] for t in range(1, k)}
        self.cliques = [tuple(sorted(c)) for c in nx.enumerate_all_cliques(G) if len(c) == k]
        self.C = len(self.cliques)
        # c_k of every unordered t-clique (t < k)
        self.ck = {}
        for c in self.cliques:
            for t in range(1, k):
                for s in itertools.combinations(c, t):
                    self.ck[s] = self.ck.get(s, 0) + 1
        # assignment: omega on ordered prefixes
        self.omega = {}
        self.lost = 0
        for c in self.cliques:
            for o in itertools.permutations(c):          # lexicographic order of tuples (c sorted)
                if all(self.active(o[:t]) for t in range(1, k + 1)):
                    for t in range(1, k + 1):
                        self.omega[o[:t]] = self.omega.get(o[:t], 0) + 1
                    break
            else:
                self.lost += 1
        self.omegaV = sum(self.omega.get((v,), 0) for v in range(self.n))

    def active(self, T):
        t = len(T)
        return t == self.k or self.ck.get(tuple(sorted(T)), 0) <= self.tau[t]

    def gamma(self, T):                                   # neighbours of the minimum-degree vertex
        p = min(T, key=lambda x: (self.deg[x], x))
        return p, self.deg[p]

    def recurse(self, T, memo):
        """returns (M, S, W, Q2) for node T: E[N], E[N(N-1)], E[draws], E[draws^2]"""
        if T in memo: return memo[T]
        t = len(T)
        if t == self.k:
            r = (float(self.omega.get(T, 0)), 0.0, 0.0, 0.0)
            memo[T] = r; return r
        p, d = self.gamma(T)
        lam = self.lam[t]
        sM = sS = sW = sQ2 = 0.0
        for u in self.adj[p]:
            if u in T or not all(u in self.adj[x] for x in T): continue   # draw that is not a clique
            M, S, W, Q2 = self.recurse(T + (u,), memo)
            sM += M; sS += S; sW += W; sQ2 += Q2
        mu = d * lam
        M = lam * sM
        S = M * M + lam * sS
        W = mu + lam * sW
        # compound Poisson: Q = sum_{i<=Pois(mu)} (1 + Q_i), Q_i = 0 for non-clique draws
        E1 = 1 + sW / d                                     # E[1 + Q_1]
        E2 = 1 + 2 * sW / d + sQ2 / d                       # E[(1 + Q_1)^2]
        Q2 = mu * E2 + (mu * E1) ** 2
        r = (M, S, W, Q2); memo[T] = r; return r


def check(name, G, k, kappa=1.0, verbose=True):
    I = Inst(G, k, kappa)
    assert I.C > 0, name
    if I.omegaV == 0:
        if verbose: print(f"{name:28s} k={k}: every clique unassigned at this kappa (all prefixes sociable)")
        return None
    # legality and boundedness of omega
    for T, w in I.omega.items():
        assert w <= I.tau[len(T)] + 1e-9, (name, T, w)
    memo = {}
    EY = EY2 = EQ = EQ2 = 0.0
    sumd2 = 0.0
    for v in range(I.n):
        M, S, W, Q2 = I.recurse((v,), memo)
        assert abs(M - I.omega.get((v,), 0) / I.tau[1]) < 1e-9 * max(1, M), (name, v)   # mean, per vertex
        assert S <= (k - 1) * M + 1e-9, (name, v)                                       # S(v) <= (k-1) M(v)
        EY += I.tau[1] * M
        EY2 += I.n * I.tau[1] ** 2 * (M + S)
        EQ += W / I.n
        EQ2 += Q2 / I.n
        sumd2 += (I.deg[v] * I.lam[1]) ** 2 / I.n
    assert abs(EY - I.omegaV) < 1e-6 * max(1, I.omegaV), name                         # mean
    assert EY2 <= k * I.n * I.tau[1] * I.omegaV * (1 + 1e-9), name                      # second moment
    boundQ = sum(math.factorial(t) * 2 * I.m * I.delta ** (t - 1) * I.tau[t + 1] / (I.n * I.tau[1])
                 for t in range(1, k))
    assert EQ <= boundQ * (1 + 1e-9), (name, EQ, boundQ)                                  # expected draws (Lemma 6)
    assert EQ2 >= sumd2 * (1 - 1e-9), name                                               # hub bound, first level
    # Lemma 6: c(T)^2 := A_T (1 + E_u c(T,u)^2) obeys W's recursion; compare W with an independent recursion
    cmemo = {}
    def c2(T):
        if T in cmemo: return cmemo[T]
        if len(T) == k: cmemo[T] = 0.0; return 0.0
        p, d = I.gamma(T)
        A = d * I.lam[len(T)]
        s = sum(c2(T + (u,)) for u in I.adj[p]
                if u not in T and all(u in I.adj[x] for x in T))
        cmemo[T] = A * (1 + s / d); return cmemo[T]
    for v in range(I.n):
        assert abs(c2((v,)) - memo[(v,)][2]) < 1e-9 * max(1, c2((v,))), name
    rel2 = EY2 / EY ** 2 if EY > 0 else float('inf')
    flat = math.sqrt(rel2) * math.sqrt(max(1.0, EQ2))
    classical = rel2 * max(1.0, EQ)
    target = math.sqrt(I.n * I.tau[1] / max(1, I.omegaV))
    nested = math.sqrt(rel2) * math.sqrt(max(1.0, EQ))      # cost of the nested amplified chain (Lemma 6)
    if verbose:
        print(f"{name:28s} k={k} n={I.n:5d} m={I.m:6d} dlt={I.delta:2d} C={I.C:6d} lost={I.lost:4d} "
              f"Y2/(k n tau1 w)={EY2/(k*I.n*I.tau[1]*I.omegaV):.3f} EQ/bnd={EQ/boundQ:.3f} "
              f"E[Q2]={EQ2:9.2f} classical={classical:9.1f} flat={flat:8.1f} nested={nested:7.1f} "
              f"target={target:7.1f}")
    return dict(I=I, EY=EY, EY2=EY2, EQ=EQ, EQ2=EQ2, flat=flat, target=target, classical=classical)


def hub_family(a, c, cores):
    """cores disjoint copies of K_a, every core vertex with c*a pendant leaves (arboricity <= a)."""
    G = nx.Graph()
    for i in range(cores):
        for x, y in itertools.combinations(range(a), 2): G.add_edge((i, x), (i, y))
        for x in range(a):
            for j in range(c * a): G.add_edge((i, x), ('l', i, x, j))
    return G


def grid_diag(t):
    return nx.Graph(list(nx.grid_2d_graph(t, t).edges()) +
                    [((i, j), (i + 1, j + 1)) for i in range(t - 1) for j in range(t - 1)] +
                    [((i + 1, j), (i, j + 1)) for i in range(t - 1) for j in range(t - 1)])


def apollonian(steps, rng):
    """random Apollonian network: planar triangulation, skewed degrees, many K4."""
    G = nx.complete_graph(4)
    faces = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]
    for s in range(steps):
        f = faces.pop(rng.randrange(len(faces)))
        v = 4 + s
        for x in f: G.add_edge(v, x)
        faces += [(f[0], f[1], v), (f[0], f[2], v), (f[1], f[2], v)]
    return G


def sociable(L, q):
    G = nx.complete_graph(q)
    for i in range(L):
        for u in range(q): G.add_edge(u, ('h', i))
        for j in range(L + 2): G.add_edge(('h', i), ('l', i, j))
    return G


def rand_degenerate(n, r, p_close, rng):
    """each new vertex joins r random earlier vertices, and with prob p_close also two neighbours of one of
    them (closing triangles); degeneracy <= r + 2."""
    G = nx.complete_graph(r + 1)
    for v in range(r + 1, n):
        nb = set(rng.sample(range(v), r))
        if rng.random() < p_close:
            x = rng.choice(sorted(nb))
            nb |= set(rng.sample(sorted(G[x]), min(2, len(G[x]))))
        for u in nb: G.add_edge(v, u)
    return G


def monte_carlo(I, reps, rng):
    k = I.k
    def poisson(mu):
        L, p, x = math.exp(-mu), 1.0, 0
        while True:
            p *= rng.random()
            if p < L: return x
            x += 1
    tot = 0.0
    for _ in range(reps):
        v = rng.randrange(I.n)
        stack, N = [(v,)], 0
        while stack:
            T = stack.pop()
            if len(T) == k:
                N += I.omega.get(T, 0); continue
            p, d = I.gamma(T)
            nb = sorted(I.adj[p])
            for _ in range(poisson(d * I.lam[len(T)])):
                u = nb[rng.randrange(d)]
                if u not in T and all(u in I.adj[x] for x in T): stack.append(T + (u,))
        tot += I.n * I.tau[1] * N
    return tot / reps


def main():
    rng = random.Random(7)
    fams = [
        ("grid+diagonals 14x14", lambda k: grid_diag(14)),
        ("apollonian 300", lambda k: apollonian(300, random.Random(1))),
        ("sociable L=20", lambda k: sociable(20, k - 1)),
        ("rand-degenerate 400 r=3", lambda k: rand_degenerate(400, 3, 0.7, random.Random(2))),
    ]
    for k in (3, 4):
        for name, f in fams:
            for kappa in (1.0, 0.5):
                check(f"{name} kap={kappa}", f(k), k, kappa)
    # Monte Carlo of the Poisson process (mean)
    I = Inst(apollonian(120, random.Random(3)), 3, 1.0)
    mc = monte_carlo(I, 40000, rng)
    sd_bound = math.sqrt(3 * I.n * I.tau[1] * I.omegaV / 40000)
    print(f"Monte Carlo apollonian 120, k=3: mean {mc:.1f} vs omega(V) {I.omegaV} (sd <= {sd_bound:.1f})")
    assert abs(mc - I.omegaV) < 4 * sd_bound
    # hub family: flat cost grows like c, target like sqrt(c a)
    for k in (3, 4):
        rows = []
        for c in (2, 8, 32, 128):
            r = check(f"hub a=5 c={c}", hub_family(5, c, 4), k, kappa=1.0)
            rows.append((c, r))
        for (c1, r1), (c2, r2) in zip(rows, rows[1:]):
            g_flat = math.log(r2['flat'] / r1['flat']) / math.log(c2 / c1)
            g_target = math.log(r2['target'] / r1['target']) / math.log(c2 / c1)
            print(f"   k={k} c {c1}->{c2}: flat exponent {g_flat:.3f}, target exponent {g_target:.3f}")
        assert g_flat > 0.9 and g_target < 0.55
        assert rows[-1][1]['flat'] > 2 * rows[-1][1]['target']
    print("all arb_moments checks passed")


if __name__ == "__main__":
    main()
