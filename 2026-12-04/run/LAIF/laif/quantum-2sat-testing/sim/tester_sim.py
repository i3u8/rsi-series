"""Classical simulation of the trial of the one-sided 2SAT tester of [1] (2611.16176, Sections 3 and 6),
in the pool form used by the quantum version (Theorem 1 of the README).

What it checks, with asserts:
  1. Weights. The averaged gradient-descent weights w = (1/T) sum_j w(z^j), w_e(z) = min(1, exp(-(z_u+z_v))),
     z^{j+1} = z^j + b(w(z^j))/(2*Delta) ([1], (3)-(9)), computed globally, agree with the same weights computed
     from the radius-(T+1) ball around the clause alone (locality of [1], Theorem 3.2), for small T.
     The relative imbalance ||b(w)||_1 / W(w) decreases with T on an unbalanced instance.
  2. One-sidedness. On satisfiable formulas (planted, with an unbalanced sink part) no trial ever finds
     complementary endpoints from both s and s-bar, for uniform and for the descent weights.
  3. Certificates. Every pair of walks from s with complementary endpoints z, z-bar gives an implication path
     s -> s-bar (first walk, then the second walk reversed and complemented). Each such path is checked arc by
     arc against the input clauses, and the clause set of a full rejection is checked to be unsatisfiable.
  4. Weighted walks on an unbalanced far instance (random unsatisfiable core plus a sink part whose clauses
     (l-bar or y) send forward walks into sink literals y with no out-arcs). Uniform weights let most walks
     end in the sink, where complementary endpoints never occur. The descent weights lower the weight of the
     sink clauses. The script reports, per weight vector, the fraction of seeds from mu_pi whose pools reach
     a complementary pair from both s and s-bar within 20*sqrt(2n) walks per batch, and asserts that the
     descent weights do better than uniform weights on this family.

Scope: T here is a few hundred, far below the T_0 of [1], (41), so item 4 illustrates the role of the weights
and is not a test of the constants of [1]. Walk coins are pseudo-random with fixed seeds.
Literal l in [0, 2n): variable l // 2, negated iff l % 2 == 1, complement l ^ 1.
A clause (a or b) gives the arcs a^1 -> b and b^1 -> a. In the notation of [1] it is the pair e = {a^1, b^1}.
"""
import math, random, statistics, sys
import numpy as np

sys.setrecursionlimit(10000)


# ---------- formulas ----------
def random_core(nc, ratio, rng, planted=None):
    """Random E2SAT clauses on variables 0..nc-1; with planted assignment, only clauses it satisfies."""
    cl = set()
    while len(cl) < int(ratio * nc):
        x, y = rng.sample(range(nc), 2)
        a, b = 2 * x + rng.randrange(2), 2 * y + rng.randrange(2)
        if planted is not None and not (lit_true(a, planted) or lit_true(b, planted)):
            continue
        cl.add((min(a, b), max(a, b)))
    return cl


def lit_true(l, t):
    return t[l // 2] != (l % 2)          # t[x] = True means x true


def add_sink(cl, nc, ny, k, cap, rng, planted=None):
    """For each core literal l add k clauses (l^1 or y): arcs l -> y and y^1 -> l^1, y positive sink literal."""
    load = [0] * ny
    for l in range(2 * nc):
        for _ in range(k):
            free = [j for j in rng.sample(range(ny), min(ny, 8)) if load[j] < cap]
            if not free:
                continue
            j = free[0]
            load[j] += 1
            a, b = l ^ 1, 2 * (nc + j)
            cl.add((min(a, b), max(a, b)))
    if planted is not None:
        for j in range(ny):
            planted[nc + j] = True
    return cl


class Formula:
    def __init__(self, n, clauses):
        self.n = n
        self.cl = sorted(clauses)
        self.m = len(self.cl)
        self.inc = [[] for _ in range(n)]            # clause indices per variable
        for i, (a, b) in enumerate(self.cl):
            self.inc[a // 2].append(i)
            self.inc[b // 2].append(i)
        self.Delta = max(len(s) for s in self.inc)
        self.out = [[] for _ in range(2 * n)]        # (clause index, head literal) per tail literal
        for i, (a, b) in enumerate(self.cl):
            self.out[a ^ 1].append((i, b))
            self.out[b ^ 1].append((i, a))


# ---------- weights of [1], Section 3 ----------
def descent_weights(F, T, clause_subset=None):
    """Average of w(z^j), j = 0..T-1, over the clauses of F (all, or the given subset of indices)."""
    idx = range(F.m) if clause_subset is None else clause_subset
    A = np.array([F.cl[i][0] for i in idx]); B = np.array([F.cl[i][1] for i in idx])
    u, v = A ^ 1, B ^ 1                                   # e = {u, v}
    su = np.where(u % 2 == 0, 1.0, -1.0); sv = np.where(v % 2 == 0, 1.0, -1.0)
    z = np.zeros(F.n); acc = np.zeros(len(A)); Delta = F.Delta
    for _ in range(T):
        c = su * z[u // 2] + sv * z[v // 2]
        w = np.minimum(1.0, np.exp(-c))
        acc += w
        bvec = np.zeros(F.n)                              # b_x = d(x) - d(x-bar)
        np.add.at(bvec, u // 2, su * w); np.add.at(bvec, v // 2, sv * w)
        z = z + bvec / (2 * Delta)
    return acc / T


def imbalance(F, w):
    bvec = np.zeros(F.n)
    for i, (a, b) in enumerate(F.cl):
        for l in (a ^ 1, b ^ 1):
            bvec[l // 2] += w[i] if l % 2 == 0 else -w[i]
    return np.abs(bvec).sum() / w.sum()


def local_weight(F, i, T):
    """Weight of clause i from the radius-(T+1) ball of its variables only (Theorem 3.2 of [1])."""
    a, b = F.cl[i]
    dist = {a // 2: 0, b // 2: 0}; frontier = [a // 2, b // 2]
    for r in range(1, T + 2):
        nxt = []
        for x in frontier:
            for j in F.inc[x]:
                for y in (F.cl[j][0] // 2, F.cl[j][1] // 2):
                    if y not in dist:
                        dist[y] = r; nxt.append(y)
        frontier = nxt
    sub = sorted({j for x in dist for j in F.inc[x] if F.cl[j][0] // 2 in dist and F.cl[j][1] // 2 in dist})
    w = descent_weights(F, T, sub)                         # Delta of F is a known parameter
    return w[sub.index(i)]


# ---------- tester trial ----------
def sample_seed(F, w, rng):
    while True:
        x = rng.randrange(F.n); slot = rng.randrange(F.Delta)
        if slot >= len(F.inc[x]):
            continue
        i = F.inc[x][slot]
        if rng.random() < w[i]:
            a, b = F.cl[i]
            lit = a if a // 2 == x else b
            return lit ^ 1


def walk(F, w, s, eta, rng):
    """Lazy forward walk with stopping probability eta before each step; returns (endpoint, path)."""
    l, path = s, []
    while rng.random() >= eta:
        if rng.random() < 0.5 or not F.out[l]:
            continue
        opts = F.out[l]
        tot = sum(w[i] for i, _ in opts)
        r = rng.random() * tot
        for i, h in opts:
            r -= w[i]
            if r <= 0:
                break
        path.append((l, h, i)); l = h
    return l, path


def check_path(F, path, start, end):
    cur = start
    for (t, h, i) in path:
        a, b = F.cl[i]
        assert t == cur and ((t == a ^ 1 and h == b) or (t == b ^ 1 and h == a)), "bad arc"
        cur = h
    assert cur == end


def reverse_complement(path):
    return [(h ^ 1, t ^ 1, i) for (t, h, i) in reversed(path)]


def pool_until_pair(F, w, s, eta, rng, mmax):
    """Two batches from s, grown together; stop at the first walk pair with complementary endpoints."""
    ends = {}
    for m in range(1, mmax + 1):
        for _ in range(2):
            e, p = walk(F, w, s, eta, rng)
            if (e ^ 1) in ends:
                p2 = ends[e ^ 1]
                cert = p + reverse_complement(p2)          # s -> e -> ... -> s-bar
                check_path(F, cert, s, s ^ 1)
                return m, cert
            ends.setdefault(e, p)
    return None, None


def unsat(F, clause_ids):
    """2SAT check by SCCs of the implication graph of the given clauses (Kosaraju, iterative)."""
    arcs = {}
    for i in clause_ids:
        a, b = F.cl[i]
        arcs.setdefault(a ^ 1, []).append(b); arcs.setdefault(b ^ 1, []).append(a)
    nodes = set(arcs) | {h for hs in arcs.values() for h in hs}
    nodes |= {l ^ 1 for l in nodes}
    rev = {}
    for t, hs in arcs.items():
        for h in hs:
            rev.setdefault(h, []).append(t)
    order, seen = [], set()
    for s0 in nodes:
        if s0 in seen:
            continue
        stack = [(s0, iter(arcs.get(s0, [])))]; seen.add(s0)
        while stack:
            v, it = stack[-1]
            nx = next(it, None)
            if nx is None:
                order.append(v); stack.pop()
            elif nx not in seen:
                seen.add(nx); stack.append((nx, iter(arcs.get(nx, []))))
    comp = {}
    for s0 in reversed(order):
        if s0 in comp:
            continue
        stack = [s0]; comp[s0] = s0
        while stack:
            v = stack.pop()
            for t in rev.get(v, []):
                if t not in comp:
                    comp[t] = s0; stack.append(t)
    return any(comp[l] == comp[l ^ 1] for l in nodes)


def trials(F, w, eta, seeds, rng, mmax):
    ok, ms = 0, []
    for _ in range(seeds):
        s = sample_seed(F, w, rng)
        m1, c1 = pool_until_pair(F, w, s, eta, rng, mmax)
        m2, c2 = pool_until_pair(F, w, s ^ 1, eta, rng, mmax)
        if m1 and m2:
            ids = {i for (_, _, i) in c1 + c2}
            assert unsat(F, ids), "rejection without an unsatisfiable clause set"
            ok += 1; ms.append(max(m1, m2))
    return ok, ms


def main():
    rng = random.Random(7)
    # 1. locality of the weights
    nc, ny = 300, 150
    cl = add_sink(random_core(nc, 2.0, rng), nc, ny, 1, 4, rng)
    F = Formula(nc + ny, cl)
    for T in (1, 2, 3):
        wg = descent_weights(F, T)
        for i in rng.sample(range(F.m), 25):
            assert abs(local_weight(F, i, T) - wg[i]) < 1e-12, "local and global weights differ"
    imb = [imbalance(F, descent_weights(F, T)) for T in (1, 10, 100, 400)]
    print("relative imbalance for T = 1, 10, 100, 400:", [round(float(x), 4) for x in imb])
    assert imb[-1] < imb[0] / 3, "descent does not reduce the imbalance"

    # 2. satisfiable unbalanced formulas: never a rejection
    for rep in range(3):
        nc, ny = 400, 200
        planted = [rng.random() < 0.5 for _ in range(nc + ny)]
        cl = add_sink(random_core(nc, 3.0, rng, planted), nc, ny, 1, 4, rng, planted)
        F = Formula(nc + ny, cl)
        assert not unsat(F, range(F.m))
        eta = 1 / (2 * math.log(F.n))
        for w in (np.ones(F.m), descent_weights(F, 200)):
            for _ in range(20):
                s = sample_seed(F, w, rng)
                m1, _ = pool_until_pair(F, w, s, eta, rng, 200)
                m2, _ = pool_until_pair(F, w, s ^ 1, eta, rng, 200)
                assert not (m1 and m2), "rejection on a satisfiable formula"
    print("satisfiable formulas: no rejection in 120 trials")

    # 3-4. unbalanced far family
    rows = []
    for nc in (1000, 4000):
        ny = nc
        cl = add_sink(random_core(nc, 3.0, rng), nc, ny, 2, 4, rng)
        F = Formula(nc + ny, cl)
        assert unsat(F, range(F.m))
        eta = 1 / (2 * math.log(F.n)); mmax = int(20 * math.sqrt(2 * F.n))
        for name, w in (("uniform", np.ones(F.m)), ("descent T=300", descent_weights(F, 300))):
            ok, ms = trials(F, w, eta, 30, rng, mmax)
            med = statistics.median(ms) / math.sqrt(2 * F.n) if ms else float("nan")
            sink_w = sum(w[i] for i, (a, b) in enumerate(F.cl) if b // 2 >= nc) / w.sum()
            print(f"n={F.n} Delta={F.Delta} {name:14s} sink weight share={sink_w:.3f} "
                  f"seeds with both pairs={ok}/30 median M/sqrt(2n)={med:.2f}")
            rows.append((F.n, name, ok))
    for n in {r[0] for r in rows}:
        u = [r[2] for r in rows if r[0] == n and r[1] == "uniform"][0]
        d = [r[2] for r in rows if r[0] == n and r[1] != "uniform"][0]
        assert d >= max(u + 3, 10), "descent weights do not help on the unbalanced family"
    print("all asserts passed")


if __name__ == "__main__":
    main()
