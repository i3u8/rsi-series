"""Checks of the two local reductions behind Theorem 2 of the README (quantum lower bound for 2SAT testing).

(A) Bipartiteness to 2SAT. A graph G of maximum degree d becomes the formula F_G with one variable per vertex
    and the clauses (x_u or x_v), (not x_u or not x_v) per edge uv. Slots 2i-1, 2i of x_u hold the two clauses
    of the edge in port i of u, so one incidence query to F_G costs one neighbour query to G.
    Asserted on random graphs with up to 12 vertices, by brute force over all assignments:
      tau(F_G) = minimum number of edge deletions that make G bipartite,
      F_G satisfiable iff G bipartite, maximum degree of F_G = 2 * (maximum degree of G),
      no repeated clause, and the simulated oracle answers agree with the clause list from both endpoints.
(B) Balancedness (signed coloured multigraphs, the hard instances of [2], Section 3.1) to 2SAT without
    repeated clauses. Edge e = uv of colour c and sign b gets its own variable y_e, named (min(u, v), c), and
    the constraints x_u = y_e and y_e xor x_v = b, two clauses each. Asserted: tau(F) = frustration index,
    every variable has degree at most 6 (x_u: three colours, two clauses each; y_e: four clauses), no clause
    repeats even when parallel edges of different colours exist, and every simulated slot answer costs one
    query (u, c) to the signed oracle.
"""
import itertools, random


def brute_tau(n, clauses):
    best = None
    for t in itertools.product((False, True), repeat=n):
        v = sum(1 for (a, b) in clauses if not (lit(a, t) or lit(b, t)))
        best = v if best is None else min(best, v)
    return best


def lit(l, t):
    return t[l // 2] != (l % 2)


def pos(x):
    return 2 * x


def neg(x):
    return 2 * x + 1


# ---------- (A) ----------
def random_graph(n, d, p, rng):
    ports = [[None] * d for _ in range(n)]           # port i of u: neighbour or None (gaps allowed)
    for u, v in itertools.combinations(range(n), 2):
        if rng.random() < p:
            fu = [i for i in range(d) if ports[u][i] is None]
            fv = [i for i in range(d) if ports[v][i] is None]
            if fu and fv:
                ports[u][rng.choice(fu)] = v; ports[v][rng.choice(fv)] = u
    return ports


def sat_oracle_A(ports, x, slot):
    """Incidence slot (0-based) of variable x in F_G, with exactly one query to G."""
    v = ports[x][slot // 2]                          # the single neighbour query
    if v is None:
        return None
    return (pos(x), pos(v)) if slot % 2 == 0 else (neg(x), neg(v))


def check_A(rng):
    for _ in range(300):
        n, d = rng.randint(3, 12), rng.choice((2, 3, 4))
        ports = random_graph(n, d, rng.uniform(0.15, 0.6), rng)
        edges = {(min(u, v), max(u, v)) for u in range(n) for v in ports[u] if v is not None}
        clauses = []
        for (u, v) in edges:
            clauses += [(pos(u), pos(v)), (neg(u), neg(v))]
        assert len(set(map(frozenset, clauses))) == len(clauses)
        bip = min(sum(1 for (u, v) in edges if c[u] == c[v]) for c in itertools.product((0, 1), repeat=n))
        assert brute_tau(n, clauses) == bip
        deg = [sum(1 for s in range(2 * d) if sat_oracle_A(ports, x, s)) for x in range(n)]
        gdeg = [sum(1 for v in ports[u] if v is not None) for u in range(n)]
        assert deg == [2 * g for g in gdeg]
        seen = {}
        for x in range(n):
            for s in range(2 * d):
                c = sat_oracle_A(ports, x, s)
                if c:
                    seen.setdefault(frozenset(c), set()).add(x)
        assert set(seen) == set(map(frozenset, clauses))
        assert all(len(xs) == 2 for xs in seen.values())  # each clause seen from both of its variables
    print("(A) 300 random graphs: tau(F_G) = bipartiteness distance, degree 2d, one query per slot")


# ---------- (B) ----------
def random_signed(n, rng):
    """Union of 3 random partial matchings (colours 0, 1, 2) with random signs; parallel edges possible."""
    col = [[None] * 3 for _ in range(n)]
    for c in range(3):
        perm = list(range(n)); rng.shuffle(perm)
        for i in range(0, n - 1, 2):
            if rng.random() < 0.8:
                u, v = perm[i], perm[i + 1]; b = rng.randrange(2)
                col[u][c] = (v, b); col[v][c] = (u, b)
    return col


def var_index(n):
    """Names: x_u -> u; y_(u, c) -> n + 3u + c. Unused y names are isolated variables."""
    return lambda kind, u, c=None: u if kind == "x" else n + 3 * u + c


def sat_oracle_B(col, n, name, slot):
    """Slots: x_u has 2 per colour; y_(u,c) has 4. Each answer makes exactly one query (u, c)."""
    V = var_index(n)
    queries = []

    def q(u, c):
        queries.append((u, c)); return col[u][c]

    if name[0] == "x":
        u = name[1]; c = slot // 2
        a = q(u, c)
        if a is None:
            return None, queries
        v, b = a
        y = V("y", min(u, v), c)
        if u < v or b == 0:          # x_u = y: (not x_u or y), (x_u or not y)
            cl = (neg(u), pos(y)) if slot % 2 == 0 else (pos(u), neg(y))
        else:                        # u is the larger end and y != x_u: (x_u or y), (not x_u or not y)
            cl = (pos(u), pos(y)) if slot % 2 == 0 else (neg(u), neg(y))
        return tuple(sorted(cl)), queries
    u, c = name[1], name[2]
    a = q(u, c)
    if a is None or a[0] < u:
        return None, queries
    v, b = a
    y = V("y", u, c)
    if slot < 2:
        cl = (neg(u), pos(y)) if slot == 0 else (pos(u), neg(y))
    elif b == 0:                                       # y = x_v
        cl = (neg(v), pos(y)) if slot == 2 else (pos(v), neg(y))
    else:                                              # y != x_v
        cl = (pos(v), pos(y)) if slot == 2 else (neg(v), neg(y))
    return tuple(sorted(cl)), queries


def check_B(rng):
    for _ in range(200):
        n = rng.choice((2, 4, 6))
        col = random_signed(n, rng)
        nv = 4 * n
        clauses, inc = set(), [[] for _ in range(nv)]
        names = [("x", u) for u in range(n)] + [("y", u, c) for u in range(n) for c in range(3)]
        for nm in names:
            idx = nm[1] if nm[0] == "x" else n + 3 * nm[1] + nm[2]
            for s in range(6 if nm[0] == "x" else 4):
                cl, qs = sat_oracle_B(col, n, nm, s)
                assert len(qs) == 1
                if cl:
                    clauses.add(cl); inc[idx].append(cl)
        for idx in range(nv):
            assert len(inc[idx]) == len(set(inc[idx])) <= 6
        for cl in clauses:                             # consistent from both endpoints
            assert cl in inc[cl[0] // 2] and cl in inc[cl[1] // 2]
        edges = {(min(u, col[u][c][0]), c, col[u][c][1]) for u in range(n) for c in range(3) if col[u][c]}
        assert len(clauses) == 4 * len(edges)
        fr = min(sum(1 for (u, c, b) in edges if (t[u] ^ t[col[u][c][0]]) != b)
                 for t in itertools.product((0, 1), repeat=n))
        used = sorted({cl[0] // 2 for cl in clauses} | {cl[1] // 2 for cl in clauses})
        ren = {x: i for i, x in enumerate(used)}
        cl2 = [(2 * ren[a // 2] + a % 2, 2 * ren[b // 2] + b % 2) for (a, b) in clauses]
        assert brute_tau(len(used), cl2) == fr
    print("(B) 200 signed coloured multigraphs: tau = frustration index, degree <= 6, no repeated clause, "
          "one query per slot")


if __name__ == "__main__":
    rng = random.Random(3)
    check_A(rng)
    check_B(rng)
    print("all asserts passed")
