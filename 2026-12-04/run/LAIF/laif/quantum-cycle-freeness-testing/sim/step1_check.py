"""Check of Step 1 of the proof of Theorem 3 (README) and of the farness at (M0, 1).
Samples the hard distribution at (M0, 1) (3 colours, one block, M0 = 4 ceil(11N/40) ambient vertices, N visible),
builds the subdivision G' on 4N names with CONTIGUOUS ports, and asserts:
 - G' is simple, has degree <= 3 and 4N names, and beta(G') = beta(G) >= 0.3 N;
 - distance beta / (d * 4N) >= 0.075/d for d = 3;
 - ports are gap-free: the neighbours of every name x sit on ports 1..deg(x) (here 0..deg-1);
 - port i of an original vertex u answers the i-th present colour of u, computed from the three entries
   G(u, 0), G(u, 1), G(u, 2) (at most 3 lookups); ports of subdivision vertices use one lookup;
 - every answer is symmetric (y lists x among its ports).
It does not test the tester or the polynomial argument; it tests the instance and the simulation only."""
import math, random
import networkx as nx

rng = random.Random(11)
for N in [400, 2000, 8000]:
    M0 = 4 * math.ceil(11 * N / 40)
    amb = list(range(M0)); vis = rng.sample(amb, N); name = {a: i for i, a in enumerate(vis)}
    G = {}  # (u, j) -> w, colour classes partial matchings on [N]
    for j in range(3):
        p = amb[:]; rng.shuffle(p)
        for a, b in zip(p[0::2], p[1::2]):
            if a in name and b in name:
                G[(name[a], j)] = name[b]; G[(name[b], j)] = name[a]
    m = len(G) // 2
    gm = nx.MultiGraph(); gm.add_nodes_from(range(N)); gm.add_edges_from((u, w) for (u, j), w in G.items() if u < w)
    beta = m - N + nx.number_connected_components(gm)
    assert m >= 1.3 * N and beta >= 0.3 * N, (N, m, beta)

    lookups = [0]

    def entry(u, j):
        lookups[0] += 1
        return G.get((u, j))

    def port(x, i):  # G' oracle, ports 0..2, contiguous
        lookups[0] = 0
        if isinstance(x, int):
            cols = [j for j in range(3) if entry(x, j) is not None]   # 3 lookups
            if i >= len(cols):
                return None
            w = G[(x, cols[i])]                                        # already read above
            return ("s", min(x, w), cols[i])
        _, u, j = x; w = entry(u, j)                                   # 1 lookup
        if w is None or w < u:
            return None
        return u if i == 0 else (w if i == 1 else None)

    names = list(range(N)) + [("s", u, j) for u in range(N) for j in range(3)]
    gs = nx.Graph(); gs.add_nodes_from(names); ecount = 0; maxlook = 0
    for x in names:
        ans = []
        for i in range(3):
            y = port(x, i); maxlook = max(maxlook, lookups[0]); ans.append(y)
            if y is not None:
                assert any(port(y, k) == x for k in range(3)), "asymmetric"
                gs.add_edge(x, y); ecount += 1
        deg = sum(a is not None for a in ans)
        assert all(a is not None for a in ans[:deg]) and all(a is None for a in ans[deg:]), ("port gap", x)
    assert maxlook <= 3
    assert ecount == 2 * gs.number_of_edges(), "multi-edge or self-loop"
    assert max(dict(gs.degree()).values()) <= 3 and gs.number_of_nodes() == 4 * N
    beta2 = gs.number_of_edges() - gs.number_of_nodes() + nx.number_connected_components(gs)
    assert beta2 == beta and beta / (3 * 4 * N) >= 0.075 / 3
    print(f"N={N}: M0={M0}, m/N={m / N:.3f}, beta/N={beta / N:.3f}, G' simple, degree<=3, gap-free ports, "
          f"<= {maxlook} lookups per answer, beta(G')=beta(G), distance(d=3)={beta / (3 * 4 * N):.4f}")
