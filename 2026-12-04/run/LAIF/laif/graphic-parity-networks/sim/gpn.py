"""Perfect graphic parity networks (CNOT circuits that produce every edge term {u,v} of G and restore the input)
of size m + n - 1 for connected G, by exact search, and perfect cancellation orderings by brute force.
In a perfect network every gate yields either a new edge term or one of exactly n - 1 non-binary terms.
usage: gpn.py n   (all connected graphs on n vertices from the networkx atlas, n <= 7)"""
import sys, itertools
import networkx as nx
sys.setrecursionlimit(10000)

def perpane(G):
    """a perfect graphic parity network as a list of (control, target), or None"""
    nodes = sorted(G); n = len(nodes); idx = {v: i for i, v in enumerate(nodes)}
    eid = {(1 << idx[u]) | (1 << idx[v]): k for k, (u, v) in enumerate(G.edges())}
    full = (1 << len(eid)) - 1; ident = tuple(1 << i for i in range(n)); dead = set(); path = []
    def dfs(rows, cov, nb):
        if cov == full and rows == ident: return True
        wrong = sum(r != (1 << i) for i, r in enumerate(rows))
        if wrong > nb: return False
        key = (rows, cov, nb)
        if key in dead: return False
        for c in range(n):
            for t in range(n):
                if c == t: continue
                new = rows[t] ^ rows[c]
                if bin(new).count("1") == 2:
                    k = eid.get(new)
                    if k is None or cov >> k & 1: continue
                    cov2, nb2 = cov | (1 << k), nb
                else:
                    if nb == 0: continue
                    cov2, nb2 = cov, nb - 1
                path.append((nodes[c], nodes[t]))
                if dfs(rows[:t] + (new,) + rows[t + 1:], cov2, nb2): return True
                path.pop()
        dead.add(key); return False
    return list(path) if dfs(ident, 0, n - 1) else None

def check_net(G, net):
    nodes = sorted(G); rows = {v: 1 << i for i, v in enumerate(nodes)}; seen = set()
    for c, t in net: rows[t] ^= rows[c]; seen.add(rows[t])
    need = {(1 << nodes.index(u)) | (1 << nodes.index(v)) for u, v in G.edges()}
    return all(rows[v] == 1 << i for i, v in enumerate(nodes)) and need <= seen and len(net) == G.number_of_edges() + len(G) - 1

def pc_ordering(G):
    """a perfect cancellation ordering (2509.10070, Sec. 2.2) or None"""
    comps = {v: [set(C) for C in nx.connected_components(G.subgraph(set(G) - {v}))] for v in G}
    for perm in itertools.permutations(sorted(G)):
        pos = {v: i for i, v in enumerate(perm)}; ok = True
        for v in G:
            Np = [u for u in G[v] if pos[u] > pos[v]]
            for C in comps[v]:
                s = sorted((u for u in Np if u in C), key=pos.get)
                if any(not G.has_edge(a, b) for a, b in zip(s, s[1:])): ok = False; break
            if not ok: break
        if ok: return perm
    return None

if __name__ == "__main__":
    assert perpane(nx.cycle_graph(4)) is None and pc_ordering(nx.cycle_graph(4)) is None
    assert check_net(nx.complete_graph(5), perpane(nx.complete_graph(5)))
    n = int(sys.argv[1]); cnt = [0, 0]; bad = []
    for G in nx.graph_atlas_g():
        if len(G) != n or not nx.is_connected(G): continue
        net, o = perpane(G), pc_ordering(G)
        if net: assert check_net(G, net)
        cnt[net is not None] += 1
        if (net is None) != (o is None): bad.append((sorted(G.edges()), net, o)); print("MISMATCH", sorted(G.edges()), net, o, flush=True)
    print("n=%d connected graphs: perpane %d, not %d, mismatches %d" % (n, cnt[1], cnt[0], len(bad)))

def pc_ordering_bt(G):
    """perfect cancellation ordering by backtracking: placing w after v in N(w) appends w to N+(v) cap C(v, w), so w
    must be adjacent to the previous element of that list"""
    V = sorted(G); comp = {}
    for v in V:
        for i, C in enumerate(nx.connected_components(G.subgraph(set(G) - {v}))):
            for u in C: comp[v, u] = i
    last = {}; order = []; placed = set()
    def rec():
        if len(order) == len(V): return True
        for w in V:
            if w in placed: continue
            ups = []
            ok = True
            for v in G[w]:
                if v in placed:
                    k = (v, comp[v, w]); p = last.get(k)
                    if p is not None and not G.has_edge(p, w): ok = False; break
                    ups.append((k, p))
            if not ok: continue
            for k, p in ups: last[k] = w
            order.append(w); placed.add(w)
            if rec(): return True
            order.pop(); placed.discard(w)
            for k, p in ups:
                if p is None: del last[k]
                else: last[k] = p
        return False
    return tuple(order) if rec() else None
