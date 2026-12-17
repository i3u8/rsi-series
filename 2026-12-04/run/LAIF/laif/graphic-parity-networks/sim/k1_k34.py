"""K_1 + K_{3,4} (sides {0,1,2} and {3,4,5,6}, apex 7; n = 8, m = 19) has a perfect graphic parity network
(m + n - 1 = 26 CNOTs) and no perfect cancellation ordering (all 40320 orderings). Plain Python, no dependencies.
usage: python3 k1_k34.py"""
from itertools import permutations
A, B, APEX = (0, 1, 2), (3, 4, 5, 6), 7
E = {frozenset((a, b)) for a in A for b in B} | {frozenset((APEX, v)) for v in A + B}
V = range(8); adj = lambda u, v: frozenset((u, v)) in E
W = "0 3 0 7 1 4 5 1 0 5 6 2 0 6 7 3 7 5 5 1 1 4 7 6 6 2 1 6 2 5 3 1 2 3 4 2 7 4 0 4 0 7 4 2 2 3 2 5 3 1 1 6"
NET = list(zip(*[iter(map(int, W.split()))] * 2))   # (control, target)

def terms(net):
    rows = {v: {v} for v in V}; out = []
    for c, t in net:
        assert c != t
        rows[t] = rows[t] ^ rows[c]; out.append(frozenset(rows[t]))
    return out, rows

def is_pco(order):
    # K_1 + K_{3,4} is biconnected: the later neighbours of v, in order, must be consecutive and pairwise adjacent
    pos = {v: i for i, v in enumerate(order)}
    for v in V:
        later = sorted((u for u in V if adj(u, v) and pos[u] > pos[v]), key=pos.get)
        if any(not adj(x, y) for x, y in zip(later, later[1:])): return False
    return True

out, rows = terms(NET)
assert len(NET) == len(E) + len(V) - 1 == 26
assert all(rows[v] == {v} for v in V)
assert E <= set(out)
assert all(len(t) <= 2 for t in out)                    # only singleton and pair terms
assert not any(is_pco(p) for p in permutations(V))
print("terms:", " ".join("{" + ",".join(map(str, sorted(t))) + "}" for t in out))
print("K1 + K34: perfect network with 26 gates, singleton and pair terms only; no perfect cancellation ordering")
