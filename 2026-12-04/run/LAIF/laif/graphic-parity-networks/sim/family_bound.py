"""G_{a,b} = K_1 v K_{a,b}: checks for the finiteness theorem of the README.
1. Perfect networks (found by sim/family_search, stored in NETS) pass gpn.check_net.
2. On every such network the facts used in the proof of the theorem hold with asserts: every edge is produced once and
   consumed once, the identity ab = alpha + sum v, beta <= 2 per weight-4 term, the entry charges, and the final bounds.
3. The table of pairs (a, b) left open by the theorem.
usage: family_bound.py [search] [prunecheck]
  search: rerun family_search on small cases (several minutes on one core)
  prunecheck: existence with and without the prunings P3 and the symmetry rule agrees on small cases"""
import sys, subprocess, itertools, os
import networkx as nx
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gpn import check_net

def graph(a, b):
    G = nx.complete_bipartite_graph(a, b); G.add_edges_from((a + b, v) for v in range(a + b)); return G

def analyse(a, b, net):
    """wires A = 0..a-1, B = a..a+b-1, apex z = a+b; returns a summary dict, asserts every step of the proof"""
    n, z = a + b + 1, a + b
    Am, Bm = (1 << a) - 1, ((1 << (a + b)) - 1) & ~((1 << a) - 1)
    wt = lambda x: bin(x).count("1")
    is_edge = lambda x: wt(x) == 2 and ((x >> z & 1) or (wt(x & Am) == 1 and wt(x & Bm) == 1))
    is_ab = lambda x: is_edge(x) and not x >> z & 1
    is_c4 = lambda x: wt(x) == 4 and wt(x & Am) == 2 and wt(x & Bm) == 2
    rows = [1 << i for i in range(n)]
    occ = [dict(term=1 << i, wire=i, born=None, died=None, v=0, beta=0, charges=0, served=0) for i in range(n)]
    cur = list(range(n))                      # occurrence index held by each wire
    produced, consumed, alpha, nb_out, nb_in = set(), set(), 0, 0, 0
    first = {}                                # B vertex or apex -> its first gate
    for i, (c, t) in enumerate(net):
        inp, ctl = rows[t], rows[c]; out = inp ^ ctl
        for u in (c, t):
            if a <= u and u not in first: first[u] = i
        if wt(inp) == 2: assert is_edge(inp) and inp not in consumed; consumed.add(inp)
        else: nb_in += 1
        if wt(out) == 2: assert is_edge(out) and out not in produced, "non-edge pair or repeated edge"; produced.add(out)
        else: nb_out += 1
        o_in = occ[cur[t]]; o_in["died"] = i; o_in["ctl"] = cur[c]; o_in["to"] = out
        if is_ab(out):
            if wt(inp) == 2 and inp >> z & 1: alpha += 1
            elif wt(inp) == 2:                # AB edge to AB edge: the control is a C4-type weight-4 term
                assert is_c4(ctl) and inp & ctl == inp; occ[cur[c]]["beta"] += 1; occ[cur[c]]["v"] += 1
            else: o_in["v"] += 1
        occ.append(dict(term=out, wire=t, born=i, died=None, v=0, beta=0, charges=0, served=0)); cur[t] = len(occ) - 1
        rows[t] = out
    m = a * b + a + b
    assert rows == [1 << i for i in range(n)] and len(produced) == m and len(net) == m + n - 1
    assert nb_out == n - 1 and nb_in == n - 1 and len(consumed) == m
    nbo = [o for o in occ if wt(o["term"]) != 2 and o["died"] is not None]     # consumed non-binary occurrences
    assert len(nbo) == n - 1
    for o in nbo:
        o["delta"] = 2 - o["v"]
        assert o["beta"] <= 2 and (is_c4(o["term"]) or o["v"] <= 1)
    assert a * b == alpha + sum(o["v"] for o in nbo) and alpha <= a + b
    assert sum(o["delta"] for o in nbo) == 2 * (a + b) - a * b + alpha
    # entry charges: one unit of deficit for every B vertex and one for the apex
    born_at = {o["born"]: o for o in occ if o["born"] is not None}
    died_at = {o["died"]: o for o in occ if o["died"] is not None}
    for u in range(a, a + b + 1):
        i = first[u]; c, t = net[i]; cin, out = died_at[i], born_at[i]
        if t == u or wt(cin["term"]) == 1: X = cin; assert u < z or cin["v"] == 0
        elif wt(cin["term"]) == 2: X = out; assert wt(out["term"]) == 3
        elif is_c4(cin["term"]): X = out; assert wt(out["term"]) == 5
        else: X = cin; assert cin["v"] == 0
        assert not is_c4(X["term"]) and X["died"] is not None; X["charges"] += 1
    # servers of the terms with v = 3
    servers = set()
    for o in nbo:
        if o["v"] == 3:
            d = occ[o["ctl"]]; x = d["term"]
            assert (wt(x) == 4 and {wt(x & Am), wt(x & Bm)} == {1, 3}) or (wt(x) == 6 and wt(x & Am) == 3 == wt(x & Bm))
            d["served"] += 1; servers.add(o["ctl"])
    for o in nbo:
        assert o["served"] <= 3 and o["delta"] >= o["charges"] + (1 if o["served"] else 0)
    assert 7 * a * b <= 25 * a + 16 * b - 9 and 7 * a * b <= 25 * b + 16 * a - 9          # the theorem
    inter = sorted(wt(o["term"]) for o in nbo if o["born"] is not None)
    if len(inter) <= 1 or max(wt(o["term"]) for o in occ) < 4: assert a * b <= 2 * (a + b) - 2     # Prop 2(b), Prop 3
    assert a * b == 2 * (a + b) - sum(o["delta"] - 1 for o in nbo) - (a + b - alpha)             # ledger (2)
    return dict(s=len(inter), weights=inter, alpha=alpha, v3=sum(o["v"] == 3 for o in nbo))

def search(a, b, U, limit=20, maxw=99, commute=1, noprune=0, sym=1):
    exe = os.path.join(os.path.dirname(os.path.abspath(__file__)), "family_search")
    try: out = subprocess.run(["nice", "-n", "15", exe, str(a), str(b), str(U), str(maxw), str(commute), "24", str(noprune), str(sym)], capture_output=True, text=True, timeout=limit).stdout.split()
    except subprocess.TimeoutExpired: return "timeout"
    if out[0] == "0": return None
    return [(int(out[i]), int(out[i + 1])) for i in range(1, len(out), 2)]

# networks found by family_search, key (a, b, U); wires A = 0..a-1, B = a..a+b-1, apex a+b
NETS = {
 (3, 3, "paper order"): None,   # the network of the G_{3,3} counterexample, relabelled below
 (3, 4, 128): "0 3 1 4 5 0 1 5 6 1 2 6 7 2 2 6 6 1 1 4 1 5 5 0 0 3 0 6 2 5 3 1 2 3 4 0 2 4 7 2 2 3 2 4 2 5 3 1 4 0 0 6",
 (3, 4, 1): "0 3 0 7 1 4 5 1 0 5 6 2 0 6 7 3 7 5 5 1 1 4 7 6 6 2 1 6 2 5 3 1 2 3 4 2 7 4 0 4 0 7 4 2 2 3 2 5 3 1 1 6",
 (3, 4, 8): "0 4 1 5 3 0 3 7 6 1 2 6 3 2 7 0 0 4 7 2 2 6 6 1 0 6 1 5 5 0 2 5 4 2 1 4 7 1 3 1 1 4 3 7 4 2 2 5 5 0 0 6",
}
W33 = [(0,1),(0,2),(0,6),(3,4),(0,3),(6,1),(6,3),(2,6),(0,2),(2,5),(3,4),(6,5),(5,3),(1,5),(4,1),(6,4),(2,4),(2,6),(4,1),(1,5),(5,3)]
REL = {0: 0, 4: 1, 5: 2, 1: 3, 2: 4, 3: 5, 6: 6}    # A = (0,4,5), B = (1,2,3) -> A = 0..2, B = 3..5

def left_open():
    """pairs 3 <= a <= b not excluded by the theorem (7ab <= 25a + 16b - 9)"""
    return [(a, b) for a in range(3, 40) for b in range(a, 400) if 7 * a * b <= 25 * a + 16 * b - 9]

if __name__ == "__main__":
    nets = {}
    for (a, b, U), s in NETS.items():
        if s is None: nets[a, b, U] = [(REL[c], REL[t]) for c, t in W33]
        else: w = list(map(int, s.split())); nets[a, b, U] = list(zip(w[::2], w[1::2]))
    if "search" in sys.argv:
        for a, b in [(1, 3), (2, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 4)]:
            n = a + b + 1
            for k in (1, 2, 3) if a * b < 12 else (1, 2):
                seen = set()
                for Us in itertools.combinations(range(n), k):
                    key = (a + b in Us, sum(u < a for u in Us), sum(a <= u < a + b for u in Us))
                    if key in seen: continue
                    seen.add(key); U = sum(1 << u for u in Us)
                    r = search(a, b, U, limit=6)
                    print("G_{%d,%d} untargeted %s: %s" % (a, b, Us, "network" if isinstance(r, list) else r), flush=True)
                    if isinstance(r, list): nets[a, b, U] = r
    if "prunecheck" in sys.argv:
        for a, b in [(1, 3), (2, 2), (2, 3), (3, 3)]:
            n = a + b + 1; seen = set()
            for k in (1, 2, 3):
                for Us in itertools.combinations(range(n), k):
                    key = (a + b in Us, sum(u < a for u in Us), sum(a <= u < a + b for u in Us))
                    if key in seen: continue
                    seen.add(key); U = sum(1 << u for u in Us)
                    r = [search(a, b, U, limit=60, commute=0, noprune=x, sym=y) for x, y in ((0, 1), (1, 0))]
                    if "timeout" in r: print("G_{%d,%d} U=%s: timeout" % (a, b, Us), flush=True); continue
                    assert (r[0] is None) == (r[1] is None), (a, b, Us)
                    print("G_{%d,%d} U=%s: %s with and without P3/symmetry" % (a, b, Us, "none" if r[0] is None else "network"), flush=True)
    for (a, b, U), net in nets.items():
        assert check_net(graph(a, b), net), (a, b, U)
        print("G_{%d,%d} U=%s: perfect, %d gates;" % (a, b, U, len(net)), analyse(a, b, net))
    from gpn import pc_ordering_bt
    for b in range(2, 9):      # G_{2,b}: b_1..b_b, a_1, z, a_2 is a perfect cancellation ordering
        assert pc_ordering_bt(graph(2, b)) is not None
    print("perfect cancellation ordering of G_{3,3}, G_{3,4}:", pc_ordering_bt(graph(3, 3)), pc_ordering_bt(graph(3, 4)))
    lo = left_open()
    assert lo == [(3, b) for b in range(3, 14)] + [(4, b) for b in range(4, 8)] + [(5, 5), (5, 6)]
    assert all(7 * a * b > 25 * a + 16 * b - 9 for a in range(3, 200) for b in range(a, 2000) if (a, b) not in lo)
    print("the theorem leaves open (3 <= a <= b):", lo)
