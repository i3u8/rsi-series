"""Conjecture 1 of 2509.10070 on all connected graphs with n vertices (atlas, n <= 7): perfect network search in C
(gpn.c), every network checked in Python, perfect cancellation ordering by brute force (gpn.py).
usage: gpn_run.py n [graph file from gen.py]"""
import sys, subprocess, os, time
import networkx as nx
from gpn import pc_ordering_bt as pc_ordering, check_net
here = os.path.dirname(os.path.abspath(__file__))
def graphs(n):
    if len(sys.argv) > 2:
        for line in open(sys.argv[2]):
            a = list(map(int, line.split())); G = nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from(zip(a[::2], a[1::2])); yield G
        return
    for G in nx.graph_atlas_g():
        if len(G) == n and nx.is_connected(G): yield nx.convert_node_labels_to_integers(G)
if __name__ == "__main__":
    n = int(sys.argv[1]); P = subprocess.Popen([os.path.join(here, "gpn_c")], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    cnt = [0, 0]; mis = 0
    t0 = time.time()
    for i, G in enumerate(graphs(n)):
        t1 = time.time()
        E = list(G.edges()); P.stdin.write("%d %d %s\n" % (n, len(E), " ".join("%d %d" % e for e in E))); P.stdin.flush()
        out = P.stdout.readline().split(); net = None
        if out[0] == "1":
            a = list(map(int, out[1:])); net = list(zip(a[::2], a[1::2])); assert check_net(G, net)
        if time.time() - t1 > 20: print('slow %.0fs' % (time.time() - t1), out[0], E, flush=True)
        if i % 500 == 0: print('progress', i, '%.0fs' % (time.time() - t0), flush=True)
        o = pc_ordering(G); cnt[net is not None] += 1
        if (net is None) != (o is None): mis += 1; print("MISMATCH", E, net, o, flush=True)
    print("n=%d connected: perpane %d, not %d, mismatches %d" % (n, cnt[1], cnt[0], mis), flush=True)
