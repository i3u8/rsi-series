"""Questions (C1)-(C3) of 2509.10070 Sec. 4 on every perpane connected graph with n vertices: does it have a perfect
network with only singleton/binary terms (mode 1), with every wire keeping its own variable (mode 2), with some wire
never a control (mode 4), and with all three at once (mode 7). usage: ctest.py n [graph file]"""
import sys, subprocess, os
from gpn_run import graphs
from gpn import check_net
here = os.path.dirname(os.path.abspath(__file__))
if __name__ == "__main__":
    n = int(sys.argv[1]); modes = (0, 1, 2, 4, 7)
    P = {m: subprocess.Popen([os.path.join(here, "gpn_c"), str(m)], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) for m in modes}
    fail = {m: 0 for m in modes}; tot = 0
    for G in graphs(n):
        E = list(G.edges()); line = "%d %d %s\n" % (n, len(E), " ".join("%d %d" % e for e in E))
        res = {}
        for m in modes:
            P[m].stdin.write(line); P[m].stdin.flush(); out = P[m].stdout.readline().split(); res[m] = out[0] == "1"
            if res[m]: a = list(map(int, out[1:])); assert check_net(G, list(zip(a[::2], a[1::2])))
            if m == 0 and not res[0]: break
        if not res[0]: continue
        tot += 1
        for m in modes[1:]:
            if not res[m]: fail[m] += 1; print("mode %d fails:" % m, E, flush=True)
    print("n=%d perpane %d; failures per mode %s" % (n, tot, fail), flush=True)
