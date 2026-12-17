"""Crossed diverges (README, Theorem 3): the DAG
    e1 -> u1,  e2 -> u2,  a1: u1 -> v1,  b1: u1 -> v2,  a2: u2 -> v2,  b2: u2 -> v1,  c1: v1 -> sink,  c2: v2 -> sink
with strictly feasible demand has a trajectory that does not converge to the free-flow equilibrium (a stable
relaxation oscillation).  The model is coded here directly from its definition (scalar Python, RK4), independent of
major.py; an Euler run with major.py is used as a cross-check.
Run: python cex.py            (about 3 minutes, 1 core)
"""
import math, os, random, sys

# ---- data -------------------------------------------------------------------------------------------------
FA, KA, KC = 0.1, 1.15, 1.05            # split of the small branch, capacity/f^e of a-links and of c-links
L = ["e1", "e2", "a1", "b1", "a2", "b2", "c1", "c2"]
TAIL = [None, None, "u1", "u1", "u2", "u2", "v1", "v2"]
HEAD = ["u1", "u2", "v1", "v2", "v2", "v1", "s1", "s2"]
BETA = [None, None, FA, 1 - FA, FA, 1 - FA, 1.0, 1.0]
DEM = [1.0, 1.0, 0, 0, 0, 0, 0, 0]      # d_r on entries
ga = 1.13 * FA * KA; xa = -math.log(1 - 1 / 1.13) / 3.0; wa = FA; xba = xa + FA * KA / wa
xc = -math.log(1 - KC / 3.0); xbc = xc + KC
G = [6.0, 6.0, ga, 14.0, ga, 14.0, 3.0, 3.0]        # phi_l(x) = G (1 - exp(-V x))
V = [1.0, 1.0, 3.0, 1.0, 3.0, 1.0, 1.0, 1.0]
W = [1.0, 1.0, wa, 2.0, wa, 2.0, 1.0, 1.0]          # s_l(x) = W (XB - x)
XB = [8.0, 8.0, xba, 8.0, xba, 8.0, xbc, xbc]
n = len(L)
JUN = ["u1", "u2", "v1", "v2"]
INS = {v: [i for i in range(n) if HEAD[i] == v] for v in JUN}
OUTS = {v: [i for i in range(n) if TAIL[i] == v] for v in JUN}

def phi(i, x): return G[i] * (1 - math.exp(-V[i] * x))
def sup(i, x): return W[i] * (XB[i] - x)

def flows(x):
    """in_l, out_l, junction throughputs y_v, exactly as in the model statement."""
    d = [phi(i, x[i]) for i in range(n)]
    fin, fout, y = [0.0] * n, d[:], {}
    for v in JUN:
        D = sum(d[k] for k in INS[v])
        m = min(sup(l, x[l]) / BETA[l] for l in OUTS[v])
        y[v] = min(D, m)
        for k in INS[v]:
            fout[k] = d[k] * y[v] / D if D > 0 else d[k]
        for l in OUTS[v]:
            fin[l] = BETA[l] * y[v]
    for i in range(n):
        if TAIL[i] is None:
            fin[i] = min(DEM[i], sup(i, x[i]))
    return fin, fout, y                      # links into sinks: out = phi (m = infinity)

def F(x):
    fin, fout, _ = flows(x)
    return [fin[i] - fout[i] for i in range(n)]

def rk4(x, dt):
    k1 = F(x); k2 = F([x[i] + dt / 2 * k1[i] for i in range(n)])
    k3 = F([x[i] + dt / 2 * k2[i] for i in range(n)]); k4 = F([x[i] + dt * k3[i] for i in range(n)])
    return [x[i] + dt / 6 * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i]) for i in range(n)]

def bisect(f, lo, hi):
    for _ in range(100):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(mid) < 0 else (lo, mid)
    return lo

# ---- hypotheses of the model --------------------------------------------------------------------------------
FE = [1.0, 1.0, FA, 1 - FA, FA, 1 - FA, 1.0, 1.0]                 # f^e: f_r = d_r, f_l = beta_l * sum of f into tail
for i in range(n):
    if TAIL[i] is not None:
        assert abs(FE[i] - BETA[i] * sum(FE[k] for k in INS[TAIL[i]])) < 1e-15 and BETA[i] > 0
for v in JUN:
    assert sum(BETA[l] for l in OUTS[v]) <= 1 + 1e-15
XCRIT = [bisect(lambda x, i=i: phi(i, x) - sup(i, x), 0, XB[i]) for i in range(n)]
CAP = [phi(i, XCRIT[i]) for i in range(n)]
assert all(FE[i] < CAP[i] - 1e-3 for i in range(n)), "strict feasibility"   # margins: 15 % (a), 5 % (c), large else
assert all(G[i] > 0 and V[i] > 0 and W[i] > 0 and phi(i, 0) == 0 and sup(i, XB[i]) == 0 for i in range(n))
XE = [-math.log(1 - FE[i] / G[i]) / V[i] for i in range(n)]
XI = [XB[i] - FE[i] / W[i] for i in range(n)]                     # heavy threshold: s(xi) = f^e
assert max(abs(c) for c in F(XE)) < 1e-12                          # x^e is an equilibrium
A1, A2 = 2, 4

def run(x, T, dt, rec=None):
    """RK4; returns final state. rec(t, x) is called every step."""
    for s in range(int(round(T / dt))):
        x = rk4(x, dt)
        assert all(-1e-9 <= x[i] <= XB[i] + 1e-9 for i in range(n)), "left the box"
        if rec: rec((s + 1) * dt, x)
    return x

def cycle_stats(x0, T0, T1, dt):
    """Run to T1; on [T0, T1] record: times a1 becomes heavy, min distance to x^e, time fractions, mean sink flow."""
    st = dict(up=[], mind=1e9, heavy1=0, heavy2=0, out=0.0, steps=0, prev=None, maxe=[0, 0], mine=[9, 9])
    def rec(t, x):
        if t < T0: st["prev"] = x[A1]; return
        if st["prev"] is not None and st["prev"] < XI[A1] <= x[A1]: st["up"].append(t)
        st["prev"] = x[A1]
        st["mind"] = min(st["mind"], max(abs(x[i] - XE[i]) for i in range(n)))
        st["heavy1"] += x[A1] >= XI[A1]; st["heavy2"] += x[A2] >= XI[A2]
        st["out"] += phi(6, x[6]) + phi(7, x[7]); st["steps"] += 1
        for j in (0, 1):
            st["maxe"][j] = max(st["maxe"][j], x[j]); st["mine"][j] = min(st["mine"][j], x[j])
    x = run(x0, T1, dt, rec)
    return x, st

if __name__ == "__main__":
    print("capacity/f^e:", [round(CAP[i] / FE[i], 3) for i in range(n)])
    print("x^e:", [round(v, 3) for v in XE], " heavy thresholds:", [round(v, 3) for v in XI])
    x0 = XE[:]; x0[0] = 0.99 * XB[0]              # equilibrium everywhere except a full entry link e1
    res = {}
    for dt in (0.01, 0.005):
        x, st = cycle_stats(x0, 2000.0, 4000.0, dt)
        per = [b - a for a, b in zip(st["up"], st["up"][1:])]
        res[dt] = (per, st)
        print(f"dt={dt}: a1 turns heavy {len(st['up'])} times in [2000,4000], periods {min(per):.3f}..{max(per):.3f},"
              f" min |x-x^e|_inf={st['mind']:.3f}, heavy fractions a1 {st['heavy1']/st['steps']:.3f}"
              f" a2 {st['heavy2']/st['steps']:.3f}, mean sink outflow {st['out']/st['steps']:.4f} (demand 2),"
              f" e-range {[round(v,2) for v in st['mine']]}..{[round(v,2) for v in st['maxe']]}")
        assert len(st["up"]) >= 10                              # a1 becomes heavy again and again
        assert max(per) - min(per) < 0.05 and 100 < per[0] < 200  # settled periodic orbit
        assert st["mind"] > 0.3                                 # the orbit stays away from x^e
        assert st["heavy1"] / st["steps"] > 0.2 and st["heavy2"] / st["steps"] > 0.2
        assert st["out"] / st["steps"] < 1.8                    # throughput below 90 % of demand
    assert abs(res[0.01][0][-1] - res[0.005][0][-1]) < 0.02     # period independent of the step
    # the orbit attracts: 12 perturbed starts (each coordinate of a point of the orbit moved by up to 10 % of xbar)
    rnd = random.Random(1); per0 = res[0.005][0][-1]
    for trial in range(12):
        y0 = [min(XB[i], max(0.0, x[i] + 0.1 * XB[i] * rnd.uniform(-1, 1))) for i in range(n)]
        _, st = cycle_stats(y0, 1000.0, 1600.0, 0.01)
        per = [b - a for a, b in zip(st["up"], st["up"][1:])]
        assert len(per) >= 2 and abs(per[-1] - per0) < 0.05 and st["mind"] > 0.3, (trial, per)
    print("12 perturbed starts return to the same orbit, period", round(per0, 3))
    # the equilibrium keeps its own basin: a start near x^e converges (local stability)
    z = run([XE[i] * 1.05 for i in range(n)], 300.0, 0.01)
    assert max(abs(z[i] - XE[i]) for i in range(n)) < 1e-8
    # cross-check with the Euler integrator of major.py (different code)
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import numpy as np; from major import Net
    N = Net([-1, -1, 0, 0, 1, 1, 2, 3], [0, 1, 2, 3, 3, 2, 4, 5], [0, 0, FA, 1 - FA, FA, 1 - FA, 1, 1], G, V, W, XB, 1.0)
    assert np.allclose(N.F(np.array(x)), F(x), atol=1e-12) and np.allclose(N.xe, XE)
    xx, ups, prev, dt = np.array(x0), [], None, N.dt
    for s in range(int(1500 / dt)):
        xx = np.clip(xx + dt * N.F(xx), 0, N.xbar)
        if s * dt > 700:
            if prev is not None and prev < XI[A1] <= xx[A1]: ups.append(s * dt)
            prev = xx[A1]
    pe = np.diff(ups)
    assert len(pe) >= 3 and abs(pe[-1] - per0) < 0.5, pe
    print("Euler (major.py) period", pe.round(3), " ALL ASSERTS PASSED")
