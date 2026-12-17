"""Counterexample check (PROOF.md): a single-diverge acyclic FIFO network with strictly feasible demand whose
free-flow equilibrium is not globally attractive.  Five links, "chain diamond":

    e: entry -> u,   a: u -> v (split 0.02),   b1: u -> p (split 0.98),   b2: p -> v,   c: v -> sink.

u is the only junction with two out-links; p and v have one out-link each.  A trajectory started at x^e with a full
entry link settles on a periodic orbit on which link a is heavy (supply below f^e) for part of every period.
The model is coded here from its definition in scalar Python (RK4), independent of sim.py and major.py; both
are used as cross-checks (numba RK4 at three step sizes, numpy Euler).
Run: python cex1div.py            (about 2 minutes, 1 core)
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"; os.environ["NUMBA_NUM_THREADS"] = "1"
import math, random, sys

# ---- data -----------------------------------------------------------------------------------------------------
L = ["e", "a", "b1", "b2", "c"]
TAIL = [None, "u", "u", "p", "v"]
HEAD = ["u", "v", "p", "v", "s"]
BETA = [None, 0.02, 0.98, 1.0, 1.0]
DEM = [1.0, 0, 0, 0, 0]                                   # d_r on the entry
FE = [1.0, 0.02, 0.98, 0.98, 1.0]                         # equilibrium flows
KAPPA = [5.0, 2.3, 3.0, 16.0, 1.05]                       # capacity / f^e  (all > 1: strict feasibility)
RHO = [2.0, 1.03, 1.6, 1.45, 1.15]                        # g / capacity
V = [0.5, 600.0, 0.007, 0.2, 12.0]                        # phi_l(x) = G (1 - exp(-V x))
W = [0.15, 0.022, 0.24, 0.6, 0.058]                       # s_l(x) = W (XB - x)
n = len(L)
CAP = [KAPPA[i] * FE[i] for i in range(n)]
G = [RHO[i] * CAP[i] for i in range(n)]
XCRIT = [-math.log(1 - 1 / RHO[i]) / V[i] for i in range(n)]
XB = [XCRIT[i] + CAP[i] / W[i] for i in range(n)]         # so that phi(XCRIT) = s(XCRIT) = CAP
JUN = ["u", "p", "v"]
INS = {v: [i for i in range(n) if HEAD[i] == v] for v in JUN}
OUTS = {v: [i for i in range(n) if TAIL[i] == v] for v in JUN}
A = 1

def phi(i, x): return G[i] * (1 - math.exp(-V[i] * x))
def sup(i, x): return W[i] * (XB[i] - x)

def flows(x):
    """in_l, out_l and junction throughputs y_v, exactly as in the model statement."""
    d = [phi(i, x[i]) for i in range(n)]
    fin, fout, y = [0.0] * n, d[:], {}                    # link into the sink: out = phi
    for v in JUN:
        D = sum(d[k] for k in INS[v])
        y[v] = min(D, min(sup(l, x[l]) / BETA[l] for l in OUTS[v]))
        for k in INS[v]:
            fout[k] = d[k] * y[v] / D if D > 0 else d[k]
        for l in OUTS[v]:
            fin[l] = BETA[l] * y[v]
    fin[0] = min(DEM[0], sup(0, x[0]))
    return fin, fout, y

def F(x):
    fin, fout, _ = flows(x)
    return [fin[i] - fout[i] for i in range(n)]

def rk4(x, dt):
    k1 = F(x); k2 = F([x[i] + dt / 2 * k1[i] for i in range(n)])
    k3 = F([x[i] + dt / 2 * k2[i] for i in range(n)]); k4 = F([x[i] + dt * k3[i] for i in range(n)])
    return [x[i] + dt / 6 * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i]) for i in range(n)]

# ---- hypotheses of the model ------------------------------------------------------------------------------------
assert [len(OUTS[v]) for v in JUN] == [2, 1, 1], "exactly one junction with two or more out-links"
ORDER = {"u": 0, "p": 1, "v": 2, "s": 3}
assert all(TAIL[i] is None or ORDER[TAIL[i]] < ORDER[HEAD[i]] for i in range(n)), "acyclic"
for i in range(1, n):
    assert BETA[i] > 0 and abs(FE[i] - BETA[i] * sum(FE[k] for k in INS[TAIL[i]])) < 1e-15
assert abs(sum(BETA[l] for l in OUTS["u"]) - 1) < 1e-15
for i in range(n):
    assert G[i] > 0 and V[i] > 0 and W[i] > 0 and phi(i, 0) == 0 and abs(sup(i, XB[i])) < 1e-12
    assert abs(phi(i, XCRIT[i]) - CAP[i]) < 1e-12 and abs(sup(i, XCRIT[i]) - CAP[i]) < 1e-12
    assert 0 < FE[i] <= CAP[i] / 1.05 + 1e-12, "strict feasibility with a margin of at least 5 %"
XE = [-math.log(1 - FE[i] / G[i]) / V[i] for i in range(n)]
XI = [XB[i] - FE[i] / W[i] for i in range(n)]              # heavy threshold: s(XI) = f^e
assert max(abs(c) for c in F(XE)) < 1e-12                   # x^e is an equilibrium
assert all(XE[i] < XCRIT[i] < XI[i] < XB[i] for i in range(n))

def crossings(ts, xs):
    """Times at which link a becomes heavy (upward crossing of XI[A]), linearly interpolated."""
    up = []
    for j in range(1, len(xs)):
        if xs[j - 1] < XI[A] <= xs[j]:
            up.append(ts[j - 1] + (ts[j] - ts[j - 1]) * (XI[A] - xs[j - 1]) / (xs[j] - xs[j - 1]))
    return up

if __name__ == "__main__":
    print("capacity/f^e:", KAPPA, " x^e:", [round(v, 4) for v in XE], " heavy thresholds:", [round(v, 3) for v in XI])
    x0 = XE[:]; x0[0] = 0.999 * XB[0]                       # equilibrium everywhere, except a full entry link

    # --- (1) scalar Python RK4, dt = 0.01: orbit statistics on [3000, 4000] ---
    dt = 0.01; x = x0[:]; ts, xa = [], []
    st = dict(mind=1e9, heavy=0, steps=0, out=0.0, inflow=0.0, dembind=0, lo=[1e9] * n, hi=[-1e9] * n)
    for s in range(int(round(4000 / dt))):
        x = rk4(x, dt); t = (s + 1) * dt
        assert all(-1e-9 <= x[i] <= XB[i] + 1e-9 for i in range(n)), "left the box"
        if t >= 3000:
            ts.append(t); xa.append(x[A]); fin, fout, y = flows(x)
            st["mind"] = min(st["mind"], max(abs(x[i] - XE[i]) for i in range(n)))
            st["heavy"] += x[A] >= XI[A]; st["steps"] += 1; st["out"] += fout[4]; st["inflow"] += fin[0]
            st["dembind"] += phi(0, x[0]) <= y["u"] * (1 + 1e-12)
            for i in range(n):
                st["lo"][i] = min(st["lo"][i], x[i]); st["hi"][i] = max(st["hi"][i], x[i])
    xorb = x[:]
    up = crossings(ts, xa); per = [b - a for a, b in zip(up, up[1:])]
    P0 = per[-1]
    print(f"scalar RK4 dt=0.01: a turns heavy {len(up)} times in [3000,4000], periods {min(per):.4f}..{max(per):.4f}; "
          f"min |x-x^e|_inf {st['mind']:.3f}; a heavy {st['heavy']/st['steps']:.3f} of the time; "
          f"mean sink outflow {st['out']/st['steps']:.4f}, mean entry inflow {st['inflow']/st['steps']:.4f} (demand 1)")
    print("   ranges:", [(round(a, 3), round(b, 3)) for a, b in zip(st["lo"], st["hi"])])
    assert len(up) >= 8 and max(per) - min(per) < 1e-2          # settled periodic orbit
    assert st["mind"] > 5.0                                     # stays far from x^e
    assert 0.2 < st["heavy"] / st["steps"] < 0.8                # a is heavy again and again
    assert st["out"] / st["steps"] < 0.998 and st["inflow"] / st["steps"] < 0.998   # throughput below demand
    assert st["dembind"] == 0                                   # u is never demand-limited: the entry queue never empties
    assert st["hi"][0] > XI[0] and st["hi"][4] <= XCRIT[4] + 1e-6   # entry supply-limited at times; sink link never congested

    # --- (2) numba RK4 (sim.py, other code) at three step sizes: same period and same amplitude ---
    import numpy as np
    from sim import Inst, simulate
    idx = {"u": 0, "v": 1, "p": 2, "s": 3}
    I = Inst([-1, 0, 0, 2, 1], [0, 1, 2, 1, 3], [1, .02, .98, 1, 1], DEM, KAPPA, RHO, V, W)
    assert np.allclose(I.xe, XE) and np.allclose(I.xbar, XB) and np.allclose(I.g, G) and I.ndiv() == 1
    for _ in range(50):
        z = [random.Random(_).uniform(0, XB[i]) for i in range(n)]
        assert np.allclose(I.F(z), F(z), atol=1e-12)
    for h in (0.004, 0.002, 0.001):
        z = I.run(x0, 3000.0, dt=h, rk4=True)[0]; tt, za = [], []
        for s in range(int(round(400 / (20 * h)))):               # sample every 20 steps
            z = simulate(z, *I.args(), I.xe, h, 20, 0, True)[0]; tt.append((s + 1) * 20 * h); za.append(z[A])
        pp = np.diff(crossings(tt, za)); _, dmax, dmin, lo, hi = I.run(z, 400.0, 400.0, dt=h, rk4=True)
        print(f"numba RK4 dt={h}: periods {pp.round(4)}, |x-x^e|_inf in [{dmin:.3f},{dmax:.3f}]")
        assert len(pp) >= 3 and np.abs(pp - P0).max() < 2e-2 and dmin > 5.0
        assert np.allclose(lo, st["lo"], atol=2e-2) and np.allclose(hi, st["hi"], atol=2e-2)

    # --- (3) the orbit attracts: 12 starts with every coordinate of an orbit point moved by up to 2 % of xbar ---
    def on_orbit(lo, hi): return np.allclose(lo, st["lo"], atol=2e-2) and np.allclose(hi, st["hi"], atol=2e-2)
    rnd = random.Random(1)
    for trial in range(12):
        z = np.array([min(XB[i], max(0.0, xorb[i] + 0.02 * XB[i] * rnd.uniform(-1, 1))) for i in range(n)])
        z = I.run(z, 3000.0, dt=0.004, rk4=True)[0]
        _, dmax, dmin, lo, hi = I.run(z, 400.0, 400.0, dt=0.004, rk4=True)
        assert on_orbit(lo, hi), trial
    # basins: 200 starts uniform in the box end either on the orbit or at x^e, most of them on the orbit
    rng = np.random.default_rng(0); cnt = [0, 0]
    for k in range(200):
        z = I.run(I.xbar * rng.uniform(0, 1, n), 4000.0)[0]
        _, dmax, dmin, lo, hi = I.run(z, 400.0, 400.0)
        assert on_orbit(lo, hi) or dmax < 1e-6, k
        cnt[dmax < 1e-6] += 1
    print(f"12 perturbed starts return to the orbit; of 200 uniform random starts {cnt[0]} end on the orbit, {cnt[1]} at x^e")
    assert cnt[0] >= 150 and cnt[1] >= 1

    # --- (4) the equilibrium keeps its own basin (local stability): starts near x^e, and the empty network, converge ---
    for z in ([1.05 * v for v in XE], [0.0] * n):
        z, dmax, dmin, lo, hi = I.run(z, 3000.0, 10.0, dt=0.004, rk4=True)
        assert dmax < 1e-8, dmax

    # --- (5) numpy Euler with major.py (third code) ---
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from major import Net
    N = Net([-1, 0, 0, 2, 1], [0, 1, 2, 1, 3], [0, .02, .98, 1, 1], G, V, W, XB, 1.0)
    assert np.allclose(N.F(np.array(xorb)), F(xorb), atol=1e-12) and np.allclose(N.xe, XE)
    assert sum((N.tail == u).sum() > 1 for u in set(N.tail[N.tail >= 0])) == 1
    xx, tt, za, h = np.array(xorb), [], [], N.dt
    for s in range(int(600 / h)):
        xx = np.clip(xx + h * N.F(xx), 0, N.xbar)
        if s % 10 == 0: tt.append(s * h); za.append(xx[A])
    pe = np.diff(crossings(tt, za))
    print(f"Euler (major.py, dt={h:.5f}) periods {pe.round(3)}")
    assert len(pe) >= 4 and np.abs(pe - P0).max() < 0.2 and np.abs(xx - N.xe).max() > 5.0
    print(f"period {P0:.4f}   ALL ASSERTS PASSED")
