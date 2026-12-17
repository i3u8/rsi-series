"""Fast simulator (numba, single thread) for the FIFO link model of major.py, plus a kappa-parametrized
instance builder.  phi_l(x) = g (1 - exp(-v x)),  s_l(x) = w (xbar - x).
Self-check: python sim.py   (compares the vector field with major.Net.F on random single-diverge networks)."""
import os
os.environ.setdefault("OMP_NUM_THREADS", "1"); os.environ.setdefault("NUMBA_NUM_THREADS", "1")
import sys, math
import numpy as np
from numba import njit

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)


@njit(cache=True)
def field(x, tail, head, beta, g, v, w, xbar, d, nj, out, D, mv):
    """out[:] = F(x).  tail[l] = -1 for an entry; junction ids 0..nj-1; a junction without out-link is a sink."""
    m = x.shape[0]
    for j in range(nj):
        D[j] = 0.0; mv[j] = np.inf
    for l in range(m):
        D[head[l]] += g[l] * (1.0 - math.exp(-v[l] * x[l]))
        if tail[l] >= 0:
            s = max(w[l] * (xbar[l] - x[l]), 0.0) / beta[l]
            if s < mv[tail[l]]: mv[tail[l]] = s
    for l in range(m):
        h = head[l]
        y = min(D[h], mv[h])
        fo = g[l] * (1.0 - math.exp(-v[l] * x[l])) * (y / D[h] if D[h] > 1e-300 else 1.0)
        if tail[l] < 0:
            fi = min(d[l], max(w[l] * (xbar[l] - x[l]), 0.0))
        else:
            t = tail[l]
            fi = beta[l] * min(D[t], mv[t])
        out[l] = fi - fo


@njit(cache=True)
def simulate(x0, tail, head, beta, g, v, w, xbar, d, nj, xe, dt, nsteps, nrec, rk4):
    """Integrate; returns final x, and over the last nrec steps: max and min of |x - xe|_inf, and min/max per link."""
    m = x0.shape[0]
    x = x0.copy(); k1 = np.zeros(m); k2 = np.zeros(m); k3 = np.zeros(m); k4 = np.zeros(m); tmp = np.zeros(m)
    D = np.zeros(nj); mv = np.zeros(nj)
    dmax = 0.0; dmin = 1e300
    lo = np.full(m, 1e300); hi = np.full(m, -1e300)
    for s in range(nsteps):
        field(x, tail, head, beta, g, v, w, xbar, d, nj, k1, D, mv)
        if rk4:
            for i in range(m): tmp[i] = x[i] + 0.5 * dt * k1[i]
            field(tmp, tail, head, beta, g, v, w, xbar, d, nj, k2, D, mv)
            for i in range(m): tmp[i] = x[i] + 0.5 * dt * k2[i]
            field(tmp, tail, head, beta, g, v, w, xbar, d, nj, k3, D, mv)
            for i in range(m): tmp[i] = x[i] + dt * k3[i]
            field(tmp, tail, head, beta, g, v, w, xbar, d, nj, k4, D, mv)
            for i in range(m): x[i] += dt / 6.0 * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i])
        else:
            for i in range(m): x[i] += dt * k1[i]
        for i in range(m):
            if x[i] < 0.0: x[i] = 0.0
            if x[i] > xbar[i]: x[i] = xbar[i]
        if s >= nsteps - nrec:
            e = 0.0
            for i in range(m):
                a = abs(x[i] - xe[i])
                if a > e: e = a
                if x[i] < lo[i]: lo[i] = x[i]
                if x[i] > hi[i]: hi[i] = x[i]
            if e > dmax: dmax = e
            if e < dmin: dmin = e
    return x, dmax, dmin, lo, hi


class Inst:
    """Network from (tail, head) with junction ids; beta on non-entries; d on entries;
    kappa = capacity / f^e, rho = g / capacity (> 1), v, w per link.  xbar = xcrit + capacity / w."""
    def __init__(self, tail, head, beta, d, kappa, rho, v, w):
        self.tail = np.array(tail, np.int64); self.head = np.array(head, np.int64); m = self.m = len(tail)
        self.nj = int(max(self.head.max(), self.tail.max()) + 1)
        self.beta = np.where(self.tail < 0, 1.0, np.array(beta, float))
        self.d = np.where(self.tail < 0, np.array(d, float), 0.0)
        B = np.zeros((m, m))
        for l in range(m):
            if self.tail[l] >= 0: B[l, self.head == self.tail[l]] = self.beta[l]
        self.fe = np.linalg.solve(np.eye(m) - B, self.d)
        assert (self.fe > 0).all()
        self.kappa = np.array(kappa, float); rho = np.array(rho, float)
        assert (self.kappa > 1).all() and (rho > 1).all()
        self.cap = self.kappa * self.fe; self.g = rho * self.cap
        self.v = np.array(v, float); self.w = np.array(w, float)
        self.xcrit = -np.log(1 - 1 / rho) / self.v
        self.xbar = self.xcrit + self.cap / self.w
        self.xe = -np.log(1 - self.fe / self.g) / self.v
        self.xi = self.xbar - self.fe / self.w                  # heavy threshold
        self.dt = 0.2 / max((self.g * self.v).max(), self.w.max())
        for u in set(self.tail[self.tail >= 0]):
            assert abs(self.beta[self.tail == u].sum() - 1) < 1e-12

    def args(self):
        return (self.tail, self.head, self.beta, self.g, self.v, self.w, self.xbar, self.d, self.nj)

    def F(self, x):
        out = np.zeros(self.m)
        field(np.asarray(x, float), *self.args(), out, np.zeros(self.nj), np.zeros(self.nj))
        return out

    def run(self, x0, T, Trec=0.0, dt=None, rk4=False):
        dt = dt or self.dt
        return simulate(np.asarray(x0, float), *self.args(), self.xe, dt, int(T / dt), int(Trec / dt), rk4)

    def ndiv(self):
        return sum((self.tail == u).sum() > 1 for u in set(self.tail[self.tail >= 0]))


if __name__ == "__main__":
    from major import Net
    rng = np.random.default_rng(0)
    # cross-check with major.py on the diamond family and on a chain-diamond
    for it in range(200):
        tail = [-1, 0, 0, 1, -1]; head = [0, 1, 1, 2, 1]
        ba = rng.uniform(.05, .95)
        I = Inst(tail, head, [1, ba, 1 - ba, 1, 1], [1, 0, 0, 0, rng.uniform(.1, 2)], np.exp(rng.uniform(.02, 2, 5)),
                 1 + np.exp(rng.uniform(-2, 2, 5)), np.exp(rng.uniform(-1, 1, 5)), np.exp(rng.uniform(-2, 1, 5)))
        N = Net(tail, head, np.where(I.tail < 0, 0, I.beta), I.g, I.v, I.w, I.xbar, I.d)
        assert np.allclose(N.fe, I.fe) and np.allclose(N.xe, I.xe) and np.allclose(N.cap, I.cap, rtol=1e-9)
        assert np.abs(I.F(I.xe)).max() < 1e-11
        for _ in range(20):
            x = I.xbar * rng.uniform(0, 1, I.m)
            assert np.allclose(N.F(x), I.F(x), atol=1e-11), (N.F(x), I.F(x))
    print("sim.py: field agrees with major.Net.F on 200 random nets x 20 points; F(xe)=0")
