"""FIFO network model (node-level splits, see ../PROOFS.md): vector field F, an Euler integrator and random
acyclic test networks. Used by certE.py and cex.py."""
import sys
import numpy as np


class Net:
    def __init__(self, tail, head, beta, g, v, w, xbar, d):
        self.tail, self.head, self.beta = np.array(tail), np.array(head), np.array(beta, float)
        self.g, self.v, self.w, self.xbar = (np.array(a, float) for a in (g, v, w, xbar))
        m = self.m = len(tail)
        self.ent = self.tail < 0
        nodes = sorted(set(self.head) | set(self.tail[~self.ent]))
        idx = {u: i for i, u in enumerate(nodes)}
        n = len(nodes)
        self.hi = np.array([idx[u] for u in self.head])                 # junction index of head
        self.ti = np.array([idx[u] if u >= 0 else 0 for u in self.tail])
        self.Ain = np.zeros((n, m)); self.Ain[self.hi, np.arange(m)] = 1
        self.out = np.zeros((n, m), bool); self.out[self.ti[~self.ent], np.arange(m)[~self.ent]] = True
        self.bsafe = np.where(self.ent, 1.0, self.beta)
        lo, hi = np.zeros(m), self.xbar.copy()
        for _ in range(80):
            mid = (lo + hi) / 2; up = self.dem(mid) < self.sup(mid)
            lo = np.where(up, mid, lo); hi = np.where(up, hi, mid)
        self.xcrit, self.cap = lo, self.dem(lo)
        B = np.zeros((m, m))
        for l in range(m):
            if not self.ent[l]:
                B[l, self.head == self.tail[l]] = self.beta[l]
        dd = np.where(self.ent, d, 0.0)
        self.d = dd; self.fe = np.linalg.solve(np.eye(m) - B, dd)
        assert (self.fe < self.cap).all(), "not strictly feasible"
        self.xe = -np.log(1 - self.fe / self.g) / self.v
        assert (self.xe < self.xcrit).all()
        self.dt = 0.2 / max((self.g * self.v).max(), self.w.max()) / 3

    def dem(self, x): return self.g * (1 - np.exp(-self.v * x))
    def sup(self, x): return np.maximum(self.w * (self.xbar - x), 0.0)

    def parts(self, x):
        D, S = self.dem(x), self.sup(x)
        Dv = self.Ain @ D                                               # demand into each junction
        mv = np.where(self.out, (S / self.bsafe)[None, :], np.inf).min(axis=1)
        y = np.minimum(Dv, mv)                                          # junction throughput
        fout = D * (y / np.maximum(Dv, 1e-300))[self.hi]
        return D, S, Dv, y, fout

    def F(self, x):
        D, S, Dv, y, fout = self.parts(x)
        fin = np.where(self.ent, np.minimum(self.d, S), self.beta * y[self.ti])
        return fin - fout

    def run(self, f, x, T, tol=1e-7):
        dt = self.dt
        for s in range(int(T / dt)):
            x = np.clip(x + dt * f(x), 0, self.xbar)
            if s % 2000 == 0 and np.abs(x - self.xe).max() < tol:
                return x, s * dt
        return x, T


def randnet(rng):
    n = int(rng.integers(3, 7))
    E = [(i, j) for i in range(n) for j in range(i + 1, n) if rng.random() < 0.7 for _ in range(int(rng.integers(1, 3)))]
    for u in range(n - 1):
        if not any(e[0] == u for e in E): E.append((u, u + 1))
    for u in range(1, n):
        if not any(e[1] == u for e in E): E.append((u - 1, u))
    L = [(-1, 0)] + [(-1, u) for u in range(1, n - 1) if rng.random() < 0.3] + E + [(n - 1, n)]
    m = len(L); tail = np.array([l[0] for l in L]); head = np.array([l[1] for l in L])
    beta = np.zeros(m)
    for u in range(n):
        o = np.nonzero(tail == u)[0]; wts = np.exp(rng.uniform(-3, 0, len(o))); beta[o] = wts / wts.sum()
    g = np.exp(rng.uniform(-1, 3, m)); v = np.exp(rng.uniform(-1, 1.5, m))
    w = np.exp(rng.uniform(-1, 1, m)); xbar = rng.uniform(2, 10, m)
    N0 = Net(tail, head, beta, g, v, w, xbar, 0.0)
    d = np.where(tail < 0, rng.uniform(0.2, 1.0, m), 0.0)
    # scale demand to a random fraction of the largest strictly feasible level
    Bm = np.zeros((m, m))
    for l in range(m):
        if tail[l] >= 0: Bm[l, head == tail[l]] = beta[l]
    fe = np.linalg.solve(np.eye(m) - Bm, d)
    d *= rng.uniform(0.5, 0.99) * (N0.cap / np.maximum(fe, 1e-12)).min()
    return Net(tail, head, beta, g, v, w, xbar, d)


