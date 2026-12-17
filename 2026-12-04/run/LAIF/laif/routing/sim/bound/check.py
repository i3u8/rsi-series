"""Numerical check of the bound for constant demand (README, "A proven bound for constant demand") on random layered DAGs.

Soft-min distance vector + Markovian logit splits + planned-flow virtual-queue prices (projected dual ascent).
Checks: (a) the price iteration reaches the optimum of P_theta (cvxpy, link-entropy form); (b) in a point-queue
simulation all queues empty and the number in system (= cost rate, Little) tends to sum tau x*; (c) the ratio to
the DSO lower bound OPT_C(G).  Run: python check.py [seed ...]
"""
import sys
import numpy as np
import cvxpy as cp
from scipy.optimize import linprog


def layered(R, K, rng, scale=1.0):
    nid = lambda i, j: i * K + j
    E = []
    for i in range(R):
        for j in range(K):
            for di, dj in ((0, 1), (1, 0), (1, 1)):
                if i + di < R and j + dj < K:
                    E.append((nid(i, j), nid(i + di, j + dj)))
    n, t = R * K, nid(R - 1, K - 1)
    tau = rng.uniform(1, 3, len(E))
    C = rng.uniform(1, 3, len(E))
    C[np.array([w for _, w in E]) == R * K - 1] = 10.0   # wide sink links, so the binding cuts are inside
    d = np.zeros(n)
    orig = rng.choice(t, size=min(4, t), replace=False)
    d[orig] = scale * rng.uniform(0.3, 1.0, len(orig))
    return n, t, np.array(E), tau, C, d   # node ids are a topological order


def logit(n, t, E, c, d, theta):
    """Soft-min potentials V (reverse topological), splits, planned link flows (forward)."""
    V = np.full(n, np.inf); V[t] = 0.0
    out = [[] for _ in range(n)]
    for k, (u, w) in enumerate(E):
        out[u].append(k)
    alpha = np.zeros(len(E))
    for v in range(n - 1, -1, -1):
        if v == t or not out[v]:
            continue
        z = np.array([c[k] + V[E[k, 1]] for k in out[v]])
        m = z.min()
        w = np.exp(-theta * (z - m))
        V[v] = m - np.log(w.sum()) / theta
        alpha[out[v]] = w / w.sum()
    y = d.copy(); x = np.zeros(len(E))
    for v in range(n):
        for k in out[v]:
            x[k] = y[v] * alpha[k]
            y[E[k, 1]] += x[k]
    return x, alpha, V


def p_theta(n, t, E, tau, C, d, theta, rho):
    x = cp.Variable(len(E), nonneg=True)
    cons, ent = [], 0
    for v in range(n):
        o = [k for k in range(len(E)) if E[k, 0] == v]
        i = [k for k in range(len(E)) if E[k, 1] == v]
        if v != t:
            cons.append(sum(x[k] for k in o) == d[v] + sum(x[k] for k in i))
            if o:
                y = sum(x[k] for k in o)
                ent += sum(cp.rel_entr(x[k], y) for k in o)
    cons.append(x <= rho * C)
    pr = cp.Problem(cp.Minimize(tau @ x + ent / theta), cons)
    pr.solve(solver=cp.CLARABEL)
    return x.value, pr.value


def lp_opt(n, t, E, tau, C, d):
    Aeq = np.zeros((n - 1, len(E))); b = np.zeros(n - 1); r = 0
    for v in range(n):
        if v == t:
            continue
        for k, (u, w) in enumerate(E):
            Aeq[r, k] += int(u == v) - int(w == v)
        b[r] = d[v]; r += 1
    res = linprog(tau, A_eq=Aeq, b_eq=b, bounds=list(zip(np.zeros(len(E)), C)), method="highs")
    assert res.status == 0
    return res.fun


def lp_opt_feasible(n, t, E, C, d):
    try:
        lp_opt(n, t, E, np.ones(len(E)), C, d); return True
    except AssertionError:
        return False


def prices(n, t, E, tau, C, d, theta, rho, s, iters):
    lam = np.zeros(len(E))
    for _ in range(iters):
        x, _, _ = logit(n, t, E, tau + lam, d, theta)
        lam = np.maximum(lam + s * (x - rho * C), 0.0)
    return lam, logit(n, t, E, tau + lam, d, theta)[0]


def queue_sim(n, t, E, tau, C, d, theta, rho, s, dt, steps, U, dem=None):
    """Point queues: a vehicle enters link e, travels tau_e, then waits in a FIFO queue served at C_e."""
    m = len(E); L = np.maximum(1, np.round(tau / dt).astype(int))
    pipe = [np.zeros(L[k]) for k in range(m)]
    q = np.zeros(m); lam = np.zeros(m)
    out = [[k for k in range(m) if E[k, 0] == v] for v in range(n)]
    insys = []
    _, alpha, _ = logit(n, t, E, tau + lam, d, theta)
    for step in range(steps):
        if dem is not None:
            d = dem(step)                                  # piecewise constant demand (tracking check)
        if step % U == 0:
            x, alpha, _ = logit(n, t, E, tau + lam, d, theta)
            lam = np.maximum(lam + s * (x - rho * C), 0.0)
        arr = d * dt                                       # arrivals at nodes this step
        for k in range(m):
            q[k] += pipe[k][-1]
            pipe[k] = np.roll(pipe[k], 1); pipe[k][0] = 0.0
            served = min(q[k], C[k] * dt)
            q[k] -= served
            arr[E[k, 1]] += served
        for v in range(n):
            if v != t and arr[v] > 0:
                for k in out[v]:
                    pipe[k][0] += arr[v] * alpha[k]
        insys.append(sum(p.sum() for p in pipe) + q.sum())
    return np.array(insys), q


def main(seeds, scale):
    theta, rho = 5.0, 0.95
    for seed in seeds:
        rng = np.random.default_rng(seed)
        n, t, E, tau, C, d0 = layered(4, 4, np.random.default_rng(seed))
        lo, hi = 0.0, 50.0                    # largest demand multiple that fits under rho C
        for _ in range(40):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if lp_opt_feasible(n, t, E, rho * C, mid * d0) else (lo, mid)
        d = scale * lo * d0                   # scale = fraction of the largest feasible multiple
        xs, val = p_theta(n, t, E, tau, C, d, theta, rho)
        s = 0.05
        lam, x = prices(n, t, E, tau, C, d, theta, rho, s, 20000)
        assert np.all(x <= rho * C + 1e-3), (seed, (x - rho * C).max())
        assert np.abs(x - xs).max() < 1e-3, (seed, np.abs(x - xs).max())
        opt = lp_opt(n, t, E, tau, C, d)
        dt, U = 0.05, 4
        ins, q = queue_sim(n, t, E, tau, C, d, theta, rho, s, dt, 40000, U)
        tail = ins[-4000:].mean()
        assert q.max() < 1e-6, (seed, q.max())
        assert abs(tail - tau @ x) / (tau @ x) < 0.03, (seed, tail, tau @ x)
        print(f"seed {seed}: |x-x*| {np.abs(x - xs).max():.1e}, cost rate sim {tail:.3f} vs tau.x* {tau @ x:.3f}, "
              f"DSO bound {opt:.3f}, ratio {tail / opt:.3f}, binding {(lam > 1e-6).sum()}, max price {lam.max():.2f}, max queue {q.max():.1e}")


if __name__ == "__main__":
    main([int(a) for a in sys.argv[2:]] or [0, 1, 2], float(sys.argv[1]) if len(sys.argv) > 1 else 1.0)
