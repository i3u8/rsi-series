"""Theorem 5 (README): diamonds with proportional bundle links, phi_i(x) = beta_i psi(x / beta_i).
Random instances (entry chain of 1 to 3 links, 2 to 5 bundle links, one exit link, random supplies, demand
strictly feasible): checks the identity (Q + u_i)' = I_1 - r z_i and Step 1 of the proof at random states, and
convergence to x^e from several initial states; counts the instances without a Theorem 2 certificate.  Run: python diamond.py [nets] [seed]"""
import os, sys
os.environ["OMP_NUM_THREADS"] = "1"
import numpy as np
from major import Net
from certE import certificate


def instance(rng):
    n, k = int(rng.integers(1, 4)), int(rng.integers(2, 6))
    L = [(-1, 0)] + [(l - 1, l) for l in range(1, n)] + [(n - 1, n)] * k + [(n, n + 1)]
    m = len(L); tail = np.array([a for a, b in L]); head = np.array([b for a, b in L])
    bun = np.arange(n, n + k)
    beta = np.ones(m); beta[0] = 0; wts = np.exp(rng.uniform(-3, 0, k)); beta[bun] = wts / wts.sum()
    g = np.exp(rng.uniform(-1, 3, m)); v = np.exp(rng.uniform(-1, 1.5, m))
    g0, v0 = np.exp(rng.uniform(-1, 3)), np.exp(rng.uniform(-1, 1.5))        # psi(u) = g0 (1 - exp(-v0 u))
    g[bun], v[bun] = beta[bun] * g0, v0 / beta[bun]
    w = np.exp(rng.uniform(-1.5, 1, m)); xbar = rng.uniform(1, 10, m)
    N0 = Net(tail, head, beta, g, v, w, xbar, 0.0)
    fe1 = np.where(np.isin(np.arange(m), bun), beta, 1.0)                     # equilibrium flows for d = 1
    d = rng.uniform(0.5, 0.97) * (N0.cap / fe1).min()
    return Net(tail, head, beta, g, v, w, xbar, d), n, bun


def check_identity(N, n, bun, rng, ns=300):
    d = N.d[0]; ue = N.xe[bun[0]] / N.beta[bun[0]]
    assert np.allclose(N.xe[bun] / N.beta[bun], ue)                       # common equilibrium content per split
    for _ in range(ns):
        x = rng.uniform(0, 1, N.m) * N.xbar
        F = N.F(x); Q1 = F[:n].sum()
        u = x[bun] / N.beta[bun]; z = N.dem(x)[bun] / N.beta[bun]
        D = N.dem(x)[bun].sum(); sc = N.sup(x)[-1]
        r = min(1.0, sc / D) if D > 0 else 1.0
        I1 = min(d, N.sup(x)[0])
        lhs = Q1 + F[bun] / N.beta[bun]
        assert np.allclose(lhs, I1 - r * z, atol=1e-9), (lhs, I1 - r * z)
        # Step 1 (with x_c at most critical, as on the limit set): the leader has r z_i >= d, strictly if u_i > u^e
        if x[-1] <= N.xcrit[-1]:
            i = int(np.argmax(u))
            assert r * z[i] >= d - 1e-12 and (u[i] <= ue + 1e-12 or r * z[i] > d)


if __name__ == "__main__":
    nets = int(sys.argv[1]) if len(sys.argv) > 1 else 30; seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    rng = np.random.default_rng(seed); runs = 0; nocert = 0
    for it in range(nets):
        N, n, bun = instance(rng)
        assert (N.fe < N.cap).all() and (N.fe > 0).all()
        check_identity(N, n, bun, rng)
        nocert += certificate(N) is None
        starts = [N.xbar * .999, np.zeros(N.m)] + [N.xbar * rng.integers(0, 2, N.m) * .999 for _ in range(2)]
        for x0 in starts:
            x, t = N.run(N.F, x0.copy(), 20000)
            assert np.abs(x - N.xe).max() < 1e-6, (it, np.abs(x - N.xe).max())
            runs += 1
    print(f"{nets} proportional diamonds, identity and Step 1 at {300 * nets} states, {runs} runs converge to x^e;"
          f" no Theorem 2 certificate for {nocert}")
