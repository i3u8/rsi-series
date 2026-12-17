"""Theorem 3 (PROOFS.md, Section 7): parallel-path networks with u = kappa. Exact simulation, every step of the
proof asserted at all phase boundaries (all quantities are piecewise linear, the bounds affine):
  (a) exit_j <= c_j, V non-decreasing
  (b) c_j W_j <= Psi_j <= numax_j W_j + P_j
  (c) idle at theta on path j  =>  label_j(theta - T_j) <= m_j T_j
  (d) Lemma X: V <= g^(m-1) (numax L + P) + h (g^(m-1)-1)/(g-1)
  (e) V <= B0 + u D
Usage: check_parallel.py seed N [T]"""
import sys, random, bisect
from fractions import Fraction as F
from ide_sim import Sim, FIG4


def build(paths):
    """paths: list of lists of (tau, nu). Returns edges, per-path edge index lists."""
    edges, idx = [], []
    for j, p in enumerate(paths):
        ids = []
        for k, (tau, nu) in enumerate(p):
            a = "s" if k == 0 else "p%d_%d" % (j, k)
            b = "t" if k == len(p) - 1 else "p%d_%d" % (j, k + 1)
            ids.append(len(edges)); edges.append((a, b, tau, nu))
        idx.append(ids)
    return edges, idx


def check(paths, tiebreak, T):
    edges, idx = build(paths)
    m = len(paths)
    c = [min(F(nu) for _, nu in p) for p in paths]
    Tj = [sum(F(tau) for tau, _ in p) for p in paths]
    u = sum(c)
    numax = max(F(nu) for p in paths for _, nu in p)
    P = sum(F(tau) * F(nu) for p in paths for tau, nu in p)
    Pj = [sum(F(tau) * F(nu) for tau, nu in p) for p in paths]
    D, cmin = max(Tj), min(c)
    K1 = max(len(p) * t for p, t in zip(paths, Tj))
    g, h = 1 + numax / cmin, numax * D + P
    geo = (g ** (m - 1) - 1) / (g - 1)
    lemX = lambda L: g ** (m - 1) * (numax * L + P) + h * geo
    B = lemX(K1) + u * D
    S = Sim(edges, "t", {"s": u}, tiebreak)
    W = lambda q, j: sum(q[i] / S.E[i][3] for i in idx[j])
    psi = [F(0)] * m
    times, qs, idle = [], [], []
    Vprev, maxV, n = F(0), F(0), 0
    while S.theta < T and n < 20000:
        n += 1
        th, q = S.theta, tuple(S.q)
        ex = [S.arr_rate(idx[j][-1])[0] for j in range(m)]
        lab = [Tj[j] + W(q, j) for j in range(m)]
        L, V = min(lab), sum(psi)
        assert V == S.volume() and V >= Vprev                      # (a)
        for j in range(m):
            assert ex[j] <= c[j]                                   # (a)
            assert c[j] * W(q, j) <= psi[j] <= numax * W(q, j) + Pj[j]   # (b)
        assert V <= lemX(L), (paths, float(th))                    # (d)
        assert V <= B                                              # (e)
        times.append(th); qs.append(q)
        S.step(F(T))
        x = S.log[-1][2]
        for j in range(m):
            assert x[idx[j][0]] == 0 or lab[j] == L                # IDE at s
            psi[j] += (S.theta - th) * (x[idx[j][0]] - ex[j])
            if ex[j] < c[j]:
                idle.append((j, th, S.theta))
        Vprev, maxV = V, max(maxV, V)
        S.log = S.log[-1:]
    times.append(S.theta); qs.append(tuple(S.q))

    def q_at(t):  # queues are linear between phase boundaries
        k = bisect.bisect_right(times, t) - 1
        if k >= len(times) - 1:
            return qs[-1]
        lam = (t - times[k]) / (times[k + 1] - times[k])
        return tuple(a + lam * (b - a) for a, b in zip(qs[k], qs[k + 1]))

    for j, t0, t1 in idle:                                          # (c)
        for t in [t0, t1] + [s + Tj[j] for s in times if t0 < s + Tj[j] < t1]:   # every shifted phase boundary
            if t >= Tj[j]:
                assert Tj[j] + W(q_at(t - Tj[j]), j) <= len(paths[j]) * Tj[j], (paths, j, float(t))
    return maxV, B, n


if __name__ == "__main__":
    seed, N = int(sys.argv[1]), int(sys.argv[2])
    T = int(sys.argv[3]) if len(sys.argv) > 3 else 200
    # Figure 4 of [2] (README) as a parallel-path network
    mv, B, n = check([[(1, 2), (1, 1)], [(1, 2), (1, 1), (1, 1)]], "first", 400)
    assert B == 94 and mv < 8
    print("Fig. 4: max V = %.4f, bound B = %s" % (mv, B))
    rng = random.Random(seed)
    worst = 0
    for it in range(N):
        paths = [[(F(rng.randint(1, 6), rng.choice([1, 2])), rng.randint(1, 4)) for _ in range(rng.randint(1, 4))]
                 for _ in range(rng.randint(2, 4))]
        mv, B, n = check(paths, rng.choice(["first", "last", "prop"]), T)
        worst = max(worst, mv / B)
    print("seed %d: %d instances OK, max V/B = %.4f" % (seed, N, worst))
