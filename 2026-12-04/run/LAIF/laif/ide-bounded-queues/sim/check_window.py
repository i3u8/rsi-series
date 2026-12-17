"""Theorem 3b (PROOFS.md, Section 8.3): parallel paths whose inflow obeys only the window bound
G(b) - G(a) <= kappa (b - a) + C. Exact simulations with on/off inflow at the largest rate up to gbar that the window
bound allows, switched on only while a state rule holds (unique active first edge, coin flip, or small source label). Asserts at every
sample time b the steps of Lemma Y and the final bound B3b:
(F) a path that idles in (b - dt, b] has Psi_j(b) <= K0 + gbar dt;
(Y1) for every threshold K with I = {i : Psi_i(b) > K} nonempty, tau = max_{i in I} theta_i and no path of I
     idling in (tau, b]: c_I (b - tau) <= sum_{i not in I} Psi_i(b) + (M_b - V(b))
(Y2) the path i* in I fed last satisfies Psi_{i*}(b) <= nubar (T_j + Psi_j(b)/c_j + (b - tau)) + P_{i*}
     for every path j.
M_b is the sampled max of V on [0, b], raised by gbar*dt to cover the true max between samples."""
import sys, random
from fractions import Fraction as F

from ide_sim import Sim
from check_chain import par_block, rand_paths


def rules(rng):
    def r_strict(S, lab, first):   # on only when a unique first edge is active
        act = [k for k in first if S.E[k][2] + S.q[k] / S.E[k][3] + lab[S.E[k][1]] == lab["s"]]
        return len(act) == 1

    def r_rand(S, lab, first):
        return rng.random() < 0.5

    def r_low(S, lab, first):       # on only when the source label is small
        return lab["s"] <= 2 * min(S.E[k][2] for k in first) + 1
    return {"strict": r_strict, "rand": r_rand, "low": r_low}


def transit(S, i):  # volume that has left the queue of edge i but not yet its head
    th, tau, h = S.theta, S.E[i][2], S.hist[i]
    tot = F(0)
    for k, (st, r) in enumerate(h):
        en = h[k + 1][0] if k + 1 < len(h) else th
        lo, hi = max(st, th - tau), min(en, th)
        if hi > lo:
            tot += r * (hi - lo)
    return tot


def run(paths, kappa, gbar, C, rule, T, dt):
    E = [(x, "t" if y == "w1" else y, t, nu) for x, y, t, nu in par_block(0, paths)]
    S = Sim(E, "t", {"s": 0}, "first")
    m = len(paths)
    idx, k = [], 0
    for p in paths:
        idx.append(list(range(k, k + len(p)))); k += len(p)
    first = [ix[0] for ix in idx]
    c = [min(nu for _, nu in p) for p in paths]
    Tp = [sum(t for t, _ in p) for p in paths]
    Pp = [sum(t * nu for t, nu in p) for p in paths]
    nubar, cmin, D, P = max(nu for p in paths for _, nu in p), min(c), max(Tp), sum(Pp)
    K0 = max(nubar * (len(p) - 1) * Tp[j] + Pp[j] + gbar * Tp[j] for j, p in enumerate(paths))
    delta = 2 * C + kappa * D
    Ks = [K0]
    for _ in range(m - 1):
        Ks.append(max(Ks[-1], nubar * (D + K0 / cmin + ((m - 1) * Ks[-1] + delta) / cmin) + P))
    B3b = m * Ks[-1] + delta
    G, th, low, Mb, peak = F(0), F(0), F(0), F(0), F(0)
    last = [F(-1)] * m  # last feed time theta_i (-1: never fed)
    idle_end = [F(-1)] * m  # end of the last sample window in which path j idled
    checks = 0
    while th < T:
        lab = S.labels()
        rate = min(gbar, kappa + (low + C - (G - kappa * th)) / dt)  # largest rate the window bound allows
        S.u["s"] = rate if rate > 0 and rule(S, lab, [ix[0] for ix in idx]) else F(0)
        idle = []
        for j in range(m):  # exit rate in (th, th+dt] is the queue-leaving rate of the last edge tau earlier
            i = idx[j][-1]; tau_l = S.E[i][2]; h = S.hist[i]; lo, hi = th - tau_l, th + dt - tau_l
            assert dt <= tau_l and h[0][0] <= lo
            idle.append(any(r < c[j] and min(hi, h[k + 1][0] if k + 1 < len(h) else hi) > max(lo, st)
                            for k, (st, r) in enumerate(h)))
        S.run(th + dt)
        G += S.u["s"] * dt; th += dt; low = min(low, G - kappa * th)
        lg = S.log
        for n, (st, q, x) in enumerate(lg):
            en = lg[n + 1][0] if n + 1 < len(lg) else th
            for j in range(m):
                if x[first[j]] > 0 and en > st:
                    last[j] = max(last[j], en)
        S.log = S.log[-1:]
        V = G - S.arrived
        Psi = [sum(S.q[i] + transit(S, i) for i in idx[j]) for j in range(m)]
        assert sum(Psi) == V, (sum(Psi), V)
        Mb = max(Mb, V); peak = max(peak, V)
        for j in range(m):
            if idle[j]:
                idle_end[j] = th
                assert Psi[j] <= K0 + gbar * dt, "F"
        slack = Mb + gbar * dt - V
        for K in sorted(set(Psi)):
            I = [i for i in range(m) if Psi[i] > K]
            if not I:
                continue
            tau = max(last[i] for i in I)
            istar = max(I, key=lambda i: last[i])
            assert tau >= 0
            if all(idle_end[i] <= tau for i in I):
                assert sum(c[i] for i in I) * (th - tau) <= sum(Psi[i] for i in range(m) if i not in I) + slack, "Y1"
                checks += 1
            for j in range(m):
                assert Psi[istar] <= nubar * (Tp[j] + Psi[j] / c[j] + (th - tau)) + Pp[istar], "Y2"
    assert peak <= B3b, (peak, B3b)
    return peak, B3b, checks, G > 0


if __name__ == "__main__":
    seed, N, T = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    rng = random.Random(seed)
    tot, nfed, nruns = 0, 0, 0
    for it in range(N):
        kappa = rng.randint(2, 4)
        parts = sorted(rng.sample(range(1, kappa), rng.randint(1, min(2, kappa - 1))))
        bott = [b - a for a, b in zip([0] + parts, parts + [kappa])]
        paths = rand_paths(rng, bott)
        gbar = kappa * rng.choice([F(3, 2), 2, 3])
        C = F(rng.randint(0, 4))
        for name, rule in rules(rng).items():
            pk, B, n, fed = run(paths, kappa, gbar, C, rule, T, F(1, 4))
            tot += n; nfed += fed; nruns += 1
            print(it, name, len(paths), "peak %.2f" % pk, "B3b %.3g" % B, "checks", n, flush=True)
    assert 3 * nfed >= 2 * nruns   # the unique-edge rule never switches on when two first edges tie from the start
    print("all asserts passed; Y1 checks:", tot, "; runs with inflow:", nfed, "of", nruns)
