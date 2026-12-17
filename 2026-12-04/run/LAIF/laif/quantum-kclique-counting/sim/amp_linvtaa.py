"""Exact simulation of the linear variable-time amplitude amplifier LinVTAA (README, Lemma 7).

A variable-time algorithm U with dyadic stopping times t_i = 2^i is described by its stage-wise splits of the
alive mass into rejected / accepted / still alive. The staged construction of [9] (as in [5, Alg. 5.2-5.3])
amplifies the non-rejected part at stage i whenever its estimated probability b_i is below eta/18 (to
(2k+1)^2 b_i in [eta/18, eta/2], linear regime), and at the first stage with A b_i / Phi <= eta/2 (Phi = nominal
factor so far) amplifies by the remaining factor A/Phi: the least odd N with Phi N^2 >= A plus a calibration coin
A/(Phi N^2), so that the nominal factor is exactly A. After that stage the remaining
branches run on without amplification (variable-time tail).

Amplitude amplification on the 2-dimensional span of the non-rejected and rejected components is exact:
b -> sin^2((2k+1) asin sqrt(b)), with the non-rejected component (accepted + alive) rescaled uniformly.

Checks (asserts), over random instances with A p <= eta/4:
  (1) calibration: accepted probability of U' / (A p) in [1 - 2 n eta, 1 + 2 n eta]   (exact estimates)
      and its expectation over noisy estimates (constant-factor errors, wild with prob delta) within O(n(eta+delta))
  (2) outcome preservation: accepted mass of U' split over stopping stages proportional to that of U
  (3) l2 time: T2(U')^2 <= C * (A/eta) * n * T2(U)^2 with C = 64, and the prefix time <= 8 sqrt(A n/eta) T2(U)
      (estimation cost not simulated; it adds a factor O(n log(1/delta)/sqrt(eta)) to the prefix, see the proof of Lemma 7(d))
Run: .conda/bin/python -I amp_linvtaa.py   (1 core, seconds)
"""
import math, random


def instance(rng, n):
    """stage splits (rej, acc) of the alive mass; the last stage closes everything."""
    st = []
    for i in range(n):
        if i == n - 1:
            a = rng.random() * 1e-3
            st.append((1 - a, a))
        else:
            r = rng.random() ** rng.choice([1, 3, 6])          # skewed: some stages reject much, some little
            a = rng.random() * 1e-3 * rng.random()
            st.append((r * (1 - a), a))
    return st


def plain(st):
    alive, acc, accs, T2sq = 1.0, 0.0, [], 0.0
    for i, (r, a) in enumerate(st):
        t = 2.0 ** (i + 1)
        T2sq += alive * (r + a) * t * t
        accs.append(alive * a); acc += alive * a
        alive *= (1 - r - a)
    return acc, accs, math.sqrt(T2sq)


def linvtaa(st, A, eta, rng, noise=0.0, delta=0.0, sat=False):
    """returns accepted prob, per-stage accepted masses, T2 of the output, prefix time.
    sat=True is LinVTAA+ (README, Lemma 8): saturate (accept with prob eta/64, stop) once the estimate of A*P/Phi
    exceeds eta/16, where P is the accepted mass so far; valid for every p."""
    R, P, L = 0.0, 0.0, 1.0          # rejected, accepted, alive masses
    Pst = []                          # accepted mass per origin stage (scaled along)
    Phi, cost, done, tprev = 1.0, 0.0, False, 0.0
    tail_stop = []                    # (prob, extra time after prefix) for the tail
    prefix = None
    for i, (r, a) in enumerate(st):
        t = 2.0 ** (i + 1)
        if done:                      # variable-time tail: no more amplification
            tail_stop.append((L * (r + a), t - tstar))
            P += L * a; Pst.append(L * a); L *= (1 - r - a); continue
        cost += t - tprev; tprev = t
        R += L * r; P += L * a; Pst.append(L * a); L *= (1 - r - a)
        if sat:
            Pt = P * (2 ** rng.uniform(-1, 1)) if noise else P
            if A * Pt / Phi > eta / 16:
                return eta / 64, None, cost, cost
        b = P + L
        bt = b
        if noise:                     # estimate: within factor 2, or wild with prob delta
            bt = b * (2 ** rng.uniform(-1, 1)) if rng.random() > delta else b * 10 ** rng.uniform(-3, 3)
        cap = A * bt / Phi <= eta / 2            # the remaining factor A/Phi keeps the linear regime
        if cap or bt <= eta / 18:
            if cap:                               # smallest odd N reaching A, then a calibration coin
                N = 1
                while Phi * N * N < A: N += 2
                coin = A / (Phi * N * N)
                done = True
            else:                                 # standard staged step: N^2 bt in [eta/18, eta/2], below the cap
                N = 1
                while N * N * bt < eta / 18: N += 2
                coin = 1.0
            # coin moves a (1-coin) fraction of the non-rejected mass to rejected
            P *= coin; L *= coin; Pst = [x * coin for x in Pst]; R = 1 - P - L
            b = P + L
            th = math.asin(math.sqrt(b)); nb = math.sin(N * th) ** 2
            s = nb / b if b > 0 else 0.0
            P *= s; L *= s; Pst = [x * s for x in Pst]; R = 1 - P - L
            cost *= N; Phi *= N * N
            if done:
                tstar, prefix = t, cost
    if not done:
        return None
    # stopping times of U': prefix for everything settled before t*, prefix + (t - t*) for the tail
    settled = 1 - sum(p for p, _ in tail_stop)
    T2sq = settled * prefix ** 2 + sum(p * (prefix + dt) ** 2 for p, dt in tail_stop)
    return P, Pst, math.sqrt(T2sq), prefix


def main():
    rng = random.Random(11)
    worst_cal, worst_t2, worst_pre, n_ok = 0.0, 0.0, 0.0, 0
    for trial in range(3000):
        n = rng.randint(3, 16)
        st = instance(rng, n)
        p, accs, T2 = plain(st)
        if p <= 0: continue
        eta = rng.choice([0.05, 0.02, 0.01])
        A = (eta / 4) / p * rng.choice([1.0, 0.3, 0.05])
        if A < 1: continue
        out = linvtaa(st, A, eta, rng)
        assert out is not None, "cap not reached with exact estimates"
        P, Pst, T2p, pre = out
        ratio = P / (A * p)
        assert abs(ratio - 1) <= 2 * n * eta, (trial, ratio, n, eta)
        for x, y in zip(Pst, accs):                       # outcome preservation
            assert abs(x - ratio * A * y) <= 1e-9 * max(1e-300, ratio * A * y) + 1e-15
        assert T2p ** 2 <= 64 * (A / eta) * n * T2 ** 2, (trial, T2p, T2)
        assert pre <= 8 * math.sqrt(A * n / eta) * T2, (trial, pre, T2)
        worst_cal = max(worst_cal, abs(ratio - 1) / (n * eta))
        worst_t2 = max(worst_t2, T2p ** 2 / ((A / eta) * n * T2 ** 2))
        worst_pre = max(worst_pre, pre / (math.sqrt(A * n / eta) * T2))
        n_ok += 1
    print(f"exact estimates: {n_ok} instances; max |ratio-1|/(n eta) = {worst_cal:.3f}, "
          f"max T2'^2/((A/eta) n T2^2) = {worst_t2:.2f}, max prefix/(sqrt(A n/eta) T2) = {worst_pre:.2f}")
    # noisy estimates: expected calibration
    for delta in (0.0, 0.01):
        devs = []
        for trial in range(400):
            n = rng.randint(4, 12)
            st = instance(rng, n)
            p, accs, T2 = plain(st)
            eta = 0.02
            A = (eta / 4) / p
            if A < 1: continue
            vals = []
            for rep in range(200):
                out = linvtaa(st, A, eta, rng, noise=1.0, delta=delta)
                vals.append(0.0 if out is None else out[0] / (A * p))
            m = sum(vals) / len(vals)
            devs.append((abs(m - 1), n))
            assert abs(m - 1) <= 2 * n * eta + 8 * n * delta + 0.05, (trial, m, n, delta)
        print(f"noisy estimates, delta={delta}: max |E[ratio]-1| = {max(d for d, _ in devs):.3f} "
              f"(bound 2 n eta + 8 n delta at n<=12: {2*12*0.02 + 8*12*delta:.2f})")
    print("all amp_linvtaa checks passed")


if __name__ == "__main__":
    main()
