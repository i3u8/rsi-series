"""Winner-take-all with A inhibitors that read the number of firing outputs, without history period.

Network F_{n,A,s,ts,g} (model of arXiv:1904.12591, Section 2; f(x) = 1/(1+exp(-x)); symmetric, A inhibitors):
  a_1 fires iff at least one output fired, a_j (j >= 2) iff at least 8^(s^(j-1)) outputs fired.
  A firing output keeps firing with probability 1 - 1/(2 ts) after a_1 alone and 2^-(s^(l-1)) after a_1..a_l;
  a silent output with firing input starts only when a_1 is silent.  For A = 2 this is the network of
  sqrt_time.py.  s is about (log2 n)^(1/A).
Part 1: ideal chain (threshold rules exact), ts = 1, n = 2^L, worst mean time over the tested inputs.
Part 2: neuron-level simulation for A = 3, n = 4096, s = 2.
Run: python many_inhibitors.py   (1 core, a few minutes)
"""
import csv
import math
import os
import numpy as np


def rates(A, s, ts):
    """sigma_l and thresholds: level l >= 2 has survival 2^-sigma_l and threshold 8^sigma_l; level 1 is weak."""
    sig = [None, None] + [s ** (l - 1) for l in range(2, A + 1)]
    return [None, 1 - 1 / (2 * ts)] + [2.0 ** -sig[l] for l in range(2, A + 1)], [None, 1] + [8 ** sig[l] for l in range(2, A + 1)]


def ideal(m, A, s, rng, ts=1, tmax=10 ** 6):
    """First t with exactly one firing output at t, ..., t+ts, from the configuration where nothing fires."""
    q, theta = rates(A, s, ts)
    k, level, streak = 0, 0, 0          # level = number of inhibitors that fire (they fire as a_1..a_level)
    for t in range(tmax):
        streak = streak + 1 if k == 1 else 0
        if streak == ts + 1:
            return t - ts
        kn = m if level == 0 else int(rng.binomial(k, q[level]))
        level = sum(1 for l in range(1, A + 1) if k >= theta[l])
        k = kn
    raise AssertionError("no convergence")


def sigm(x):
    return 1.0 / (1.0 + np.exp(-np.clip(x, -700, 700)))


def network(n, A, s, ts, x, y, a, g, steps, rng):
    """Neuron-level run; first t with a valid output configuration at t that is unchanged during t..t+ts."""
    _, theta = rates(A, s, ts)
    sig = [0, 0] + [s ** (l - 1) for l in range(2, A + 1)]
    w1 = math.log(2 * ts - 1)
    # weight of a_l on the outputs (as a positive amount of inhibition)
    c = [0.0, 2 * g, w1 + math.log(2 ** sig[2] - 1)] + [math.log(2 ** sig[l] - 1) - math.log(2 ** sig[l - 1] - 1) for l in range(3, A + 1)]
    m = int(x.sum())
    first, streak = None, 0
    for t in range(steps):
        k = int(y.sum())
        valid = (k == 1 and bool((y & x).any())) if m > 0 else (k == 0)
        if valid and first is not None and (first == y).all():
            streak += 1
        elif valid:
            first, streak = y.copy(), 1
        else:
            first, streak = None, 0
        if streak == ts + 1:
            return t - ts
        pot = 3 * g * x + (g + w1) * y - sum(c[l] * a[l] for l in range(1, A + 1)) - 2 * g
        y_new = rng.random(n) < sigm(pot)
        a = [False] + [rng.random() < sigm(g * k - (theta[l] - 0.5) * g) for l in range(1, A + 1)]
        y = y_new
    return None


def main():
    rng = np.random.default_rng(5)
    rows = []
    for L in (27, 48, 62):
        row = [L]
        for A in (1, 2, 3):
            if A == 1:          # one rate 1/2 only: the two-inhibitor network with s = 1 never uses a_2 usefully
                s, AA = 1, 2
            else:
                s, AA = max(2, round(L ** (1 / A))), A
            ms = {2 ** j for j in (1, L // 4, L // 2, (3 * L) // 4, L - 1, L)}
            _, theta = rates(AA, s, 1)
            for th in theta[2:]:
                ms |= {v for v in (th - 1, th, 2 * th) if v <= 2 ** L}
            row.append(round(max(float(np.mean([ideal(m, AA, s, rng) for _ in range(300)])) for m in sorted(ms)), 1))
        rows.append(tuple(row))
        print(*rows[-1])
    # more inhibitors are faster at large n, and three rates stay below 14 L^(1/3) + 10
    assert rows[-1][3] < rows[-1][2] < rows[-1][1]
    assert all(r[3] <= 14 * r[0] ** (1 / 3) + 10 for r in rows)
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results")
    os.makedirs(out, exist_ok=True)
    with open(os.path.join(out, "many_inhibitors.csv"), "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["log2_n", "worst_mean_time_halving", "worst_mean_time_A2", "worst_mean_time_A3"])
        w.writerows(rows)
    # Part 2: the network itself, A = 3, n = 4096, s = 2: a_2 fires from 64 firing outputs on, a_3 from 4096 on
    n, A, s, steps = 4096, 3, 2, 4000
    g = 2 * math.log((n + A) * steps / 1e-5)
    for ts in (1, 3):
        for m in (0, 1, 2, 63, 64, 1000, 4095, 4096):
            times = []
            for _ in range(40):
                x = np.zeros(n, dtype=bool)
                x[rng.choice(n, m, replace=False)] = True
                y = rng.random(n) < rng.choice([0.0, 0.5, 1.0])
                a = [False] + [bool(rng.random() < 0.5) for _ in range(A)]
                times.append(network(n, A, s, ts, x, y, a, g, steps, rng))
            assert all(t is not None for t in times), (ts, m)
            print("network n=4096 A=3 ts=%d m=%d mean time %.1f max %d" % (ts, m, np.mean(times), max(times)))
    print("all asserts passed")


if __name__ == "__main__":
    main()
