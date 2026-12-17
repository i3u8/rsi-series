"""Winner-take-all with two inhibitors and stability time ts in O(sqrt(ts log n)) steps.

Network E_{n,s,g} (model of arXiv:1904.12591, Section 2; f(x) = 1/(1+exp(-x)); symmetric, two inhibitors):
  a_1 : weight g from every output, bias g/2                fires iff at least one output fired
  a_2 : weight g from every output, bias (8^s - 1/2) g      fires iff at least 8^s outputs fired
  y_i : weight 3g from x_i, g + ln(2 ts - 1) from itself, -2g from a_1,
        -(ln(2 ts - 1) + ln(2^s - 1)) from a_2, bias 2g
So a firing output keeps firing with probability 1 - 1/(2 ts) after a_1 alone and 2^-s after a_1 and a_2, a
silent output with firing input starts only when a_1 is silent, and s is about sqrt(log2 n / ts).
Part 1: ideal chain (threshold rules exact), n up to 2^62, against the same network with s = 1 (halving only).
Part 2: ideal chain for several ts at n = 2^60.  Part 3: neuron-level simulation.
Run: python sqrt_time.py   (1 core, a few minutes)
"""
import csv
import math
import os
import numpy as np


def ideal(m, s, rng, ts=1, tmax=10 ** 6):
    """First t with exactly one firing output at t, ..., t+ts, from the configuration where nothing fires.
    While one output fires no output starts, so the firing output is the same."""
    q, theta, r = 2.0 ** -s, 8 ** s, 1 - 1 / (2 * ts)
    k, a1, a2, streak = 0, False, False, 0
    for t in range(tmax):
        streak = streak + 1 if k == 1 else 0
        if streak == ts + 1:
            return t - ts
        kn = m if not a1 else int(rng.binomial(k, q if a2 else r))
        a1, a2 = k >= 1, k >= theta
        k = kn
    raise AssertionError("no convergence")


def sig(x):
    return 1.0 / (1.0 + np.exp(-np.clip(x, -700, 700)))


def network(n, s, ts, x, y, a1, a2, g, steps, rng):
    """Neuron-level run; first t with a valid output configuration at t that is unchanged during t..t+ts."""
    w1 = math.log(2 * ts - 1)
    w2 = w1 + math.log(2 ** s - 1)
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
        pot = 3 * g * x + (g + w1) * y - 2 * g * a1 - w2 * a2 - 2 * g
        y_new = rng.random(n) < sig(pot)
        a1, a2 = rng.random() < sig(g * k - g / 2), rng.random() < sig(g * k - (8 ** s - 0.5) * g)
        y = y_new
    return None


def main():
    rng = np.random.default_rng(3)
    rows = []
    for L in (9, 16, 25, 36, 49, 62):
        s = round(math.sqrt(L))
        worst = {}
        for name, ss in (("two_rates", s), ("halving", 1)):
            ms = {2 ** j for j in (1, L // 4, L // 2, (3 * L) // 4, L - 1, L)}
            ms |= {v for v in (8 ** s - 1, 8 ** s, 2 * 8 ** s) if v <= 2 ** L}      # around the threshold of a_2
            worst[name] = max(float(np.mean([ideal(m, ss, rng) for _ in range(300)])) for m in sorted(ms))
        rows.append((L, s, round(worst["two_rates"], 1), round(worst["halving"], 1)))
        print(*rows[-1])
    # the two-rate network scales with sqrt(log n), halving with log n
    assert all(r[2] <= 12 * math.sqrt(r[0]) for r in rows)
    assert all(r[3] >= 2.5 * r[0] for r in rows)
    assert rows[-1][2] * 2 <= rows[-1][3]
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results")
    os.makedirs(out, exist_ok=True)
    with open(os.path.join(out, "sqrt_time.csv"), "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["log2_n", "s", "worst_mean_time_two_rates", "worst_mean_time_halving"])
        w.writerows(rows)
    # Part 2: several stability times at n = 2^60
    L, rows2 = 60, []
    for ts in (1, 2, 4, 8, 15):
        s = max(2, round(math.sqrt(L / ts)))
        w = max(float(np.mean([ideal(2 ** j, s, rng, ts) for _ in range(200)])) for j in (1, 15, 30, 45, 59, 60))
        rows2.append((ts, s, round(w, 1)))
        print("ts", *rows2[-1])
        assert w <= 10 * math.sqrt(ts * L)
    with open(os.path.join(out, "sqrt_time_ts.csv"), "w", newline="") as f:
        wr = csv.writer(f)
        wr.writerow(["ts", "s", "worst_mean_time_at_log2_n_60"])
        wr.writerows(rows2)
    # Part 3: the network itself, n = 4096, s = 3 (a_2 fires from 512 firing outputs on)
    n, s, steps = 4096, 3, 4000
    g = 2 * math.log((n + 2) * steps / 1e-5)
    for ts in (1, 4):
        for m in (0, 1, 2, 300, 511, 512, 2048, 4096):
            times = []
            for _ in range(60):
                x = np.zeros(n, dtype=bool)
                x[rng.choice(n, m, replace=False)] = True
                y = rng.random(n) < rng.choice([0.0, 0.5, 1.0])
                times.append(network(n, s, ts, x, y, rng.random() < 0.5, rng.random() < 0.5, g, steps, rng))
            assert all(t is not None for t in times), (ts, m)
            print("network n=4096 ts=%d m=%d mean time %.1f max %d" % (ts, m, np.mean(times), max(times)))
    print("all asserts passed")


if __name__ == "__main__":
    main()
