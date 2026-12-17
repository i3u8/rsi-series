"""Constant-time winner-take-all without history: inhibitors that count the firing inputs.

Network (model of arXiv:1904.12591, Section 2; f(x) = 1/(1+exp(-x)), no history period):
  L = ceil(log2 n) counters c_j, one stability inhibitor a_s, one collision inhibitor a_c, all inhibitory.
  c_j : w(x_i, c_j) = g,  bias (2^j - 1/2) g          fires iff at least 2^j inputs fire
  a_s : w(y_i, a_s) = g,  bias g/2                    fires iff at least one output fired
  a_c : w(y_i, a_c) = g,  bias 3g/2                   fires iff at least two outputs fired
  y_i : w(x_i, y_i) = b - ln 2, w(y_i, y_i) = B, w(a_s, y_i) = -g, w(a_c, y_i) = -(B + g),
        w(c_j, y_i) = -ln 2, bias b = B + g, with B = 2g + (L + 1) ln 2.
Run: python const_time.py        (1 core, about a minute)
Writes results/const_time.csv and asserts the convergence claims.
"""
import csv
import math
import os
import numpy as np

LN2 = math.log(2.0)


def sig(x):
    return 1.0 / (1.0 + np.exp(-np.clip(x, -700, 700)))


def run(n, x, y, a_s, a_c, c, g, steps, rng):
    """Simulate; return list of numbers of firing outputs and whether each output state is valid."""
    L = max(1, math.ceil(math.log2(n)))
    B = 2 * g + (L + 1) * LN2
    b = B + g
    m = int(x.sum())
    thr = (2.0 ** np.arange(1, L + 1) - 0.5) * g
    hist = []
    for _ in range(steps):
        k = int(y.sum())
        valid = (k == 1 and bool((y & x).any())) if m > 0 else (k == 0)
        hist.append((k, valid, y.copy()))
        pot = (b - LN2) * x + B * y - g * a_s - (B + g) * a_c - LN2 * c.sum() - b
        y_new = rng.random(n) < sig(pot)
        a_s_new = rng.random() < sig(g * k - g / 2)
        a_c_new = rng.random() < sig(g * k - 1.5 * g)
        c_new = rng.random(L) < sig(g * m - thr)
        y, a_s, a_c, c = y_new, a_s_new, a_c_new, c_new
    return hist


def conv_time(hist, ts):
    """First t with a valid output configuration that is unchanged during t..t+ts, or None."""
    T = len(hist)
    t = 0
    while t + ts < T:
        if hist[t][1]:
            u = t
            while u < t + ts and hist[u + 1][1] and (hist[u + 1][2] == hist[t][2]).all():
                u += 1
            if u == t + ts:
                return t
            t = u + 1
        else:
            t += 1
    return None


def attempt_success(m):
    """Probability that an attempt from the idle state succeeds: exactly one start, then no further start."""
    J = int(math.floor(math.log2(m)))
    p = 1.0 / (1.0 + 2.0 ** (J + 1))
    return m * p * (1 - p) ** (m - 1) * (1 - p) ** (m - 1)


def main():
    # exact success probability of one attempt, all m up to 2^20
    worst = min(attempt_success(m) for m in range(1, 2 ** 20 + 1))
    assert worst >= 0.135, worst            # limit 1 * exp(-2) as m -> 2^(J+1)
    rng = np.random.default_rng(1)
    ts, trials = 300, 200
    rows = []
    for n in (16, 256, 4096):
        L = math.ceil(math.log2(n))
        steps = 500 + ts + 1
        g = 2 * math.log((n + L + 2) * steps / 1e-6)      # error probability below 1e-6 per run
        for m in sorted({1, 2, 3, int(n ** 0.5), n // 2 - 1, n - 1, n}):
            times = []
            for _ in range(trials):
                x = np.zeros(n, dtype=bool)
                x[rng.choice(n, m, replace=False)] = True
                y = rng.random(n) < rng.choice([0.0, 0.5, 1.0])      # arbitrary start
                hist = run(n, x, y, rng.random() < 0.5, rng.random() < 0.5, rng.random(L) < 0.5, g, steps, rng)
                times.append(conv_time(hist, ts))
            assert all(t is not None for t in times), (n, m)
            times = np.array(times)
            rows.append((n, m, trials, round(float(times.mean()), 2), int(np.quantile(times, 0.99)), int(times.max())))
            print(*rows[-1])
    assert max(r[3] for r in rows) <= 40            # mean convergence time does not grow with n
    assert max(r[3] for r in rows if r[0] == 4096) <= 1.5 * max(r[3] for r in rows if r[0] == 16) + 5
    # no firing input: no output may fire
    n = 256
    hist = run(n, np.zeros(n, dtype=bool), np.ones(n, dtype=bool), True, True, np.ones(8, dtype=bool),
               2 * math.log(n * 600 / 1e-6), 400, rng)
    assert conv_time(hist, 300) is not None and conv_time(hist, 300) <= 2
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results")
    os.makedirs(out, exist_ok=True)
    with open(os.path.join(out, "const_time.csv"), "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["n", "firing_inputs", "trials", "mean_time", "q99_time", "max_time"])
        w.writerows(rows)
    print("worst attempt success", round(worst, 4), "all asserts passed")


if __name__ == "__main__":
    main()
