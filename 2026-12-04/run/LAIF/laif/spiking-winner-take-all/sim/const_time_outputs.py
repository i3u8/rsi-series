"""Constant-time winner-take-all without history, auxiliary neurons that read the outputs only.

Network D_{n,g} (model of arXiv:1904.12591, Section 2; f(x) = 1/(1+exp(-x)); L = ceil(log2 n)):
  a_s, a_c  inhibitory : fire iff at least one / at least two outputs fired
  G         excitatory : fires iff no i_j, a_s, a_c fired            (the outputs may all start)
  e_j       excitatory : fires iff G fired and at least 2^j outputs fired
  d1_j, d2_j excitatory: d1_j copies e_j, d2_j copies d1_j           (delay line)
  i_j       inhibitory : fires iff e_j or d1_j or d2_j fired
  y_i : weights B + 2g from x_i, B from itself, -2g from a_s, -(B + 2g) from a_c,
        -(g + 2 ln 2) from i_1, -ln 2 from i_j (j >= 2), bias B + g, with B = 3g + (L + 1) ln 2.
Part 1: exhaustive check of the abstract transition system (all start states, all random choices).
Part 2: neuron-level simulation.     Run: python const_time_outputs.py   (1 core, a few minutes)
"""
import csv
import itertools
import math
import os
import numpy as np

LN2 = math.log(2.0)


# ---------- Part 1: abstract system on the event that all deterministic transitions are regular ----------
# state: (kc, a_s, a_c, G, E, D1, D2, I); kc = min(number of firing outputs, 2); E.. = some e_j .. fires
def successors(s, m_big):
    kc, a_s, a_c, G, E, D1, D2, I = s
    aux = (kc >= 1, kc >= 2, (not I) and (not a_s) and (not a_c), G and kc >= 2, E, D1, E or D1 or D2)
    top = 2 if m_big else 1
    if a_c:
        ks = [0]
    elif a_s:
        ks = [kc]
    elif not I:
        ks = [top]                              # all outputs with firing input fire
    else:
        ks = list(range(kc, top + 1))           # each silent output starts with some probability in (0, 1]
    return [(k,) + aux for k in ks]


def stable(s):
    return s[0] == 1 and s[1] and not s[2]


def sampling(s):
    """No output fires, a_s and a_c are silent, some i_j fires now and some i_j fires at the next step."""
    return s[0] == 0 and not s[1] and not s[2] and s[7] and (s[4] or s[5] or s[6])


def abstract_check():
    """Longest time to reach a stable state or (for m >= 2) a sampling state, over all states and choices."""
    worst = {}
    for m_big in (False, True):
        states = list(itertools.product(range(3 if m_big else 2), *[[False, True]] * 7))
        hit = (lambda s: stable(s) or sampling(s)) if m_big else stable
        memo = {}

        def depth(s, path):
            if hit(s):
                return 0
            if s in memo:
                return memo[s]
            assert s not in path, ("cycle", s)
            memo[s] = 1 + max(depth(u, path | {s}) for u in successors(s, m_big))
            return memo[s]

        for s in states:                        # a stable state stays stable
            if stable(s):
                assert all(stable(u) for u in successors(s, m_big))
        d_start = max(depth(s, frozenset()) for s in states)
        d_again = max((1 + depth(u, frozenset()) for s in states if sampling(s) for u in successors(s, m_big)),
                      default=0) if m_big else 0
        if m_big:                               # from a sampling state: one start, then no start, is stable
            for s in states:
                if sampling(s):
                    one = [u for u in successors(s, True) if u[0] == 1]
                    assert one and all(u[7] and not u[1] and not u[2] for u in one)
                    assert all(any(v[0] == 1 and stable(v) for v in successors(u, True)) for u in one)
        worst[m_big] = (d_start, d_again)
    return worst


# ---------- Part 2: the network itself ----------
def sig(x):
    return 1.0 / (1.0 + np.exp(-np.clip(x, -700, 700)))


def run(n, x, st, g, steps, rng):
    L = max(1, math.ceil(math.log2(n)))
    B = 3 * g + (L + 1) * LN2
    w_i = np.full(L, LN2)
    w_i[0] = g + 2 * LN2
    thr = (2.0 ** np.arange(1, L + 1) - 0.5) * g
    y, a_s, a_c, G, e, d1, d2, i = st
    hist = []
    for _ in range(steps):
        k = int(y.sum())
        m = int(x.sum())
        valid = (k == 1 and bool((y & x).any())) if m > 0 else (k == 0)
        hist.append((k, valid, y.copy()))
        pot = (B + 2 * g) * x + B * y - 2 * g * a_s - (B + 2 * g) * a_c - float(w_i @ i) - (B + g)
        y_new = rng.random(n) < sig(pot)
        new = (y_new,
               rng.random() < sig(g * k - g / 2),
               rng.random() < sig(g * k - 1.5 * g),
               rng.random() < sig(g / 2 - g * (i.sum() + a_s + a_c)),
               rng.random(L) < sig(g * k + (n + 1) * g * G - thr - (n + 1) * g),
               rng.random(L) < sig(g * e - g / 2),
               rng.random(L) < sig(g * d1 - g / 2),
               rng.random(L) < sig(g * (e.astype(int) + d1 + d2) - g / 2))
        y, a_s, a_c, G, e, d1, d2, i = new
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


def main():
    worst = abstract_check()
    print("abstract system: steps to a stable or sampling state (from any state, after a sampling state):", worst)
    assert worst[True] == (8, 9) and worst[False] == (6, 0)
    rng = np.random.default_rng(2)
    ts, trials = 300, 200
    rows = []
    for n in (16, 256, 4096):
        L = math.ceil(math.log2(n))
        steps = 500 + ts + 1
        g = 2 * math.log((n + 4 * L + 3) * steps / 1e-6)      # error probability below 1e-6 per run
        for m in sorted({1, 2, 3, int(n ** 0.5), n // 2 - 1, n - 1, n}):
            times = []
            for _ in range(trials):
                x = np.zeros(n, dtype=bool)
                x[rng.choice(n, m, replace=False)] = True
                st = (rng.random(n) < rng.choice([0.0, 0.5, 1.0]), rng.random() < 0.5, rng.random() < 0.5,
                      rng.random() < 0.5, rng.random(L) < 0.5, rng.random(L) < 0.5, rng.random(L) < 0.5,
                      rng.random(L) < 0.5)                    # arbitrary start
                times.append(conv_time(run(n, x, st, g, steps, rng), ts))
            assert all(t is not None for t in times), (n, m)
            times = np.array(times)
            rows.append((n, m, trials, round(float(times.mean()), 2), int(np.quantile(times, 0.99)), int(times.max())))
            print(*rows[-1])
    assert max(r[3] for r in rows if r[0] == 4096) <= 1.5 * max(r[3] for r in rows if r[0] == 16) + 5
    n, L = 256, 8                                              # no firing input: no output may fire
    st = (np.ones(n, dtype=bool), True, True, True) + tuple(np.ones(L, dtype=bool) for _ in range(4))
    t0 = conv_time(run(n, np.zeros(n, dtype=bool), st, 2 * math.log(n * 600 / 1e-6), 400, rng), 300)
    assert t0 is not None and t0 <= 2
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results")
    os.makedirs(out, exist_ok=True)
    with open(os.path.join(out, "const_time_outputs.csv"), "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["n", "firing_inputs", "trials", "mean_time", "q99_time", "max_time"])
        w.writerows(rows)
    print("all asserts passed")


if __name__ == "__main__":
    main()
