"""Classical simulation of the quantum approximation scheme for 0-1 Knapsack (Theorem 1 of the README).

The quantum subroutines are replaced by their guarantees:
  * maximum finding: exact answer;
  * large items (Lemma 3): random-pivot selection of the key threshold of the k_j lightest class members, then collection
    of these members by uniform sampling below the threshold; simulated step by step with exact threshold tests;
  * amplitude estimation of a prefix sum A (scale G) or B (scale G/tau): any value in [S - eta*scale, S + eta*scale]
    when S <= 4*scale, and any value > 3*scale otherwise (Lemma 2). The value is picked by a noise mode:
    'rand' uniform, 'snd' (A high, B low), 'cmp' (A low, B high), 'alt' (sign alternates between calls).
All thresholds lie on the dyadic grid tau_b = (1 + (b mod s)/s) 2^(b div s), s = ceil(1/eps), and all comparisons are exact
(fractions). Checks, with asserts, on random and structured instances with integer weights (exact OPT by DP):
  (S) for every guess the witness (explicit large set + threshold rule) is feasible with true profit >= V_G;
  (C) V >= (1 - 17 eps - 4 eps^2) OPT (exact selection, no profit rounding), where V is the best V_G over the guesses
      with V_G <= G; the line 'all' reports the best V_G over all guesses (explicit list O(eps^-2)), also <= OPT;
  (L) the explicit large set of the output has at most 1/eps items;
  (Q) sum estimates per guess <= ceil(1/eps) (ceil(log2 |T|) + 2), and the selection of Lemma 3 returns exactly the k_j
      lightest members of every class.
Run: .conda/bin/python -I sim/qas_sim.py
"""
import math
import random
from fractions import Fraction as F

import numpy as np


def exact_opt(p, w, W):
    best = np.zeros(W + 1)
    for pi, wi in zip(p, w):
        if wi <= W:
            if wi == 0:
                best += pi
            else:
                best[wi:] = np.maximum(best[wi:], best[:-wi] + pi)
    return best[W]


class Grid:
    """tau_b = (1 + (b mod s)/s) 2^(b div s); consecutive ratios lie in [1 + 1/(2s), 1 + 1/s]."""

    def __init__(self, eps):
        self.s = math.ceil(1 / eps)

    def tau(self, b):
        q, r = divmod(b, self.s)
        return (1 + F(r, self.s)) * F(2) ** q

    def band(self, x):
        """Largest b with tau_b <= x, for a positive fraction x."""
        e = x.numerator.bit_length() - x.denominator.bit_length()
        while F(2) ** e > x:
            e -= 1
        while F(2) ** (e + 1) <= x:
            e += 1
        r = math.floor((x / F(2) ** e - 1) * self.s)
        b = e * self.s + r
        assert self.tau(b) <= x < self.tau(b + 1)
        return b


def estimate(true, scale, eta, mode, rng, state):
    if true > 4 * scale:
        return max(3 * scale * (1 + 1e-9), true - eta * scale)
    state[0] = -state[0]
    u = {'rand': rng.uniform(-1, 1), 'snd': 1.0, 'cmp': -1.0, 'alt': state[0]}[mode]
    return true + u * eta * scale


def lightest(members, key, k, rng, n):
    """Lemma 3, simulated: random-pivot selection of the threshold, then coupon collection below it."""
    if len(members) <= k:
        theta = max(key(i) for i in members)
    else:
        lo, hi, rounds = None, None, 0
        while True:
            rounds += 1
            pool = [i for i in members if (lo is None or key(i) > lo) and (hi is None or key(i) <= hi)]
            piv = key(rng.choice(pool))
            c = sum(1 for i in members if key(i) <= piv)
            if c == k:
                theta = piv
                break
            if c > k:
                hi = piv
            else:
                lo = piv
        assert rounds <= 8 * math.log2(n + 2) + 8, rounds
    below = [i for i in members if key(i) <= theta]
    got, draws = set(), 0
    while len(got) < len(below):
        got.add(rng.choice(below))
        draws += 1
    out = sorted(got, key=key)
    assert out == sorted(members, key=key)[:k]
    return out


def run_guess(p, w, W, eps, G, mode, rng, grid):
    n, eta = len(p), eps
    state = [1]
    items = [i for i in range(n) if w[i] <= W and p[i] > 0]
    # large items: dyadic profit classes, k_j lightest per class
    classes = {}
    for i in items:
        if p[i] >= eps * G:
            j = grid.band(F(p[i]) / (eps * G))
            kj = math.floor(1 / (eps * grid.tau(j)))
            if kj >= 1:
                classes.setdefault(j, []).append(i)
    cand = []
    for j, cl in classes.items():
        kj = math.floor(1 / (eps * grid.tau(j)))
        cand += lightest(cl, lambda i: (w[i], i), kj, rng, n)
    # small items: dyadic density bands; zero weight on the top band; low bands dropped
    blo = grid.band(eps * G / W)
    band = {}
    for i in items:
        if p[i] < eps * G:
            if w[i] == 0:
                band[i] = None
            else:
                b = grid.band(F(p[i], w[i]))
                if b >= blo:
                    band[i] = b
    fin = [b for b in band.values() if b is not None]
    bhi = max(fin) if fin else blo
    for i in band:
        if band[i] is None:
            band[i] = bhi + 1
    D = (bhi + 1 - blo + 1) * (n + 1)

    def decode(pos):
        return bhi + 1 - pos // (n + 1), pos % (n + 1)    # threshold (b, i): band > b, or band = b and index < i

    def prefix(pos):
        b, i = decode(pos)
        return [k for k in band if band[k] > b or (band[k] == b and k < i)]

    nest = 0
    levels = [(F(0), 0.0, [])]                                  # (P_l, R_l, prefix set)
    for ell in range(1, math.ceil(1 / eps) + 1):
        P = ell * eps * G

        def pred(pos):
            nonlocal nest
            nest += 1
            A = sum(p[k] for k in prefix(pos))
            return estimate(A, float(G), float(eta), mode, rng, state) - float(eta * G) >= P
        lo, hi = 0, D - 1
        if not pred(hi):
            continue
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if pred(mid):
                hi = mid
            else:
                lo = mid
        b, _ = decode(hi)
        pre = prefix(hi)
        if b == bhi + 1:
            assert all(w[k] == 0 for k in pre)
            R = 0.0
        else:
            tau = grid.tau(b)
            assert all(F(p[k], w[k]) >= tau for k in pre if w[k] > 0)     # Lemma 2 needs d_k >= tau exactly
            nest += 1
            sc = float(G / tau)
            Bh = estimate(sum(w[k] for k in pre), sc, float(eta), mode, rng, state)
            if Bh > 3 * sc:
                continue
            R = Bh + float(eta) * sc
        levels.append((P, R, pre))
    assert nest <= math.ceil(1 / eps) * (math.ceil(math.log2(D)) + 2), (nest, D)
    # selection: exact DP over candidates by capacity, with reconstruction
    K = len(cand)
    best = np.zeros((K + 1, W + 1))
    for r, i in enumerate(cand, 1):
        best[r] = best[r - 1]
        if w[i] == 0:
            best[r] = best[r - 1] + p[i]
        else:
            best[r, w[i]:] = np.maximum(best[r - 1, w[i]:], best[r - 1, :W + 1 - w[i]] + p[i])
    V, wit, SL = -1.0, None, None
    for P, R, pre in levels:
        cap = math.floor(W - R + 1e-12)
        if cap < 0:
            continue
        if best[K, cap] + float(P) > V:
            V, c, S = best[K, cap] + float(P), cap, []
            for r in range(K, 0, -1):
                if best[r, c] != best[r - 1, c]:
                    S.append(cand[r - 1])
                    c -= w[cand[r - 1]]
            wit, SL = S + pre, S
    return V, wit, SL


def qas(p, w, W, eps, mode, rng):
    grid = Grid(eps)
    pmax = max([p[i] for i in range(len(p)) if w[i] <= W], default=0)
    if pmax == 0:
        return (0.0, [], []), 0.0
    out, full = (-1.0, None, None), -1.0
    for k in range(math.ceil(math.log2(len(p))) + 1):
        G = pmax * 2 ** k
        V, wit, SL = run_guess(p, w, W, eps, G, mode, rng, grid)
        assert sum(w[i] for i in wit) <= W, 'witness infeasible'
        assert len(set(wit)) == len(wit)
        assert sum(p[i] for i in wit) >= V - 1e-6, 'reported value above witness profit'
        full = max(full, V)                                 # max over all guesses: list size O(eps^-2)
        if V > G:                                           # guesses with V_G > G are discarded
            continue
        assert len(SL) <= 1 / eps + 1e-9, (len(SL), eps)
        out = max(out, (V, wit, SL), key=lambda t: t[0])
    return out, full


def instances(rng, eps):
    for t in range(12):
        n = rng.randint(5, 60)
        p = [rng.randint(1, 100) for _ in range(n)]
        w = [rng.randint(1, 100) for _ in range(n)]
        yield 'uniform', p, w, max(1, sum(w) // rng.choice([2, 3, 8]))
    for t in range(6):
        n = rng.randint(10, 60)
        w = [rng.randint(1, 100) for _ in range(n)]
        yield 'correlated', [x + 10 for x in w], w, sum(w) // 3
        yield 'equal-density', [3 * x for x in w], w, sum(w) // 4 + 1
    for t in range(4):
        n = 50
        w = [rng.randint(1, 20) for _ in range(n)]
        p = [rng.randint(1, 5) for _ in range(n)]
        p[rng.randrange(n)] = 400
        yield 'one-huge', p, w, 60
        z = [0 if rng.random() < 0.4 else x for x in w]
        yield 'zero-weights', p, z, 30
        yield 'counting', [1 if rng.random() < 0.15 else 0 for _ in range(n)], [1] * n, n
    for t in range(4):                  # capacity mostly used by large items, small dense items fill a tiny residual
        n = 60
        p = [200, 210, 190] + [rng.randint(1, 4) for _ in range(n - 3)]
        w = [300, 320, 290] + [rng.randint(1, 3) for _ in range(n - 3)]
        yield 'tiny-residual', p, w, 620
    for t in range(4):                  # profits near the large/small border eps*OPT
        n = 40
        p = [rng.choice([9, 10, 11, 12]) for _ in range(n)]
        w = [rng.randint(5, 40) for _ in range(n)]
        yield 'border', p, w, 150
    for t in range(3):                  # densities spread over many bands, low-density tail
        n = 50
        w = [rng.randint(1, 1000) for _ in range(n)]
        p = [max(1, int(x * 2.0 ** rng.uniform(-8, 3))) for x in w]
        yield 'spread', p, w, 1500
    if eps >= 0.05:                     # k_j items in every class at the scale of p_max: many candidates fit together
        g, s = 1000, math.ceil(1 / eps)
        p, j = [g], 0
        while True:
            q, r = divmod(j, s)
            sig = (1 + r / s) * 2 ** q
            kj = math.floor(1 / (eps * sig))
            if kj < 1:
                break
            p += [math.ceil(eps * g * sig)] * kj
            j += 1
        yield 'all-classes', p, [1] * len(p), len(p)


def main():
    rng = random.Random(20261201)
    worst, count = {}, 0
    for eps in [F(1, 4), F(1, 10), F(1, 20), F(1, 50), F(1, 100)]:
        for name, p, w, W in instances(rng, eps):
            opt = exact_opt(p, w, W)
            for mode in ['rand', 'snd', 'cmp', 'alt']:
                (V, _, SL), Vall = qas(p, w, W, eps, mode, rng)
                assert V <= Vall <= opt + 1e-6, (name, V, Vall, opt)
                if opt > 0:
                    e = float(eps)
                    assert V >= (1 - 17 * e - 4 * e ** 2) * opt - 1e-6, (name, e, V, opt)
                    worst[(e, mode)] = min(worst.get((e, mode), 1), V / opt)
                    worst[(e, 'all')] = min(worst.get((e, 'all'), 1), Vall / opt)
                count += 1
    for key in sorted(worst):
        print('eps=%.2f mode=%s worst V/OPT = %.4f (Theorem 1 floor %.4f)'
              % (key[0], key[1], worst[key], max(0.0, 1 - 17 * key[0] - 4 * key[0] ** 2)))
    print('runs:', count, 'all asserts passed')


def check_lemma2():
    """Lemma 2 constants: M = ceil(8 pi sqrt(eps n)/eta) amplitude-estimation rounds give additive error
    <= eta/(eps n) on a = S/n whenever a <= 4/(eps n), and an estimate > 3/(eps n) whenever a > 4/(eps n)."""
    for n in [10, 100, 10**4, 10**6, 10**9]:
        for eps in [0.5, 0.25, 0.1, 0.01, 0.001]:
            if eps * n < 1:
                continue
            for eta in [eps, eps / 3]:
                M = math.ceil(8 * math.pi * math.sqrt(eps * n) / eta)
                a0 = 4 / (eps * n)
                err = lambda a: 2 * math.pi * math.sqrt(a * (1 - a)) / M + math.pi ** 2 / M ** 2
                for a in np.linspace(0, min(a0, 1), 200):
                    assert err(a) <= eta / (eps * n) * (1 + 1e-12), (n, eps, eta, a)
                f = lambda a: a - 2 * math.pi * math.sqrt(a) / M - math.pi ** 2 / M ** 2
                assert math.pi ** 2 / M ** 2 <= a0 and f(a0) > 3 / (eps * n)
    print('Lemma 2 constants: ok')


if __name__ == '__main__':
    main()
    check_lemma2()
