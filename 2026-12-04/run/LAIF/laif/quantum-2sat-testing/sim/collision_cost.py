"""Checks for the collision step and the cost bookkeeping of Theorem 1 in the README.

(1) Lemma 6.3 of [1] (collision bound): for random pairs of distributions p, q on a set of size N with Hellinger
    affinity a, two batches of M = ceil(sqrt(N)/a + 1/a^2) samples share an element with probability >= 1/4
    (estimated over 400 runs per pair; asserted >= 0.25 minus 3 standard errors). The test families are
    (i) p = q random Dirichlet, (ii) p, q with disjoint parts (affinity a set by the overlap mass),
    (iii) the complement structure of the tester: q(z) = p(z-bar) on 2n literals,
    (iv) small affinity a in {0.05, 0.02}, where the 1/a^2 term of M matters: p puts mass a^2 on one element
    and spreads the rest, q puts mass 1 or 1/2 on that element and spreads the rest on other elements.
    The pool version used by Lemma T (both batches as one pool, any two samples with the relation) is a
    superset of the cross-batch event, and is asserted to be at least as frequent in every run.
(2) Walk cap: with eta^{-1} <= C log(2n) and the cap L = ceil(ln(1600 M) / eta), the probability that one of
    the 2M walks of one pool exceeds L steps is <= 1/800 (exact geometric tail, asserted).
(3) Exponents: with b0 = c (2n)^{-nu/2}, M = Theta(n^{1/2 + nu/2}) and R = Theta(n^{nu/2}), the quantum cost
    sqrt(1/b0) * M^{2/3} has exponent 1/3 + 7 nu / 12, the variant with a classical loop over R seeds has
    1/3 + 5 nu / 6, and the classical tester of [1] has 1/2 + nu. Exact rational arithmetic, asserted for
    nu in (0, 1/2).
(4) Precision (proof of Theorem 1, step 3, in the README): with K thresholds compared against r-bit coins in one trial and
    r = ceil(log2(1000 K / (p0 b0))), the rounded trial differs from the real-coin trial with probability
    <= K 2^{-r} <= p0 b0 / 1000, and (1/2)((2/3)(1/4 - 1/800))^2 - 1/1000 >= 1/80 (exact rationals). A Monte Carlo
    check confirms that choosing among D options by cumulative thresholds with an r-bit coin disagrees with the
    real-coin choice in at most a D 2^{-r} fraction of draws.
"""
import math, random
from fractions import Fraction as Fr

import numpy as np


def affinity(p, q):
    return float(np.sum(np.sqrt(p * q)))


def run(p, q, M, rng, reps=400, complement=False):
    """Cross-batch collision frequency; for the complement family also the pool event of Lemma T."""
    N = len(p)
    cross = pool = 0
    for _ in range(reps):
        if complement:                                # 2M walk endpoints from p; relation z' = z ^ 1
            Z = rng.choice(N, size=2 * M, p=p).tolist()
            c = bool(set(Z[:M]) & {z ^ 1 for z in Z[M:]})
            pl = bool(set(Z) & {z ^ 1 for z in Z})
            assert pl >= c
            pool += pl
        else:
            X = rng.choice(N, size=M, p=p); Y = rng.choice(N, size=M, p=q)
            c = bool(set(X.tolist()) & set(Y.tolist()))
        cross += c
    return cross / reps, pool / reps


def families(rng):
    for N in (200, 2000, 20000):
        p = rng.dirichlet(np.ones(N)); yield "equal", p, p.copy()
        for over in (0.3, 0.1):
            k = N // 2
            p = np.zeros(N); q = np.zeros(N)
            p[:k] = rng.dirichlet(np.ones(k)) * (1 - over); q[k:] = rng.dirichlet(np.ones(N - k)) * (1 - over)
            common = rng.dirichlet(np.ones(N // 10))
            p[: N // 10] += over * common; q[: N // 10] += over * common
            yield f"overlap {over}", p / p.sum(), q / q.sum()
        n = N // 2                                    # complement structure: q(z) = p(z ^ 1)
        p = rng.dirichlet(np.full(N, 0.3))
        q = p.reshape(n, 2)[:, ::-1].reshape(-1)
        yield "complement", p, q
    for N in (200, 2000):
        for a in (0.05, 0.02):
            for top in (1.0, 0.5):
                p = np.zeros(N); q = np.zeros(N)
                p[0] = a * a / top; p[1: N // 2] = (1 - p[0]) / (N // 2 - 1)
                q[0] = top
                if top < 1:
                    q[N // 2:] = (1 - top) / (N - N // 2)
                yield f"small a {top}", p, q


def main():
    rng = np.random.default_rng(11)
    for name, p, q in families(rng):
        N = len(p); a = affinity(p, q)
        M = math.ceil(math.sqrt(N) / a + 1 / a ** 2)
        pr, pp = run(p, q, M, rng, complement=(name == "complement"))
        se = math.sqrt(0.25 * 0.75 / 400)
        print(f"N={N:6d} {name:12s} a={a:.3f} M={M:6d} Pr[collision]={pr:.3f}" + (f" pool={pp:.3f}" if pp else ""))
        assert pr >= 0.25 - 3 * se, "Lemma 6.3 violated beyond sampling error"

    for n in (10 ** 3, 10 ** 6, 10 ** 9):
        for C in (1.0, 5.0, 50.0):
            eta = 1 / (C * math.log(2 * n))
            for M in (10 ** 3, 10 ** 6):
                L = math.ceil(math.log(1600 * M) / eta)
                tail = 2 * M * (1 - eta) ** L
                assert tail <= 1 / 800
    print("walk cap: union bound over the 2M walks of a pool <= 1/800 in all cases")

    for k in range(1, 50):
        nu = Fr(k, 100)
        eM = Fr(1, 2) + nu / 2                        # M = O(n^{1/2}/b0 + 1/b0^2), b0^{-1} = n^{nu/2}
        assert eM >= 2 * (nu / 2)                     # the sqrt(n)/b0 term dominates for nu < 1
        e_aa = nu / 4 + Fr(2, 3) * eM                 # sqrt(1/b0) * M^{2/3}
        e_loop = nu / 2 + Fr(2, 3) * eM               # R * M^{2/3}
        e_cl = Fr(1, 2) + nu                          # [1], Theorem 1.1
        assert e_aa == Fr(1, 3) + 7 * nu / 12 and e_loop == Fr(1, 3) + 5 * nu / 6
        assert e_aa < e_loop < e_cl and e_aa < Fr(1, 3) + nu
    print("exponents: quantum 1/3 + 7nu/12 (amplified), 1/3 + 5nu/6 (classical loop), classical 1/2 + nu")
    ideal = Fr(1, 2) * (Fr(2, 3) * (Fr(1, 4) - Fr(1, 800))) ** 2
    assert ideal - Fr(1, 1000) >= Fr(1, 80)
    print(f"precision: ideal factor {float(ideal):.6f}, after TV loss {float(ideal - Fr(1, 1000)):.6f} >= 1/80 = 0.0125")
    for K, pb in ((10 ** 6, 1e-3), (10 ** 12, 1e-6), (10 ** 20, 1e-9)):
        r = math.ceil(math.log2(1000 * K / pb))
        assert K * 2.0 ** -r <= pb / 1000
    rr = random.Random(5)
    for D in (2, 6, 12):
        for r in (4, 8):
            w = [rr.random() for _ in range(D)]; cum = np.cumsum(w) / sum(w)
            U = np.array([rr.random() for _ in range(20000)])
            Ur = np.floor(U * 2 ** r) / 2 ** r
            dis = np.mean(np.searchsorted(cum, U, side="right") != np.searchsorted(cum, Ur, side="right"))
            assert dis <= D * 2.0 ** -r, (D, r, dis)
    print("precision: rounding disagreement <= D 2^{-r} in all Monte Carlo cases")
    print("all asserts passed")


if __name__ == "__main__":
    main()
