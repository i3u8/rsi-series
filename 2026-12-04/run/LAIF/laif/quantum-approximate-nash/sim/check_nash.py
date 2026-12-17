"""Checks for the robust (approximate-subroutine) versions of the bimatrix algorithms in NOTES.md.

Run: OMP_NUM_THREADS=1 nice -n 15 .conda/bin/python -I check_nash.py
Every check is an assert. The quantum subroutines are modelled by their guarantees:
zero-sum eta-NE (computed here by Hedge, then measured exactly), approximate
argmax with noisy values, exact maxima (Duerr-Hoyer), and Grover search with a guaranteed solution.
"""
import itertools
import numpy as np

rng = np.random.default_rng(20261201)
ALPHA = (3 - 5 ** 0.5) / 2
HITS = {}


def hit(name):
    HITS[name] = HITS.get(name, 0) + 1


def regrets(R, C, x, y):
    """NE regrets (row, column) of the profile (x, y)."""
    return (R @ y).max() - x @ R @ y, (x @ C).max() - x @ C @ y


def ws_regrets(R, C, x, y, tol=1e-12):
    ry, xc = R @ y, x @ C
    return ry.max() - ry[x > tol].min(), xc.max() - xc[y > tol].min()


def hedge(M, T, rng):
    """Row maximizes M, column minimizes. Returns averaged strategies (approximate NE)."""
    m, n = M.shape
    lr = np.sqrt(np.log(max(m, n)) / T)
    sx, sy = np.zeros(m), np.zeros(n)
    ax, ay = np.zeros(m), np.zeros(n)
    for _ in range(T):
        x = np.exp(lr * (sx - sx.max())); x /= x.sum()
        y = np.exp(-lr * (sy - sy.min())); y /= y.sum()
        ax += x; ay += y
        sx += M @ y; sy += x @ M
    return ax / T, ay / T


def sparsify(p, m, rng):
    idx = rng.choice(len(p), size=m, p=p)
    q = np.bincount(idx, minlength=len(p)).astype(float)
    return q / m


def zs_ne_err(M, x, y):
    """Smallest eta with (x, y) an eta-NE of the zero-sum game (M, -M)."""
    v = x @ M @ y
    return max((M @ y).max() - v, v - (x @ M).min())


def approx_zero_sum(M, rng, T=None):
    T = T or int(rng.integers(5, 400))
    x, y = hedge(M, T, rng)
    if rng.random() < 0.5:
        x, y = sparsify(x, 40, rng), sparsify(y, 40, rng)
    return x, y


def step3_prune(R, x, y, rng):
    """Constant-threshold repair: drop rows of supp x whose payoff estimate (error <= 1/8) is
    more than 1/2 below the exact best payoff, renormalize. Kept rows lose <= 5/8, dropped
    rows lose > 3/8, so the dropped mass is <= 8 eps'/3 for an eps'-NE."""
    ry = R @ y
    est = ry + rng.uniform(-1 / 8, 1 / 8, len(ry))
    keep = (x > 0) & (est >= ry.max() - 1 / 2)
    x2 = np.where(keep, x, 0.0)
    assert ws_regrets(R, np.zeros_like(R), x2 / x2.sum(), y)[0] <= 5 / 8 + 1e-12
    return x2 / x2.sum()


def dmp(R, C, i0=0):
    j = C[i0].argmax()
    i1 = R[:, j].argmax()
    x = np.zeros(len(R)); x[i0] += .5; x[i1] += .5
    y = np.zeros(R.shape[1]); y[j] = 1
    return x, y


def bbm_robust(R, C, rng, nu):
    """Robust BBM with noisy values (noise <= nu): returns profile and the bound alpha* + 2 eta + eps'."""
    x, y = approx_zero_sum(R - C, rng)
    eps_zs = zs_ne_err(R - C, x, y)
    noisy = lambda v: v + rng.uniform(-nu, nu, np.shape(v))
    ry, xc, xRy, xCy = noisy(R @ y), noisy(x @ C), noisy(x @ R @ y), noisy(x @ C @ y)
    gR, gC = ry.max() - xRy, xc.max() - xCy
    eta = 2 * nu
    if max(gR, gC) <= ALPHA:
        hit('bbm keep')
        return x, y, ALPHA + 2 * eta + 1e-12
    hit('bbm switch')
    if gR >= gC:
        b = ry.argmax(); g = min(gR, 1.0)
        d = C[b].argmax(); delta = (1 - g) / (2 - g)
        xo = np.zeros(len(R)); xo[b] = 1
        yo = (1 - delta) * y; yo[d] += delta
    else:  # mirror image: column player has the larger estimated regret
        b = xc.argmax(); g = min(gC, 1.0)
        d = R[:, b].argmax(); delta = (1 - g) / (2 - g)
        yo = np.zeros(R.shape[1]); yo[b] = 1
        xo = (1 - delta) * x; xo[d] += delta
    return xo, yo, (1 - ALPHA) / (2 - ALPHA) + 2 * eta + eps_zs + 1e-12


def alg1_robust(R, C, rng, nu):
    """Robust base algorithm (2/3-WSNE). Returns profile and bound 2/3 + 4 eta."""
    xs, ys = approx_zero_sum(R, rng)          # row maximizes R
    xh, yh = approx_zero_sum(C.T, rng)        # column player maximizes C: game C^T, rows = columns of C
    yh, xh = xh, yh
    vr = xs @ R @ ys + rng.uniform(-nu, nu)
    vc = xh @ C @ yh + rng.uniform(-nu, nu)
    eta = max(zs_ne_err(R, xs, ys), zs_ne_err(C.T, yh, xh), nu)
    swapped = vc > vr
    if swapped:  # WLOG v_c <= v_r: swap the players
        R, C = C.T, R.T
        xs, ys, xh, yh = yh, xh, ys, xs
        vr, vc = vc, vr
    if vr <= 2 / 3:
        out = (xh, ys); hit('alg1 step2')
    elif (xs @ C).max() <= 2 / 3:
        out = (step3_prune(R, xs, ys, rng), ys); hit('alg1 step3')
        mu = xs[out[0] == 0].sum()
        assert mu <= 8 * eta / 3 + 1e-12
    else:
        js = (xs @ C).argmax()
        ok = np.flatnonzero((R[:, js] > 1 / 3 - 4 * eta) & (C[:, js] > 1 / 3 - 4 * eta))
        assert ok.size > 0, "row of Step 4 must exist"
        x = np.zeros(len(R)); x[ok[0]] = 1
        y = np.zeros(R.shape[1]); y[js] = 1
        out = (x, y); hit('alg1 step4')
    x, y = out
    if swapped:
        x, y = y, x
        R, C = C.T, R.T
    return x, y, 2 / 3 + 4 * eta + 1e-12


def games(rng, n_each=60):
    for _ in range(n_each):
        k = int(rng.integers(2, 25))
        yield rng.random((k, k)), rng.random((k, k))
        yield (rng.random((k, k)) < .5) * 1.0, (rng.random((k, k)) < .5) * 1.0
        yield .5 + .5 * rng.random((k, k)), .5 + .5 * rng.random((k, k))
        I = np.eye(k); P = I[rng.permutation(k)]
        yield I, I                       # coordination
        yield I, P                       # pennies-like
        A = rng.random((k, k)); yield A, A.T
        A = .3 * rng.random((k, k)); A[rng.integers(k)] = 1; yield A, A.copy()      # common payoff, planted row
        A = .3 * rng.random((k, k)); A[:, rng.integers(k)] = 1; yield A, A + .05 * rng.random((k, k)) * (A < 1)


def main():
    n = 0
    for R, C in games(rng):
        x, y = dmp(R, C, int(rng.integers(len(R))))
        assert max(regrets(R, C, x, y)) <= .5 + 1e-12
        for nu in (0.0, 0.01, 0.05):
            x, y, bd = bbm_robust(R, C, rng, nu)
            assert max(regrets(R, C, x, y)) <= bd, (regrets(R, C, x, y), bd)
            x, y, bd = alg1_robust(R, C, rng, nu)
            assert max(ws_regrets(R, C, x, y)) <= bd, (ws_regrets(R, C, x, y), bd)
        n += 1
    print("algorithms: ok on", n, "games; branches", HITS)
    assert min(HITS.values()) >= 10 and len(HITS) == 5

    # Lower bound 1: hidden all-ones row. Row regret of any profile is exactly 1 - x_{i*}.
    for _ in range(200):
        k = int(rng.integers(2, 30)); s = int(rng.integers(k))
        A = np.zeros((k, k)); A[s] = 1
        x, y = rng.dirichlet(np.ones(k)), rng.dirichlet(np.ones(k))
        assert abs(regrets(A, 1 - A, x, y)[0] - (1 - x[s])) < 1e-12
        # WSNE with eps < 1 forces supp(x) = {i*}
        assert all(abs((A @ y).max() - (A @ y)[i] - 1) < 1e-12 for i in range(k) if i != s)
    print("hidden-row lemma: ok")

    # Lower bound 2: Ambainis parameters of the hidden-column family (Fearnley-Savani instance).
    for k in (2, 3, 4):
        cols = list(itertools.product(range(k), repeat=k))  # zero row of each column
        N = [tuple((r, j) for j, r in enumerate(rs)) for rs in cols]                  # every column has one zero
        Y = [(c, tuple((r, j) for j, r in enumerate(rs) if j != c)) for c in range(k)
             for rs in itertools.product(range(k), repeat=k - 1) for _ in [0]]
        # relation: y obtained from x by deleting the zero of one column
        rel = {}
        for x in N:
            for c in range(k):
                y = tuple(z for z in x if z[1] != c)
                rel.setdefault(x, []).append((y, [z for z in x if z[1] == c][0]))
        m = min(len(v) for v in rel.values())
        inv = {}
        for x, v in rel.items():
            for y, pos in v:
                inv.setdefault(y, []).append((x, pos))
        mp = min(len(v) for v in inv.values())
        l = max(sum(1 for _, p in v if p == q) for v in rel.values() for q in {p for _, p in v})
        lp = max(sum(1 for _, p in v if p == q) for v in inv.values() for q in {p for _, p in v})
        assert (m, mp, l, lp) == (k, k, 1, 1)
        assert len(inv) == k * k ** (k - 1)
    print("Ambainis parameters (m, m', l, l') = (k, k, 1, 1): ok")

    # Fearnley-Savani Lemma 4.1 on random profiles with y_c <= 1/2.
    for _ in range(300):
        k = int(rng.integers(2, 12)); c = int(rng.integers(k))
        C = np.ones((k, k))
        for j in range(k):
            if j != c:
                C[rng.integers(k), j] = 0
        R = 1 - C
        x = rng.dirichlet(np.ones(k) * rng.choice([.1, 1, 10]))
        y = rng.dirichlet(np.ones(k) * rng.choice([.1, 1, 10]))
        if y[c] > .5:
            yc = .5 * rng.random(); rest = np.delete(y, c); rest = rest / rest.sum() * (1 - yc)
            y = np.insert(rest, c, yc)
        assert y[c] <= .5 + 1e-12
        assert max(regrets(R, C, x, y)) > 1 / (6 * k)
    print("FS Lemma 4.1 spot check: ok")

    # Step 3 of the base algorithm needs a WSNE (not only an NE) of the zero-sum game (R, -R).
    eps, z = .02, .0139
    R = np.array([[.9, .9], [0, 0]]); C = np.full((2, 2), .5)
    xs, ys = np.array([1 - eps, eps]), np.array([.5, .5])
    assert zs_ne_err(R, xs, ys) <= eps and xs @ R @ ys > 2 / 3 - z + eps      # eps-NE, Step 2 passes
    assert (xs @ C).max() <= 2 / 3 - z + eps                                   # Step 3 returns (xs, ys)
    assert ws_regrets(R, C, xs, ys)[0] > .89                                   # not a 2/3-WSNE
    x2 = step3_prune(R, xs, ys, rng)
    assert ws_regrets(R, C, x2, ys)[0] == 0 and max(ws_regrets(R, C, x2, ys)) <= 2 / 3
    # a plain averaged multiplicative-weights run lands on such a profile
    xm, ym = hedge(R, 400, rng); e = zs_ne_err(R, xm, ym)
    assert xm[1] > 0 and e < .05 and xm @ R @ ym > 2 / 3 - z + e and (xm @ C).max() <= 2 / 3 - z + e
    assert ws_regrets(R, C, xm, ym)[0] > .89
    # the repair on random games: dropped mass and shift of the column payoffs are O(eps')
    for _ in range(3000):
        k = int(rng.integers(2, 20)); R = rng.random((k, k)) ** rng.choice([.3, 1, 3]); C = rng.random((k, k))
        x, y = hedge(R, int(rng.integers(5, 300)), rng); e = zs_ne_err(R, x, y)
        x2 = step3_prune(R, x, y, rng); mu = x[x2 == 0].sum()
        assert mu <= 8 * e / 3 + 1e-12
        assert np.abs(x2 @ C - x @ C).max() <= mu / (1 - mu) + 1e-12
    print("Step 3 repair: ok")

    # Lemma 4.1 in the stronger form: y_c <= 1/2 forces max regret >= 1/(4k) (column regret = xRy).
    for _ in range(2000):
        k = int(rng.integers(2, 12)); c = int(rng.integers(k))
        C = np.ones((k, k))
        for j in range(k):
            if j != c:
                C[rng.integers(k), j] = 0
        R = 1 - C
        x = rng.dirichlet(np.ones(k) * rng.choice([.05, 1, 10])); y = rng.dirichlet(np.ones(k))
        yc = .5 * rng.random(); y = np.insert(np.delete(y, c) / np.delete(y, c).sum() * (1 - yc), c, yc)
        rr, cr = regrets(R, C, x, y)
        assert abs(cr - x @ R @ y) < 1e-12 and max(rr, cr) >= 1 / (4 * k) - 1e-12
    print("hidden column, 1/(4k): ok")


if __name__ == "__main__":
    main()
