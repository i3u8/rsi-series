"""Checks for quantum single-node PageRank estimation (README.md).

1. Backward push: invariant, residual bound, cost bounds (Thm 1.1 of 2403.12648, explicit constants).
2. Bidirectional variable Z = r(X)/r_max in [0,1], E[r(X)] = pi(t) - (1/n) sum p, Var bound.
3. Algorithm A (push + amplitude estimation): full run with the outcome distribution [4] of
   amplitude estimation sampled exactly for the mean under the truncated (L-step) walk law pi_L, so the
   truncation bias is part of the test; output within (1 +- c) pi(t); worst-case cap on B;
   cost against min(sqrt(n)/c, (nD)^(1/3) c^(-2/3)).
4. Out-degree 1 (README Theorem 3): head/tail identity, Abel summation, tree-size bound T0, cost balance;
   and the stop rule end to end with worst-case errors: every tree-size estimate T_l (l >= 1) at (1 +- c/4),
   capped at T0, T_0 = 1 exact, the tail estimated under the truncated walk law with the full amplitude
   estimation error, all four sign combinations; queries counted with 12 per walk step.
5. Lower-bound family G_x: degrees, sizes, gap pi_x(t)/pi_0(t), locality (each oracle answer reads one bit of x).
6. The hard pair of Thm 7.1 of 2403.12648 (simple version): in class and gap.
"""
import math
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla

ALPHA = 0.2
RNG = np.random.default_rng(12345)


# ---------- graph helpers: out[u] = list of children, inn[v] = list of parents (order = slot order) ----------
def inn_from_out(out):
    inn = [[] for _ in out]
    for u, ch in enumerate(out):
        for w in ch:
            inn[w].append(u)
    return inn


def pagerank(out):
    n = len(out)
    rows, cols, vals = [], [], []
    for u, ch in enumerate(out):
        assert len(ch) >= 1
        for w in ch:
            rows.append(w); cols.append(u); vals.append(1.0 / len(ch))
    PT = sp.csr_matrix((vals, (rows, cols)), shape=(n, n))
    A = sp.identity(n, format="csc") - (1 - ALPHA) * PT.tocsc()
    return spla.spsolve(A, np.full(n, ALPHA / n))


def ppr_to_target(out, t):
    """pi(s,t) for all s: solve x = alpha e_t + (1-alpha) P x."""
    n = len(out)
    rows, cols, vals = [], [], []
    for u, ch in enumerate(out):
        for w in ch:
            rows.append(u); cols.append(w); vals.append(1.0 / len(ch))
    P = sp.csr_matrix((vals, (rows, cols)), shape=(n, n))
    A = sp.identity(n, format="csc") - (1 - ALPHA) * P.tocsc()
    e = np.zeros(n); e[t] = ALPHA
    return spla.spsolve(A, e)


def push(out, inn, t, eps, state=None):
    """ApproxContributions(t, alpha, eps); continues from state; returns (p, r, cost, pushes)."""
    if state is None:
        p, r, cost, pushes = {}, {t: 1.0}, 0, 0
    else:
        p, r, cost, pushes = state
    stack = [v for v, x in r.items() if x > eps]
    while stack:
        v = stack.pop()
        rv = r.get(v, 0.0)
        if rv <= eps:
            continue
        p[v] = p.get(v, 0.0) + ALPHA * rv
        r[v] = 0.0
        pushes += 1
        cost += 1 + len(inn[v])          # indeg query + one parent query per parent
        for u in inn[v]:
            r[u] = r.get(u, 0.0) + (1 - ALPHA) * rv / len(out[u])
            cost += 1                      # outdeg(u)
            if r[u] > eps:
                stack.append(u)
    return p, r, cost, pushes


# ---------- graph families ----------
def random_digraph(n, avg):
    out = []
    for u in range(n):
        k = max(1, RNG.poisson(avg))
        out.append(list(RNG.choice(n, size=k, replace=False)))
    return out


def skewed_digraph(n, avg):
    """Heavy in-degrees: targets drawn from a Zipf-like law."""
    w = 1.0 / np.arange(1, n + 1) ** 0.9
    w /= w.sum()
    perm = RNG.permutation(n)
    out = []
    for u in range(n):
        k = max(1, RNG.poisson(avg))
        out.append(list(set(perm[RNG.choice(n, size=k, p=w)].tolist())))
    return out


def random_functional(n):
    return [[int(RNG.integers(n))] for _ in range(n)]


def lb_family(N_slots_per_v, K, k_out, y, ones):
    """Lower-bound family G_x (README.md, Theorem 2). Slots i = (v, j), v < K, j < d.
    x_i = 1 (i in ones): parent(v, j) = s_i and s_i -> v, w(i) -> z_i.
    x_i = 0:             parent(v, j) = w(i) and w(i) -> v, s_i -> z_i.
    Returns out-lists, the slot owner map, and node index groups."""
    d = N_slots_per_v
    N = d * K
    idx = {}
    nxt = [0]

    def new(name):
        idx[name] = nxt[0]; nxt[0] += 1; return idx[name]

    t = new(("t",))
    V = [new(("v", a)) for a in range(K)]
    if k_out == 1:
        Wn = N
        wslot = lambda a, j: a * d + j
    else:
        Wn = max(d, K)
        wslot = lambda a, j: (a + j) % Wn
    W = [new(("w", b)) for b in range(Wn)]
    S = [new(("s", i)) for i in range(N)]
    Z = [new(("z", i)) for i in range(N)]
    Y = [[new(("y", i, q)) for q in range(y)] for i in range(N)]
    sinks = [new(("x", q)) for q in range(max(d, 1))] if k_out > 1 else []
    n = nxt[0]
    out = [[] for _ in range(n)]
    out[t] = [t]
    for a in range(K):
        out[V[a]] = [t]
    for i in range(N):
        out[Z[i]] = [Z[i]]
        for q in range(y):
            out[Y[i][q]] = [S[i]]
    for q in sinks:
        out[q] = [q]
    # slot edges in slot order; W out-lists in slot order, then padding
    parents_of_v = [[None] * d for _ in range(K)]
    for a in range(K):
        for j in range(d):
            i = a * d + j
            b = wslot(a, j)
            if i in ones:
                parents_of_v[a][j] = S[i]
                out[S[i]] = [V[a]]
                out[W[b]].append(Z[i])
            else:
                parents_of_v[a][j] = W[b]
                out[S[i]] = [Z[i]]
                out[W[b]].append(V[a])
    if k_out > 1:
        for b in range(Wn):
            q = 0
            while len(out[W[b]]) < k_out:
                out[W[b]].append(sinks[q % len(sinks)]); q += 1
            assert len(out[W[b]]) == k_out
    inn = inn_from_out(out)
    # force parent order of v = slot order (inn_from_out may differ)
    for a in range(K):
        inn[V[a]] = parents_of_v[a]
    return out, inn, dict(t=t, V=V, W=W, S=S, Z=Z, n=n, N=N)


# ---------- 1 + 2: push invariant, residual bound, cost bounds, variance ----------
def check_push(out, t, eps, label):
    inn = inn_from_out(out)
    n = len(out)
    m = sum(len(c) for c in out)
    din = np.array([len(x) for x in inn]); dout = np.array([len(x) for x in out])
    pr = pagerank(out)
    pst = ppr_to_target(out, t)
    assert abs(pst.mean() - pr[t]) < 1e-12 * max(1, n)
    p, r, cost, pushes = push(out, inn, t, eps)
    # invariant: pi(s,t) = p(s) + sum_v pi(s,v) r(v), checked for 40 sources s via PPR rows
    rv = np.zeros(n); pv = np.zeros(n)
    for v, x in r.items(): rv[v] = x
    for v, x in p.items(): pv[v] = x
    # sum_v pi(s,v) r(v) = alpha * [(I-(1-a)P)^{-1} r](s)
    rows, cols, vals = [], [], []
    for u, ch in enumerate(out):
        for w in ch:
            rows.append(u); cols.append(w); vals.append(1.0 / len(ch))
    P = sp.csr_matrix((vals, (rows, cols)), shape=(n, n))
    rhs = spla.spsolve(sp.identity(n, format="csc") - (1 - ALPHA) * P.tocsc(), ALPHA * rv)
    assert np.max(np.abs(pst - (pv + rhs))) < 1e-9, "push invariant"
    assert rv.max() <= eps + 1e-15, "residual bound"
    assert np.all(pv <= pst + 1e-12) and np.all(pst - pv <= eps + 1e-12), "reserve bounds (Thm 2.2)"
    S = float(pr @ rv)                       # E_{X~pi}[r(X)]
    assert abs(pr[t] - (pv.sum() / n + S)) < 1e-12, "bidirectional identity"
    var = float(pr @ rv ** 2) - S ** 2
    assert var <= eps * pr[t] + 1e-15, "variance bound"
    npi = n * pr[t]
    b_in = npi * max(din) / (ALPHA * eps)
    b_out = float(pst @ dout) / ((1 - ALPHA) * ALPHA * eps)
    assert b_out <= npi * max(dout) / ((1 - ALPHA) * ALPHA * eps) + 1e-9
    b_m = npi * math.sqrt(m / (1 - ALPHA)) / (ALPHA * eps)
    assert pushes <= npi / (ALPHA * eps) + 1e-9, "push count"
    # cost = pushes + sum din over pushes + sum din over pushes (outdeg queries) <= pushes + 2 min(...)
    assert cost <= pushes + 2 * min(b_in, b_out, b_m) + 1e-9, "push cost bound"
    print(f"  push ok [{label}] n={n} m={m} eps={eps:.2e} pushes={pushes} cost={cost} "
          f"min-bound={min(b_in, b_out, b_m):.0f} Var/(eps*pi)={var / (eps * pr[t]):.3f}")


# ---------- 3: amplitude estimation sampled from its exact outcome law ----------
def ae_sample(a, M, size):
    """Amplitude estimation [4] with M Grover powers: returns `size` estimates of a."""
    th = math.asin(math.sqrt(min(max(a, 0.0), 1.0))) / math.pi
    yv = np.arange(M)

    def law(tt):
        dlt = tt - yv / M
        num = np.sin(math.pi * M * dlt) ** 2
        den = (M * np.sin(math.pi * dlt)) ** 2
        with np.errstate(invalid="ignore", divide="ignore"):
            pr = np.where(den < 1e-300, 1.0, num / np.where(den < 1e-300, 1.0, den))
        return pr

    pdist = 0.5 * (law(th) + law(1 - th))
    pdist /= pdist.sum()
    ys = RNG.choice(M, size=size, p=pdist)
    return np.sin(math.pi * ys / M) ** 2


def truncated_law(out, L):
    """Stop-node law of the alpha-discounted walk from a uniform node, forced to stop after L steps."""
    n = len(out)
    rows, cols, vals = [], [], []
    for u, ch in enumerate(out):
        for w in ch:
            rows.append(w); cols.append(u); vals.append(1.0 / len(ch))
    PT = sp.csr_matrix((vals, (rows, cols)), shape=(n, n))
    cur = np.full(n, 1.0 / n)
    law = np.zeros(n)
    for _ in range(L):
        law += ALPHA * cur
        cur = (1 - ALPHA) * (PT @ cur)
    return law + cur          # walks still alive after L steps stop where they are


def algorithm_A(out, t, c, walk_len, reps=9, C=24.0):
    """Budget doubling over B (capped); guesses g >= r_max/(cB)^2; push capped by B and rolled back to the last
    completed threshold stage; AE on Z = r(X)/r_max under the truncated walk law. Returns (estimate, queries, capped)."""
    inn = inn_from_out(out)
    n = len(out)
    pr = pagerank(out)
    piL = truncated_law(out, walk_len)        # the law AE actually samples
    assert np.abs(piL - pr).sum() <= 2 * (1 - ALPHA) ** walk_len + 1e-12, "truncation TV bound"
    queries = 0
    B = 1
    Bcap = 2 * math.ceil(4 / math.sqrt(ALPHA)) * math.sqrt(n) / c
    while True:
        state, eps = None, 1.0
        while True:                                   # lower the threshold while the push fits in B
            trial = push(out, inn, t, eps / 2, None if state is None else
                         (dict(state[0]), dict(state[1]), state[2], state[3]))
            if trial[2] > B:
                break
            state, eps = trial, eps / 2
            if eps < 1e-12:
                break
        if state is None:
            state = ({}, {t: 1.0}, 0, 0)
        p, r, pcost, _ = state
        queries += pcost + B   # the aborted last trial costs at most B
        rmax = max(max(r.values()), 1e-300)
        R0 = sum(p.values()) / n
        S = sum(pr[v] * x for v, x in r.items())
        SL = sum(piL[v] * x for v, x in r.items())
        assert abs(SL - S) <= rmax * (1 - ALPHA) ** walk_len + 1e-15 <= c * pr[t] / 10 + 1e-15, "truncation bias"
        assert rmax <= 1.0 + 1e-12, "completed stage keeps r_max <= 1"
        a = SL / rmax
        g = 0.5
        pi_hat = R0 + SL
        while g >= rmax / (c * B) ** 2 and g >= ALPHA / (8 * n):
            M = max(4, int(math.ceil(C * math.sqrt(rmax / g) / c)))
            est = np.median(ae_sample(a, M, reps))
            queries += reps * M * walk_len
            pi_hat = R0 + rmax * est
            if pi_hat >= 2 * g:
                return pi_hat, queries, False
            g /= 2
        if B >= Bcap:
            return pi_hat, queries, True      # worst-case stop (only after an AE failure)
        B *= 2


def check_algorithm_A():
    c = 0.2
    fails = 0
    runs = 0
    worst = 0.0
    for trial in range(30):
        n = int(RNG.integers(300, 2500))
        kind = trial % 3
        out = random_digraph(n, 3) if kind == 0 else skewed_digraph(n, 4) if kind == 1 else random_functional(n)
        inn = inn_from_out(out)
        pr = pagerank(out)
        t = int(np.argmin(pr)) if trial % 2 == 0 else int(RNG.integers(n))
        m = sum(len(x) for x in out)
        D = min(max(len(x) for x in inn), max(len(x) for x in out), math.sqrt(m))
        L = int(math.ceil(math.log(10 * n / (c * ALPHA)) / -math.log(1 - ALPHA)))
        est, q, capped = algorithm_A(out, t, c, L)
        assert not capped
        runs += 1
        if abs(est - pr[t]) > c * pr[t]:
            fails += 1
        # normalised by the median repetitions (9) and the AE constant (24)
        ratio = q / (9 * 24 * L * min(math.sqrt(n) / c, (n * D) ** (1 / 3) * c ** (-2 / 3)))
        worst = max(worst, ratio)
    print(f"  algorithm A: {runs} runs, {fails} outside (1 +- c), max cost/(9*24*L * min(sqrt(n)/c,(nD)^1/3 c^-2/3)) = {worst:.1f}")
    assert fails <= 1
    assert worst < 64


# ---------- 4: out-degree-1 algorithm B identities ----------
def check_functional(n, t=None):
    out = random_functional(n)
    if t is None:
        indeg = np.bincount([c[0] for c in out], minlength=n)
        t = int(np.argmax(indeg))
    inn = inn_from_out(out)
    pr = pagerank(out)
    pi = pr[t]
    f = np.array([c[0] for c in out])
    # level sizes of the unfolded backward tree (with multiplicity)
    H = 200
    A = [1]
    cnt = np.zeros(n); cnt[t] = 1
    for _ in range(H):
        new = np.zeros(n)
        np.add.at(new, np.arange(n), cnt[f])   # x counts paths of length l+1 ending... via f(x)
        cnt = new
        A.append(cnt.sum())
    A = np.array(A)
    full = ALPHA / n * sum((1 - ALPHA) ** l * A[l] for l in range(H + 1))
    assert abs(full - pi) < 1e-9 * pi, "series identity"
    for h in [1, 3, 6, 10]:
        head = ALPHA / n * sum((1 - ALPHA) ** l * A[l] for l in range(h))
        # tail = (1-a)^h P_{X~pi}(f^h(X)=t)
        fh = np.arange(n)
        for _ in range(h):
            fh = f[fh]
        ptail = pr[fh == t].sum()
        r = (1 - ALPHA) ** h
        assert abs(head + r * ptail - pi) < 1e-10, "head/tail identity"
        assert ptail <= pi / r + 1e-12
        T = np.cumsum(A)
        abel = (1 - ALPHA) ** (h - 1) * T[h - 1] + sum(ALPHA * (1 - ALPHA) ** l * T[l] for l in range(h - 1))
        assert abs(abel - sum((1 - ALPHA) ** l * A[l] for l in range(h))) < 1e-8 * abel, "Abel summation"
        assert T[h - 1] <= n * pi / (ALPHA * (1 - ALPHA) ** (h - 1)) + 1e-9, "tree-size bound"
    # T0 = 8 sqrt(n)/(alpha(1-alpha)) bounds T_{h-1} for every guess g > pi/8 (h chosen from g)
    T0 = 8 * math.sqrt(n) / (ALPHA * (1 - ALPHA))
    Tc = np.cumsum(A)
    for g in pi * np.array([0.1251, 0.2, 0.5, 1.0, 2.0, 8.0]):
        hg = max(0, int(math.floor(math.log(min(1.0, math.sqrt(n) * g)) / math.log(1 - ALPHA))))
        if hg >= 1:
            assert Tc[hg - 1] <= T0, "T0 bound for g > pi/8"
    # cost balance with r ~ sqrt(n) pi
    h = max(0, int(math.floor(math.log(min(1.0, math.sqrt(n) * pi)) / math.log(1 - ALPHA))))
    r = (1 - ALPHA) ** h
    T = A[:max(h, 1)].sum()
    cost = math.sqrt(max(h, 1) * T) + math.sqrt(r / pi)
    assert cost <= 3 * math.sqrt(max(h, 1) / ALPHA) * n ** 0.25 + 3, "n^(1/4) balance"
    return cost / n ** 0.25


def algB_stop_rule(f, t, c, s_head, s_tail):
    """Algorithm B with worst-case errors inside the stated guarantees. Returns (g/pi at stop, queries)."""
    n = len(f)
    out = [[int(x)] for x in f]
    pr = pagerank(out)
    pi = pr[t]
    L = int(math.ceil(math.log(10 * n / (c * ALPHA)) / -math.log(1 - ALPHA)))
    piL = truncated_law(out, L)
    H = 60 + int(math.log(n) / ALPHA)
    cnt = np.zeros(n); cnt[t] = 1; A = [1.0]; hit = [cnt.copy()]
    for _ in range(H):
        cnt = cnt[f]; A.append(cnt.sum()); hit.append(cnt.copy())   # hit[l][x] = [f^l(x) = t]
    A = np.array(A); T = np.cumsum(A)
    T0 = 8 * math.sqrt(n) / (ALPHA * (1 - ALPHA))
    C = 16 * math.pi
    g, queries = 0.5, 0.0
    while g >= ALPHA / (8 * n):
        h = max(0, math.floor(math.log(min(1.0, math.sqrt(n) * g)) / math.log(1 - ALPHA)))
        r = (1 - ALPHA) ** h
        if g > pi / 8 and h >= 1:
            assert T[h - 1] <= T0, "T0 bound"
        Th = np.minimum(T[:max(h, 1)] * (1 + s_head * c / 4), T0)  # an overflow answer is replaced by T0
        Th[0] = 1.0                                                   # level 0 is not estimated
        head = 0.0
        if h >= 1:
            head = ALPHA / n * ((1 - ALPHA) ** (h - 1) * Th[h - 1]
                                + sum(ALPHA * (1 - ALPHA) ** l * Th[l] for l in range(h - 1)))
            queries += sum(12 * math.sqrt(l * T0) / (c / 4) ** 1.5 for l in range(1, h))
        pL = float(piL @ hit[h])                       # Pr_{X ~ pi_L}[f^h(X) = t]
        M = math.ceil(C * math.sqrt(r / g) / c)
        err = 2 * math.pi * math.sqrt(pL) / M + math.pi ** 2 / M ** 2
        est = head + r * min(1.0, max(0.0, pL + s_tail * err))
        queries += M * (L + h)
        if est >= 2 * g:
            assert g <= pi, ("stopped too early", g, pi)
            assert abs(est - pi) <= c * pi, ("error", est, pi)
            return g / pi, queries
        g /= 2
    raise AssertionError("no stop")


def thm2a_family(d, kappa=2):
    """Out-degree-1 family of README Theorem 2(a) at x = 0 (t = 0 with a self-loop, v = 1)."""
    f = [0, 0]
    for _ in range(d):
        w = len(f); f.append(1)
        s, z = w + 1, w + 2; f += [z, z]
        f += [s] * (kappa * d)
    return np.array(f)


def check_algorithm_B():
    fams = []
    for d in (10, 30, 60):
        fams.append((f"Thm 2(a) family d={d}", thm2a_family(d), 0))
    for n, cyc in ((2000, 2), (20000, 2), (5000, 3)):
        f = RNG.integers(0, n, size=n)
        for j in range(cyc):
            f[j] = (j + 1) % cyc                  # t = 0 on a cycle of length cyc
        f[cyc:cyc + int(math.sqrt(n))] = 0        # in-degree about sqrt(n) at t
        fams.append((f"random, {cyc}-cycle, n={n}", f, 0))
    for label, f, t in fams:
        n = len(f)
        worst = 0.0
        for c in (0.5, 0.1):
            for sh in (1, -1):
                for st in (1, -1):
                    gr, q = algB_stop_rule(f, t, c, sh, st)
                    worst = max(worst, q / (n ** 0.25 * c ** -1.5 * math.log(n) ** 1.5))
        print(f"  algorithm B stop rule [{label}] n={n}: 8 runs stop at g <= pi with error <= c pi; "
              f"max queries/(n^1/4 c^-3/2 ln^1.5 n) = {worst:.0f}")
        assert worst < 2000


# ---------- 5: lower-bound family ----------
def check_lb(d, K, k_out, kappa, label):
    y = kappa * K * (1 if k_out > 1 else d)
    out0, inn0, ix = lb_family(d, K, k_out, y, set())
    n, N, t = ix["n"], ix["N"], ix["t"]
    pr0 = pagerank(out0)
    i_star = int(RNG.integers(N))
    out1, inn1, _ = lb_family(d, K, k_out, y, {i_star})
    pr1 = pagerank(out1)
    gap = pr1[t] / pr0[t]
    # degrees and sizes identical for all x
    assert [len(x) for x in out0] == [len(x) for x in out1]
    assert [len(x) for x in inn0] == [len(x) for x in inn1]
    m = sum(len(x) for x in out0)
    din = max(len(x) for x in inn0); dout = max(len(x) for x in out0)
    # locality: every changed list entry belongs to slot i_star's gadget
    a, j = divmod(i_star, d)
    touched = {ix["V"][a], ix["S"][i_star], ix["Z"][i_star]} | {ix["W"][b] for b in range(len(ix["W"]))}
    for u in range(n):
        if out0[u] != out1[u] or inn0[u] != inn1[u]:
            assert u in touched
            if u in ix["W"]:
                diff = [q for q in range(len(out0[u])) if out0[u][q] != out1[u][q]]
                assert len(diff) == 1     # exactly the position of slot i_star
            if u == ix["V"][a]:
                diff = [q for q in range(d) if inn0[u][q] != inn1[u][q]]
                assert diff == [j]
    D = min(din, dout, math.sqrt(m))
    print(f"  LB [{label}] n={n} m={m} Din={din} Dout={dout} N={N} gap={gap:.2f} "
          f"sqrt(N)={math.sqrt(N):.1f} (nD)^1/4={(n * D) ** 0.25:.1f} n^1/4={n ** 0.25:.1f}")
    return gap, n, N, D


# ---------- 6: hard pair of Thm 7.1 (2403.12648), simple version ----------
def check_paper_pair(K, d):
    # t <- V (K nodes, out-degree 1); v <- d parents: one exclusive U node, d-1 W nodes (out-degree d);
    # Y (|Y| = K) -> u* in H_1, self-loops in H_0.
    def build(on):
        out = []
        t = 0; out.append([0])
        V = list(range(1, 1 + K)); out += [[t] for _ in V]
        U = list(range(len(out), len(out) + K)); out += [[V[a]] for a in range(K)]
        Wn = max(d, K)
        W = list(range(len(out), len(out) + Wn)); out += [[] for _ in W]
        for a in range(K):
            for j in range(d - 1):
                out[W[(a + j) % Wn]].append(V[a])
        X = list(range(len(out), len(out) + d)); out += [[x] for x in X]
        for b in W:
            q = 0
            while len(out[b]) < d:
                out[b].append(X[q % d]); q += 1
        Y = list(range(len(out), len(out) + K)); out += [[U[0]] if on else [None] for _ in range(K)]
        for q, yv in enumerate(Y):
            if not on:
                out[yv] = [yv]
        return out
    o0, o1 = build(False), build(True)
    p0, p1 = pagerank(o0)[0], pagerank(o1)[0]
    n = len(o0)
    print(f"  paper pair K={K} d={d}: n={n} gap={p1 / p0:.2f}, classical min(dK, n/K)={min(d * K, n / K):.0f}, "
          f"quantum sqrt-version={math.sqrt(min(d * K, n / K)):.1f}")
    assert p1 / p0 > 1.2
    assert max(len(x) for x in o0) <= d


if __name__ == "__main__":
    print("1-2. push invariant, residuals, variance, cost")
    for trial in range(6):
        n = 400 + 200 * trial
        out = random_digraph(n, 3) if trial % 2 == 0 else skewed_digraph(n, 5)
        pr = pagerank(out)
        for t in [int(np.argmin(pr)), int(np.argmax(pr))]:
            for eps in [1e-1, 1e-2, 1e-3]:
                check_push(out, t, eps, "random" if trial % 2 == 0 else "skewed")
    print("3. algorithm A (push + amplitude estimation)")
    check_algorithm_A()
    print("4. algorithm B (out-degree 1): identities and n^(1/4) balance")
    worst = max(check_functional(n) for n in [500, 2000, 8000, 20000])
    print(f"  max cost/n^(1/4) = {worst:.2f}")
    check_algorithm_B()
    print("5. lower-bound family G_x")
    for (d, K, k, kap) in [(8, 4, 8, 3), (16, 4, 16, 3), (24, 5, 24, 3)]:
        gap, n, N, D = check_lb(d, K, k, kap, "general")
        assert gap >= 1.5
        assert N == d * K and N * kap * K <= n
    for d in [10, 20, 40]:
        gap, n, N, D = check_lb(d, 1, 1, 2, "out-degree 1")
        assert gap >= 1.5 and N == d and n <= 3 * d * d + 3 * d + 2
    print("6. hard pair of Thm 7.1")
    for (K, d) in [(8, 8), (12, 6), (20, 20)]:
        check_paper_pair(K, d)
    print("ALL CHECKS PASSED")
