"""Partial search (N = K b items, one marked, output its block): BSS Gram SDP reduced by the S_b wr S_K symmetry.
Oracle: controlled phase, O_x|i> = (-1)^[i=x]|i>, plus a null index 0 (strongest standard model).
Gram matrix of a symmetric algorithm: diag 1, a (same block, x != y), c (different blocks).
Per query: P^(i) for i in [N] is Stab(i)-invariant; PSD iff a 3x3 block Z (basis e_i, 1_{B(i)-i}, 1_rest, normalized)
and three scalars s1 (std of B(i)-i), s2 (block-std of the rest blocks), s3 (in-block std of the rest) are >= 0.
Null P^(0) is G-invariant with eigenvalues R1 (all ones), R2 (block std), R3 (in-block std) >= 0.
usage: psym.py selftest | psym.py N K T [exact|prob]"""
import os, sys
for _v in ("RAYON_NUM_THREADS", "OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"): os.environ[_v] = "1"
import numpy as np, cvxpy as cp

def step_terms(Z, s, R, N, K):
    """(diag, a_before, a_after, c_before, c_after) of sum_i P^(i) and sum_i E_i o P^(i), linear in the variables.
    Weighted (well-scaled) variables: s = (S1, S2, S3) = eigenvalues s1, s2, s3 times multiplicities b-2, K-2, (K-1)(b-1);
    R = (w1, w2, w3) = null eigenvalues R1, R2, R3 times multiplicities 1, K-1, K(b-1), divided by N."""
    b = N // K
    S1, S2, S3 = s[0], s[1], s[2]
    z11, z22, z33, z12, z13, z23 = Z[0, 0], Z[1, 1], Z[2, 2], Z[0, 1], Z[0, 2], Z[1, 2]
    r1 = R[0] + R[1] + R[2]; r2 = R[0] + R[1] - R[2] / (b - 1); r3 = R[0] - R[1] / (K - 1)
    diag = z11 + z22 + z33 + S1 + S2 + S3 + r1
    q12 = z12 / np.sqrt(b - 1); q13 = z13 / np.sqrt(N - b); q23 = z23 / np.sqrt((b - 1) * (N - b))
    a_rest = (b - 2) / (b - 1) * z22 - S1 / (b - 1) + z33 + S2 - S3 / (b - 1) + r2
    c_rest = 2 * (b - 1) * q23 + (K - 2) / (K - 1) * z33 - S2 / (K - 1) + r3
    return diag, 2 * q12 + a_rest, -2 * q12 + a_rest, 2 * q13 + c_rest, -2 * q13 + c_rest

def solve(N, K, T, mode="exact", verbose=False):
    """exact: min c_T (exact block identification possible iff <= 0); prob: max success probability"""
    b = N // K; assert N == K * b and K >= 2 and b >= 3
    a, c = 1.0, 1.0; cons = []; solve.steps = []
    for t in range(T):
        Z = cp.Variable((3, 3), PSD=True); s = cp.Variable(3, nonneg=True); R = cp.Variable(3, nonneg=True)
        if K == 2: cons += [s[1] == 0]   # no block-std irrep among the K-1 = 1 rest blocks
        d, ab, aa, cb, ca = step_terms(Z, s, R, N, K)
        trip = [d == 1, ab == a, cb == c]; cons += trip; solve.steps.append((trip, Z, s, R)); a, c = aa, ca
    if mode == "exact":
        prob = cp.Problem(cp.Minimize(c), cons)
    else:   # Gamma_j: in diag g1, in off g2, out diag g3, out same-block off g4, out diff-block off g5, cross g6
        g = cp.Variable(6); W = cp.Variable((2, 2), PSD=True)
        # trivial 2x2 on normalized (1_in, 1_out): [[g1+(b-1)g2, sqrt(b(N-b)) g6], [., g3+(b-1)g4+(N-2b)g5]]
        cons += [W[0, 0] == g[0] + (b - 1) * g[1], W[1, 1] == g[2] + (b - 1) * g[3] + (N - 2 * b) * g[4],
                 W[0, 1] == np.sqrt(b * (N - b)) * g[5], g[0] - g[1] >= 0, g[2] - g[3] >= 0,
                 g[0] + (K - 1) * g[2] == 1, g[1] + (K - 1) * g[3] == a, 2 * g[5] + (K - 2) * g[4] == c]
        if K >= 3: cons += [g[2] + (b - 1) * g[3] - b * g[4] >= 0]
        prob = cp.Problem(cp.Maximize(g[0]), cons)
    prob.solve(solver=cp.CLARABEL, verbose=verbose, tol_gap_abs=1e-9, tol_gap_rel=1e-9, tol_feas=1e-9, max_iter=500)
    assert prob.status in ("optimal", "optimal_inaccurate"), prob.status; solve.status = prob.status
    return prob.value

def full(N, K, T, mode="exact"):
    """unreduced BSS SDP with null index (small N only)"""
    b = N // K; blk = np.arange(N) // b; M = np.ones((N, N)); cons = []
    for t in range(T):
        G = [cp.Variable((N, N), PSD=True) for i in range(N + 1)]
        cons.append(M == sum(G))
        M = G[N] + sum(cp.multiply(np.outer(e := np.where(np.arange(N) == i, -1., 1.), e), G[i]) for i in range(N))
    diff = (blk[:, None] != blk[None, :])
    if mode == "exact":
        prob = cp.Problem(cp.Minimize(cp.sum(cp.multiply(diff, M)) / diff.sum()), cons)
    else:
        L = [cp.Variable((N, N), PSD=True) for z in range(K)]; cons.append(M == sum(L))
        prob = cp.Problem(cp.Maximize(sum(L[blk[x]][x, x] for x in range(N)) / N), cons)
    prob.solve(solver=cp.CLARABEL); assert prob.status in ("optimal", "optimal_inaccurate"); return prob.value

def check_terms(N, K, trials=3, seed=1):
    """explicit Stab(i)-invariant matrices from random parameters: eigenvalues and orbit sums match step_terms"""
    rng = np.random.default_rng(seed); b = N // K; blk = np.arange(N) // b
    for _ in range(trials):
        p = rng.normal(size=9); r = rng.normal(size=3)   # p1..p6, q12, q13, q23 ; r1, r2, r3
        def Pi(i):
            P = np.zeros((N, N))
            for x in range(N):
                for y in range(N):
                    ox = 0 if x == i else (1 if blk[x] == blk[i] else 2); oy = 0 if y == i else (1 if blk[y] == blk[i] else 2)
                    o = tuple(sorted((ox, oy)))
                    if o == (0, 0): v = p[0]
                    elif o == (1, 1): v = p[1] if x == y else p[2]
                    elif o == (2, 2): v = p[3] if x == y else (p[4] if blk[x] == blk[y] else p[5])
                    else: v = {(0, 1): p[6], (0, 2): p[7], (1, 2): p[8]}[o]
                    P[x, y] = v
            return P
        P0 = np.where(np.eye(N) > 0, r[0], np.where(blk[:, None] == blk[None, :], r[1], r[2]))
        Ps = [Pi(i) for i in range(N)]
        Mb = P0 + sum(Ps); Ma = P0 + sum(np.outer(e := np.where(np.arange(N) == i, -1., 1.), e) * Ps[i] for i in range(N))
        # parameters -> (Z, s, R)
        p1, p2, p3, p4, p5, p6, q12, q13, q23 = p
        Z = np.array([[p1, np.sqrt(b - 1) * q12, np.sqrt(N - b) * q13],
                      [np.sqrt(b - 1) * q12, p2 + (b - 2) * p3, np.sqrt((b - 1) * (N - b)) * q23],
                      [np.sqrt(N - b) * q13, np.sqrt((b - 1) * (N - b)) * q23, p4 + (b - 1) * p5 + (N - 2 * b) * p6]])
        s = np.array([p2 - p3, (p4 + (b - 1) * p5 - b * p6) if K >= 3 else Z[2, 2], p4 - p5])
        R = np.array([r[0] + (b - 1) * r[1] + (N - b) * r[2], r[0] + (b - 1) * r[1] - b * r[2], r[0] - r[1]])
        sw = s * np.array([b - 2, K - 2, (K - 1) * (b - 1)]); Rw = R * np.array([1, K - 1, K * (b - 1)]) / N
        ev = np.sort(np.linalg.eigvalsh(Ps[0])); mult = [(s[0], b - 2), (s[1], K - 2), (s[2], (K - 1) * (b - 1))]
        pred = np.sort(np.concatenate([np.linalg.eigvalsh(Z)] + [[v] * m for v, m in mult]))
        assert np.allclose(ev, pred), (ev, pred)
        ev0 = np.sort(np.linalg.eigvalsh(P0)); pred0 = np.sort([R[0]] + [R[1]] * (K - 1) + [R[2]] * (K * (b - 1)))
        assert np.allclose(ev0, pred0)
        d, ab, aa, cb, ca = step_terms(Z, sw, Rw, N, K)
        assert np.allclose([Mb[0, 0], Mb[0, 1], Ma[0, 1], Mb[0, b], Ma[0, b], Ma[0, 0]], [d, ab, aa, cb, ca, d])
        assert np.allclose(Mb, Mb[0, 0] * np.eye(N) + np.where(np.eye(N) > 0, 0, np.where(blk[:, None] == blk[None, :], ab, cb)))

if __name__ == "__main__":
    if sys.argv[1] == "selftest":
        for N, K in [(9, 3), (12, 4), (8, 2), (12, 3)]: check_terms(N, K)
        for N, K, T in [(9, 3, 1), (9, 3, 2), (8, 2, 2), (12, 3, 2), (12, 4, 2)]:
            for mode in ("exact", "prob"):
                r, f = solve(N, K, T, mode), full(N, K, T, mode)
                print(N, K, T, mode, round(r, 6), round(f, 6)); assert abs(r - f) < 1e-3   # full Clarabel is inaccurate at 12,3,2 (SCS gives -1.6e-5, reduced -5e-8)
        print("selftest ok")
    else:
        N, K, T = map(int, sys.argv[1:4]); print(solve(N, K, T, sys.argv[4] if len(sys.argv) > 4 else "exact"))
