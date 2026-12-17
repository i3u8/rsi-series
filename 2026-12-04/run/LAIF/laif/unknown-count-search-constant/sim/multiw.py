"""Zero-error search with the number of marked items unknown but in a finite set S: the Gram program over all
algorithms (controlled phase query, any halting measurement after each query), reduced by S_N symmetry.
Inputs: subsets x of [N] with |x| in S, viewed in (C^2)^{(x)N} (bit 1 = marked = spin down). Schur-Weyl: an
S_N-invariant Gram C on the weight-S part is (+)_l I (x) C_l, C_l on the spin j = N/2 - l states |j, m_a>, a in S.
A Stab(0)-invariant query part Gamma^(0) is (+)_l' I (x) Gamma_l' on C^2_(qubit 0) (x) spin j' = (N-1)/2 - l', labels
u = (b, a) (b = bit of qubit 0, a = total weight in S). Sum_i Gamma^(i) = N Avg_{S_N}(Gamma^(0)) maps to S_N irreps by
Clebsch-Gordan (spin 1/2 (x) j' -> j' +- 1/2), and the query is Sum_i Z_i Gamma^(i) Z_i (sign -1 on b != b' entries).
Normalized coordinates: Ct_l(a,a') = C_l(a,a') sqrt(dim_l^2/(binom(N,a) binom(N,a'))), so norm_a = sum_l Ct_l(a,a);
Gt_l' likewise with binom(N-1, a-b), then multiplied by N r_u^{1/2} r_v^{1/2}, r = a/N (b = 1), (N-a)/N (b = 0), so
that Gt_l'(u,u) summed over l' is the probability mass of label u and Ct_l = sum CG CG Gt (all coefficients <= 1). Initial C: Ct_0 = all ones.
Zero error: the halted Gram is Sum_z H^z, H^z supported on x containing z, i.e. Gamma-type with b = 1 labels only.
Cost E_a = sum_{t<T} norm_a(C_t). Objective: min max_a w_a E_a.
usage: multiw.py N T k1 k2 ... [--free]   (prints min max_a sqrt(a/N) E_a)   |   multiw.py selftest"""
import os, sys, itertools
for _v in ("RAYON_NUM_THREADS", "OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"): os.environ[_v] = "1"
import numpy as np
from math import comb, sqrt

def cg(N, l, lp, a, b):
    """<b (x) |j', m'> | j, m_a>: S_N irrep l, S_{N-1} irrep lp in {l, l-1}, weight a, bit b of qubit 0 (Condon-Shortley)"""
    jp2 = N - 1 - 2 * lp                      # 2 j'
    m2 = N - 2 * a                            # 2 m
    w = a - b                                 # weight on qubits 1..N-1
    if not (lp <= w <= N - 1 - lp) or not (l <= a <= N - l): return 0.0
    A = (jp2 + m2 + 1) / 2; B = (jp2 - m2 + 1) / 2; D = jp2 + 1     # j'+m+1/2, j'-m+1/2, 2j'+1
    if lp == l:      return sqrt(A / D) if b == 0 else sqrt(B / D)
    if lp == l - 1:  return -sqrt(B / D) if b == 0 else sqrt(A / D)
    return 0.0

def structure(N, S):
    S = sorted(S); L = max(min(a, N - a) for a in S)
    Cl = [[a for a in S if l <= min(a, N - a)] for l in range(L + 1)]                   # S_N blocks
    labs = [(b, a) for a in S for b in (0, 1)]
    Gl = [[u for u in labs if lp <= u[1] - u[0] <= N - 1 - lp] for lp in range(L + 1)]  # Stab(0) blocks
    Hl = [[u for u in g if u[0] == 1] for g in Gl]
    return S, L, Cl, Gl, Hl

def maps(N, S):
    """M[l][lp]: array (|Cl|,|Cl|,|Gl'|,|Gl'|) with Ct_l = sum_lp M . Gt_lp (mass coordinates); MZ the queried version"""
    S, L, Cl, Gl, Hl = structure(N, S)
    M = {}; MZ = {}
    for l in range(L + 1):
        for lp in (l, l - 1):
            if lp < 0 or not Gl[lp] or not Cl[l]: continue
            X = np.zeros((len(Cl[l]), len(Cl[l]), len(Gl[lp]), len(Gl[lp])))
            for i, a in enumerate(Cl[l]):
                for j, a2 in enumerate(Cl[l]):
                    for p, (b, au) in enumerate(Gl[lp]):
                        if au != a: continue
                        for q, (b2, av) in enumerate(Gl[lp]):
                            if av != a2: continue
                            X[i, j, p, q] = cg(N, l, lp, a, b) * cg(N, l, lp, a2, b2)
            sg = np.array([[1.0 if u[0] == v[0] else -1.0 for v in Gl[lp]] for u in Gl[lp]])
            M[l, lp] = X; MZ[l, lp] = X * sg[None, None]
    return M, MZ

def solve(N, T, S, w=None, verbose=False, tol=1e-8, free=False, solver="CLARABEL"):
    """free=True: C_T is free (truncated program, a lower bound for algorithms of any length); else C_T = 0"""
    import cvxpy as cp
    S, L, Cl, Gl, Hl = structure(N, S)
    M, MZ = maps(N, S)
    w = w or {a: 1.0 for a in S}
    C = [[None] * (L + 1) for _ in range(T + 1)]
    for l in range(L + 1):
        n = len(Cl[l])
        C[0][l] = np.ones((n, n)) if l == 0 else np.zeros((n, n))
        C[T][l] = (cp.Variable((n, n), PSD=True) if n else None) if free else np.zeros((n, n))
        for t in range(1, T): C[t][l] = cp.Variable((n, n), PSD=True) if n else None
    cons = []
    hidx = [[Gl[lp].index(u) for u in Hl[lp]] for lp in range(L + 1)]
    for t in range(T):
        G = [cp.Variable((len(Gl[lp]),) * 2, PSD=True) for lp in range(L + 1)]
        H = [cp.Variable((len(Hl[lp]),) * 2, PSD=True) if Hl[lp] else None for lp in range(L + 1)]
        for l in range(L + 1):
            n = len(Cl[l])
            if not n: continue
            nul = cp.Variable((n, n), PSD=True)
            pre, post = nul, nul
            for lp in (l, l - 1):
                if (l, lp) not in M: continue
                X, XZ = M[l, lp], MZ[l, lp]
                pre = pre + cp.hstack([cp.vstack([cp.sum(cp.multiply(X[i, j], G[lp])) for j in range(n)]) for i in range(n)]).T
                post = post + cp.hstack([cp.vstack([cp.sum(cp.multiply(XZ[i, j], G[lp])) for j in range(n)]) for i in range(n)]).T
                if H[lp] is not None:
                    hi = hidx[lp]
                    post = post - cp.hstack([cp.vstack([cp.sum(cp.multiply(X[i, j][np.ix_(hi, hi)], H[lp])) for j in range(n)]) for i in range(n)]).T
            cons += [pre == C[t][l], post == C[t + 1][l]]
    def norm(t, a):
        return sum(C[t][l][Cl[l].index(a), Cl[l].index(a)] for l in range(L + 1) if a in Cl[l])
    E = {a: sum(norm(t, a) for t in range(T)) for a in S}
    tau = cp.Variable()
    prob = cp.Problem(cp.Minimize(tau), cons + [w[a] * E[a] <= tau for a in S])
    if solver == "SCS": prob.solve(solver="SCS", eps_abs=tol, eps_rel=tol, max_iters=2000000, verbose=verbose)
    else: prob.solve(solver="CLARABEL", tol_gap_abs=tol, tol_gap_rel=tol, tol_feas=tol, max_iter=1000, verbose=verbose)
    solve.viol = max(float(np.max(c.violation())) for c in prob.constraints)
    Ev = {a: float(E[a].value) if hasattr(E[a], "value") else float(E[a]) for a in S}
    return prob.status, prob.value, Ev

# ---------------------------------------------------------------- dense check of the maps (small N)
def selftest(N=6, S=(1, 2), seed=1):
    rng = np.random.default_rng(seed)
    xs = [x for x in itertools.product((0, 1), repeat=N) if sum(x) in S]
    idx = {x: i for i, x in enumerate(xs)}; n = len(xs)
    R = rng.standard_normal((n, n)); R = R @ R.T
    def perm_mat(pi):
        P = np.zeros((n, n))
        for x in xs: P[idx[tuple(x[pi[k]] for k in range(N))], idx[x]] = 1
        return P
    G0 = np.zeros((n, n)); perms = [(0,) + p for p in itertools.permutations(range(1, N))]
    for pi in perms: P = perm_mat(pi); G0 += P @ R @ P.T
    G0 /= len(perms)
    Gsum = np.zeros((n, n)); Gz = np.zeros((n, n))
    for i in range(N):
        pi = list(range(N)); pi[0], pi[i] = i, 0; P = perm_mat(pi); Gi = P @ G0 @ P.T
        z = np.array([(-1) ** x[i] for x in xs]); Gsum += Gi; Gz += z[:, None] * Gi * z[None, :]
    # spin vectors: highest weight with lp singlets on given qubits, lowered by J_-
    def vecs(qubits, lpairs, Ntot):
        dimf = 2 ** Ntot
        def basis(bits): return int("".join(map(str, bits)), 2)
        v = np.zeros(dimf)
        for signs in itertools.product((0, 1), repeat=lpairs):
            bits = [0] * Ntot; s = 1
            for k, sg in enumerate(signs):
                q1, q2 = qubits[2 * k], qubits[2 * k + 1]
                if sg == 0: bits[q2] = 1
                else: bits[q1] = 1; s = -s
            v[basis(bits)] += s
        v /= np.linalg.norm(v); out = {lpairs: v}
        for wgt in range(lpairs + 1, len(qubits) - lpairs + 1):
            nv = np.zeros(dimf)
            for k in range(dimf):
                if v[k] == 0: continue
                bits = [int(c) for c in format(k, "0%db" % Ntot)]
                for q in qubits:
                    if bits[q] == 0: b2 = bits[:]; b2[q] = 1; nv[basis(b2)] += v[k]
            v = nv / np.linalg.norm(nv); out[wgt] = v
        return out
    def restrict(v):
        return np.array([v[int("".join(map(str, x)), 2)] for x in xs])
    S_, L, Cl, Gl, Hl = structure(N, S)
    M, MZ = maps(N, S)
    for l in range(L + 1):
        if not Cl[l]: continue
        V = vecs(list(range(N)), l, N)
        dl = comb(N, l) - (comb(N, l - 1) if l else 0)
        sc = {a: sqrt(dl / comb(N, a)) for a in Cl[l]}
        for MAT, key in ((Gsum, M), (Gz, MZ)):
            Ct = np.array([[restrict(V[a]) @ MAT @ restrict(V[a2]) * sc[a] * sc[a2] for a2 in Cl[l]] for a in Cl[l]])
            pred = np.zeros_like(Ct)
            for lp in (l, l - 1):
                if (l, lp) not in key: continue
                Vp = vecs(list(range(1, N)), lp, N)
                dp = comb(N - 1, lp) - (comb(N - 1, lp - 1) if lp else 0)
                def lv(u):    # qubit 0 = b, rest |j', weight a-b>
                    b, a = u; v = np.roll(Vp[a - b], b * 2 ** (N - 1))    # Vp has qubit 0 = 0; set it to b
                    return restrict(v)
                r = lambda u: u[1] / N if u[0] else (N - u[1]) / N
                Gt = np.array([[lv(u) @ G0 @ lv(v) * sqrt(dp / comb(N - 1, u[1] - u[0])) * sqrt(dp / comb(N - 1, v[1] - v[0])) * N
                                * sqrt(r(u) * r(v)) for v in Gl[lp]] for u in Gl[lp]])
                pred += np.einsum("ijpq,pq->ij", key[l, lp], Gt)
            err = np.abs(Ct - pred).max()
            assert err < 1e-9 * max(1, np.abs(Ct).max()), (l, err, Ct, pred)
    # norm identity: norm_a(Gsum) = sum_l Ct_l(a,a)
    for a in S:
        x = [x for x in xs if sum(x) == a][0]
        tot = 0
        for l in range(L + 1):
            if a in Cl[l]:
                V = vecs(list(range(N)), l, N); dl = comb(N, l) - (comb(N, l - 1) if l else 0)
                tot += restrict(V[a]) @ Gsum @ restrict(V[a]) * dl / comb(N, a)
        assert abs(tot - Gsum[idx[x], idx[x]]) < 1e-9, (a, tot, Gsum[idx[x], idx[x]])
    print("selftest ok N=%d S=%s" % (N, S))

if __name__ == "__main__":
    if sys.argv[1] == "selftest":
        selftest(6, (1, 2)); selftest(7, (1, 3)); selftest(7, (2, 3)); selftest(8, (1, 4)); sys.exit()
    N, T = int(sys.argv[1]), int(sys.argv[2]); S = [int(s) for s in sys.argv[3:] if not s.startswith("-")]
    free = "--free" in sys.argv
    st, val, E = solve(N, T, S, {a: sqrt(a / N) for a in S}, free=free)
    print("N=%d T=%d S=%s free=%d status=%s max_a E_a sqrt(a/N) = %.6f  E=%s" % (N, T, S, free, st, val, {a: round(e, 5) for a, e in E.items()}))
