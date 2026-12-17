"""Numerical checks for Lemmas 4 to 8 (README, Theorem 3) on small real cyclotomic fields.

Fields: E = Q(zeta_c)^+ of degree N, O = Z[zeta_c + zeta_c^-1], basis w_0 = 1, w_j = theta_j = zeta^j + zeta^-j
(0 < j < N). Lattices, metrics, degrees and slopes are those of [1, Part 3]; tr = (1/N) Tr.

  L0  c times the trace-dual basis lies in O (so d_E <= c); |Delta_E| and c_E = (|Delta_E| / N^N)^(1/2N);
      lambda_1(O) >= 1 for tr.
  L1  Lemma 8: the sum of exp(-pi tr(x^2)/s^2) over a random coset w0 + O is at most
      e^(pi/(4 s^2)) (sqrt(2) s)^N / V(1/2).
  L2  Lemma 4(a): mu_Z(Res M) = mu(M) - ln c_E for M = O^2 with the metrics g_(rho,t) of [1, Definition 17.7],
      and mu_Z(Res l) = deg l - ln c_E for rank-one submodules l.
  L3  Lemma 4(c) and Lemma 5 (F' = Q, r = N): mu(Y) <= mu_max(M) + (1/2) ln N for the sublattices Y tested;
      if mu(Y) > (1/2) ln N, then E.Y is a line and deg(M cap E.Y) >= mu(Y) - (1/2) ln N.
  L5  Lemma 6(a) for the destabilizing line l0 of degree D0 (F' = Q): every quotient of Res l0 tested has slope
      >= D0 - 2 ln c_E - (1/2) ln N, and every sublattice of Res(M/l0) tested has slope <= -D0 + (1/2) ln N.
  L4  Lemma 7: T = d^2 sum_(j,l) T'(w_j x, w_l y) b_j b_l is O-valued, symmetric, O-bilinear, T_v = d^2 T'_v'|M_v,
      with the eigenvalue bounds; for F' = Q (c = 7, 9, 11, 27) and for Q(zeta_27)^+ over Q(zeta_9)^+.

The sublattices tested are spans of short vectors, LLL prefixes and saturated lines, not all sublattices.

[1] Galactic quasi-polynomial quantum algorithms for integral and module lattices, November 2026,
    https://github.com/anthropics/formal-math/tree/main/lattices (commit 487d559, papers/01).

Run: python -I conductors_check.py   (one core, under a minute; numpy, sympy)
"""
import itertools, math
import numpy as np
from sympy import Matrix, totient, ZZ
from sympy.matrices.normalforms import smith_normal_form

rng = np.random.default_rng(1)
TOL = 1e-6

def field(c):
    N = int(totient(c)) // 2
    gs = sorted({min(g, c - g) for g in range(1, c) if math.gcd(g, c) == 1})
    assert len(gs) == N
    Emb = np.array([[1.0 if j == 0 else 2 * math.cos(2 * math.pi * j * g / c) for j in range(N)] for g in gs])
    return N, gs, Emb

def to_coords(Emb, vals, integral=True):
    x = np.linalg.solve(Emb, vals)
    if integral:
        r = np.round(x)
        assert np.max(np.abs(x - r)) < TOL, (x, "not integral")
        return r.astype(np.int64)
    return x

def mult(Emb, a, b):  # product of two elements of O given by integer coordinates
    return to_coords(Emb, (Emb @ a) * (Emb @ b))

def snf_index(rows):  # index of Z-span(rows) in its saturation (rows full rank)
    S = smith_normal_form(Matrix(rows.tolist()), domain=ZZ)
    d = 1
    for i in range(min(S.shape)):
        d *= abs(int(S[i, i]))
    return d

def lll(B, delta=0.99):
    B = B.astype(float).copy(); n = len(B); k = 1
    def gso(B):
        Bs = np.zeros_like(B); mu = np.zeros((n, n))
        for i in range(n):
            Bs[i] = B[i]
            for j in range(i):
                mu[i, j] = B[i] @ Bs[j] / (Bs[j] @ Bs[j]); Bs[i] -= mu[i, j] * Bs[j]
        return Bs, mu
    U = np.eye(n)
    Bs, mu = gso(B)
    while k < n:
        for j in range(k - 1, -1, -1):
            q = round(mu[k, j])
            if q:
                B[k] -= q * B[j]; U[k] -= q * U[j]; Bs, mu = gso(B)
        if Bs[k] @ Bs[k] >= (delta - mu[k, k - 1] ** 2) * (Bs[k - 1] @ Bs[k - 1]):
            k += 1
        else:
            B[[k, k - 1]] = B[[k - 1, k]]; U[[k, k - 1]] = U[[k - 1, k]]; Bs, mu = gso(B); k = max(k - 1, 1)
    return B, np.round(U).astype(np.int64)

# ---------------------------------------------------------------- L0, L1
def check_L0_L1(c):
    N, gs, Emb = field(c)
    G = Emb.T @ Emb                                   # Tr-Gram of the basis
    assert np.max(np.abs(G - np.round(G))) < TOL
    Ginv = np.linalg.inv(np.round(G))
    assert np.max(np.abs(c * Ginv - np.round(c * Ginv))) < TOL      # c * dual basis in O
    dE = next(d for d in range(1, c + 1) if np.max(np.abs(d * Ginv - np.round(d * Ginv))) < TOL)
    discE = round(np.linalg.det(np.round(G)))
    cE = (discE / N ** N) ** (1 / (2 * N))
    # L1: coset sums of exp(-pi tr(x^2)/s^2), tr = (1/N) Tr
    R = {3: 8, 4: 7, 5: 7}.get(N, None)
    if R is not None:
        grid = np.array(list(itertools.product(range(-R, R + 1), repeat=N)), dtype=float)
        trn = lambda X: np.sum((X @ Emb.T) ** 2, axis=1) / N
        nz = np.any(grid != 0, axis=1)
        assert np.min(trn(grid[nz])) >= 1 - TOL                       # lambda_1(O) >= 1 in tr-norm
        lam = np.min(np.linalg.eigvalsh(np.round(G) / N))
        for s in ((1.0, 1.5, 2.0) if N <= 4 else (1.0, 1.5)):
            V = math.pi ** (N / 2) * 0.5 ** N / math.gamma(N / 2 + 1)
            bound = math.exp(math.pi / (4 * s * s)) * (math.sqrt(2) * s) ** N / V
            worst = 0.0
            for _ in range(5):
                w0 = rng.uniform(-0.5, 0.5, N)
                worst = max(worst, np.sum(np.exp(-math.pi * trn(grid + w0) / s ** 2)))
            assert worst <= bound, (c, s, worst, bound)
            # truncation check: the box covers all points with tr(x^2) <= (R/2)^2 * lam
            assert math.exp(-math.pi * lam * (R - 1) ** 2 / s ** 2) < 1e-6
        print(f"  L0/L1 c={c}: N={N} d_E={dE} |Delta_E|={discE} c_E={cE:.4f} lam_min(tr)={lam:.4f}  Gaussian bound ok")
    else:
        print(f"  L0 c={c}: N={N} d_E={dE} |Delta_E|={discE} c_E={cE:.4f}")
    return N, gs, Emb, Ginv, dE, cE

# ---------------------------------------------------------------- L2, L3
def check_L2_L3(c, rho, tcoords):
    N, gs, Emb = field(c)
    G = np.round(Emb.T @ Emb); cE = (round(np.linalg.det(G)) / N ** N) ** (1 / (2 * N))
    t = Emb @ tcoords                                 # t in E at each place
    Lv = [np.array([[math.sqrt(rho), -math.sqrt(rho) * t[v]], [0, 1 / math.sqrt(rho)]]) for v in range(N)]
    # Z-basis of Res M, M = O^2: e_(k,j) = w_j e_k ; embedding Phi(x) = N^-1/2 (L_v sigma_v(x))_v
    def coords_to_M(z):  # z in Z^{2N} -> (y1, y2) coordinate pair
        return z[:N], z[N:]
    def Phi(z):
        y1, y2 = coords_to_M(np.asarray(z, float))
        s1, s2 = Emb @ y1, Emb @ y2
        return np.concatenate([Lv[v] @ np.array([s1[v], s2[v]]) for v in range(N)]) / math.sqrt(N)
    Bz = np.eye(2 * N, dtype=np.int64)
    B = np.array([Phi(z) for z in Bz])
    H = B @ B.T                                       # Gram of h' on Z^{2N}
    mu = lambda rows: -math.log(np.linalg.det(rows @ H @ rows.T)) / (2 * len(rows))
    # L2: deg_O M = 0 (det g_v = 1, M free), so mu_Z(Res M) = -ln c_E
    assert abs(mu(Bz.astype(float)) + math.log(cE)) < 1e-6
    def sat_mu(rows):
        rows = np.asarray(rows, dtype=np.int64)
        ind = snf_index(rows)
        return mu(rows.astype(float)) + math.log(ind) / len(rows)
    def line_rows(y):     # Z-basis rows of O.y inside Res M
        y1, y2 = coords_to_M(y)
        return np.array([np.concatenate([mult(Emb, np.eye(N, dtype=np.int64)[j], y1),
                                          mult(Emb, np.eye(N, dtype=np.int64)[j], y2)]) for j in range(N)])
    def deg_line(y):      # deg_O(M cap E y) = (1/N) ln Nm(y1 O + y2 O) - mean_v ln ||y||_{g_v}
        y1, y2 = coords_to_M(y)
        gens = np.array([mult(Emb, np.eye(N, dtype=np.int64)[j], yy) for yy in (y1, y2) for j in range(N)])
        Nm = snf_index(gens) if np.linalg.matrix_rank(gens) == N else None
        s1, s2 = Emb @ y1, Emb @ y2
        nrm = [np.linalg.norm(Lv[v] @ np.array([s1[v], s2[v]])) for v in range(N)]
        return math.log(Nm) / N - np.mean(np.log(nrm))
    # short vectors
    Bl, U = lll(B)
    Rc = 2 if 2 * N <= 6 else 1
    cand = []
    for coef in itertools.product(range(-Rc, Rc + 1), repeat=2 * N):
        if any(coef):
            z = np.array(coef) @ U
            cand.append((np.linalg.norm(np.array(coef) @ Bl), tuple(z)))
    cand.sort()
    short = []
    for nr, z in cand:
        if z not in short and tuple(-x for x in z) not in short:
            short.append(z)
        if len(short) >= 30:
            break
    short = [np.array(z, dtype=np.int64) for z in short]
    best, best_rows = -1e9, None
    Bmax = 0.0                                        # lower bound for mu_max(M) (0 = slope of M)
    for y in short:                                   # O-lines through short vectors: Y = Res(M cap E y)
        rows = line_rows(y)
        m = sat_mu(rows); d = deg_line(y)
        assert abs(m - (d - math.log(cE))) < 1e-6     # L2 for rank one: mu_Z(Res l) = deg l - ln c_E
        Bmax = max(Bmax, d)
        if m > best: best, best_rows = m, rows
    for j in range(1, 2 * N):                         # greedy spans of shortest vectors, LLL prefixes
        for src in (short, list(U)):
            rows = []
            for y in src:
                if np.linalg.matrix_rank(np.array(rows + [y], dtype=float)) == len(rows) + 1:
                    rows.append(y)
                if len(rows) == j:
                    break
            if len(rows) == j:
                m = sat_mu(np.array(rows))
                if m > best: best, best_rows = m, np.array(rows)
    half = 0.5 * math.log(N)                           # r = [E : Q] = N
    assert best <= Bmax + half + 1e-9, (c, rho, best, Bmax)
    line1d = None
    if best > half:                                   # conclusion of Lemma 5
        Y = best_rows.astype(float)
        P = [(Emb @ y[:N], Emb @ y[N:]) for y in Y]
        cross = max(abs(P[a][0][v] * P[b][1][v] - P[a][1][v] * P[b][0][v])
                    for a in range(len(P)) for b in range(len(P)) for v in range(N))
        line1d = cross < 1e-6
        assert line1d
        assert deg_line(best_rows[0]) >= best - half - 1e-9
    # L5 (Lemma 6(a)): for the destabilizing line l0 of degree D0, mu_min(Res l0) >= D0 - ln rd_E + (1/2) ln r
    # and mu_max(Res(M/l0)) <= -D0 + (1/2) ln r; tested on candidate sub- and quotient lattices.
    l5 = None
    if Bmax > half:
        lnrd = math.log(round(np.linalg.det(G))) / N
        y0 = max(short, key=deg_line); D0 = deg_line(y0)
        X = line_rows(y0); degX = N * sat_mu(X)
        e0 = (Emb @ y0[:N], Emb @ y0[N:])
        inl = lambda y: max(abs(e0[0][v] * (Emb @ y[N:])[v] - e0[1][v] * (Emb @ y[:N])[v]) for v in range(N)) < 1e-6
        inX = [y for y in short if inl(y)]; outX = [y for y in short + list(U) if not inl(y)]
        mumin = degX / N
        for j in range(1, N):
            rows = []
            for y in inX:
                if np.linalg.matrix_rank(np.array(rows + [y], dtype=float)) == len(rows) + 1:
                    rows.append(y)
                if len(rows) == j: break
            if len(rows) == j:
                mumin = min(mumin, (degX - j * sat_mu(np.array(rows))) / (N - j))
        muq = None
        for j in range(1, N + 1):
            rows = list(X)
            for y in outX:
                if np.linalg.matrix_rank(np.array(rows + [y], dtype=float)) == len(rows) + 1:
                    rows.append(y)
                if len(rows) == N + j: break
            if len(rows) == N + j:
                q = ((N + j) * sat_mu(np.array(rows)) - degX) / j
                muq = q if muq is None else max(muq, q)
        assert mumin >= D0 - lnrd + half - 1e-9, (c, rho, mumin, D0)
        assert muq is not None and muq <= -D0 + half + 1e-9, (c, rho, muq, D0)
        l5 = (round(float(mumin - (D0 - lnrd + half)), 3), round(float(-D0 + half - muq), 3))
    print(f"  L2/L3 c={c} rho={rho:6.1f}: max mu(Y) found={best:+.4f}  mu_max(M)>= {Bmax:+.4f}  "
          f"(1/2)ln r={half:.4f}  slack={Bmax + half - best:.4f}  1-dim span checked={line1d}  L5 slacks={l5}")

# ---------------------------------------------------------------- L4
def check_L4_Q(c, s=2):
    N, gs, Emb, Ginv, dE, cE = check_L0_L1(c)
    I = np.eye(N, dtype=np.int64)
    A = rng.integers(-2, 3, (s * N, s * N)); Fp = A.T @ A + np.eye(s * N, dtype=np.int64)   # O'=Z valued, PD
    W = lambda j, X: np.array([mult(Emb, I[j], X[k]) for k in range(s)])                     # w_j * x, x in O^s
    Fpv = lambda X, Y: X.reshape(-1) @ Fp @ Y.reshape(-1)
    bvals = Ginv @ Emb.T                               # b_t at places: column v -> sigma_v(b_t)
    def F(X, Y):                                       # F(x,y) at all places, d = d_E
        vals = np.zeros(N)
        for t in range(N):
            for u in range(N):
                vals += Fpv(W(t, X), W(u, Y)) * bvals[t] * bvals[u]
        return dE ** 2 * vals
    basis = [np.array([I[j] if k == kk else 0 * I[j] for k in range(s)]) for kk in range(s) for j in range(N)]
    for X in basis:
        for Y in basis:
            fv = F(X, Y)
            to_coords(Emb, fv)                         # O-valued
            assert np.allclose(fv, F(Y, X))            # symmetric
        for j in range(1, N):                          # O-linear in x
            assert np.allclose(F(W(j, X), basis[0]), (Emb[:, j]) * F(X, basis[0]))
    # place formula and bounds: F_v(e_k, e_l) = d^2 F'(p_v e_k, p_v e_l), p_v = projection to M_v
    Hp = np.zeros((s * N, s * N))                      # h' Gram on Z^{sN}: (1/N) sum_v <sigma_v x, sigma_v y>
    for v in range(N):
        Ev = np.kron(np.eye(s), Emb[v][None, :])      # s x sN
        Hp += Ev.T @ Ev / N
    ev = np.linalg.eigvals(np.linalg.solve(Hp, Fp)).real; c1, c2 = ev.min(), ev.max()
    for v in range(N):
        proj = [np.linalg.solve(np.kron(np.eye(s), Emb), np.concatenate([np.eye(N)[v] * (k == kk) for kk in range(s)]))
                for k in range(s)]                     # Z-coordinates (real) of p_v e_k
        Fv = np.array([[dE ** 2 * proj[a] @ Fp @ proj[b] for b in range(s)] for a in range(s)])
        # compare with F evaluated on M: F_v(x, y) for x = y = (1, 0, ...) basis element w_0 e_0
        assert abs(F(basis[0], basis[0])[v] - Fv[0, 0]) < 1e-6
        e = np.linalg.eigvalsh(Fv)
        assert e.min() >= dE ** 2 * c1 / N - 1e-6 and e.max() <= dE ** 2 * c2 / N + 1e-6
    print(f"  L4 c={c} E'=Q r={N} s={s}: F O-valued, symmetric, O-bilinear, F_v = d^2 F'|M_v, "
          f"eig in [d^2 c1/r, d^2 c2/r] = [{dE**2*c1/N:.3f}, {dE**2*c2/N:.3f}]")

def check_L4_tower27():
    # E = Q(zeta_27)^+ (degree 9) over E' = Q(zeta_9)^+ (degree 3), O = O'[theta], theta = zeta_27 + zeta_27^-1
    c = 27; N, gs, Emb = field(c)
    under = [min(g % 9, 9 - g % 9) for g in gs]          # place of E' below each place of E
    vps = sorted(set(under)); assert len(vps) == 3
    th = Emb[:, 1]                                      # theta at the places of E
    # relative dual basis of 1, theta, theta^2 w.r.t. Tr_{E/E'}: at each v' solve P b = I
    b = np.zeros((3, N))
    for vp in vps:
        vs = [v for v in range(N) if under[v] == vp]
        P = np.array([[th[v] ** j for j in range(3)] for v in vs])     # rows v, cols j
        Binv = np.linalg.inv(P).T                                        # Binv[v_idx, j] = sigma_v(b_j)
        for i, v in enumerate(vs):
            b[:, v] = Binv[i]
    for j in range(3):                                   # c * b_j in O (relative inverse different)
        to_coords(Emb, c * b[j])
    d = next(d for d in range(1, c + 1) if all(np.max(np.abs(np.linalg.solve(Emb, d * b[j]) -
             np.round(np.linalg.solve(Emb, d * b[j])))) < TOL for j in range(3)))
    # O'-basis of O' = Z[theta_9]: elements 1, zeta_9+zeta_9^-1, ... as E-elements: theta_3 of E (zeta_27^3)
    Op = [np.ones(N), Emb[:, 3], Emb[:, 6]]              # 1, theta_3, theta_6 (theta_6 = (zeta_9)^2 + ...)
    # random O'-valued PD form on Res M, M = O (rank one over O): 3x3 matrix A over O', F' = A^T A + I
    Acoef = rng.integers(-1, 2, (3, 3, 3))
    Aval = lambda: None
    def Fprime_at(vp_vals_x, vp_vals_y, v):            # F'_{v'}(x, y) for O'-coordinate vectors at place v
        A = np.array([[sum(Acoef[i, j, k] * Op[k][v] for k in range(3)) for j in range(3)] for i in range(3)])
        return vp_vals_x @ (A.T @ A + np.eye(3)) @ vp_vals_y
    def rel_coords(xv, v):                              # O'-coordinates (at v') of x in basis 1, theta, theta^2
        vs = [w for w in range(N) if under[w] == under[v]]
        P = np.array([[th[w] ** j for j in range(3)] for w in vs])
        return np.linalg.solve(P, np.array([xv[w] for w in vs]))
    def F(xv, yv):                                      # elements given by their values at places
        out = np.zeros(N)
        for v in range(N):
            for j in range(3):
                for l in range(3):
                    out[v] += Fprime_at(rel_coords(th ** j * xv, v), rel_coords(th ** l * yv, v), v) * b[j, v] * b[l, v]
        return d ** 2 * out
    for i in range(N):
        for k in range(N):
            fv = F(Emb[:, i], Emb[:, k]); to_coords(Emb, fv)                         # O-valued
            assert np.allclose(fv, F(Emb[:, k], Emb[:, i]))
        assert np.allclose(F(th * Emb[:, i], Emb[:, 0]), th * F(Emb[:, i], Emb[:, 0]))   # O-linear
    for v in range(N):                                   # place formula: F_v(1,1) = d^2 F'_{v'}(p_v 1, p_v 1)
        pv = np.zeros(N); pv[v] = 1.0
        assert abs(F(np.ones(N), np.ones(N))[v] - d ** 2 * Fprime_at(rel_coords(pv, v), rel_coords(pv, v), v)) < 1e-6
    print(f"  L4 tower step c=27, [E:E']=3: c*b_j in O, least d={d}; F O-valued, symmetric, O-linear, place formula ok")

if __name__ == "__main__":
    print("L0/L1/L4 (form descent, E' = Q):")
    for c in (7, 9, 11, 27):
        check_L4_Q(c, s=2 if c != 27 else 1)
    check_L4_tower27()
    print("L2/L3 (restriction of scalars, slopes):")
    for c in (7, 9, 11):
        N = int(totient(c)) // 2
        for rho in (1.0, 16.0, 1024.0):
            for trial in range(3):
                tc = rng.uniform(-1, 1, N) if trial else np.zeros(N)
                check_L2_L3(c, rho, tc)
    print("all asserts passed")
