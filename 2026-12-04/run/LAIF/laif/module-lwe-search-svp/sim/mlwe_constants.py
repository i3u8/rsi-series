"""Constants and identities of Theorem 1 (search Module-LWE over Z[x]/(x^N+1)), checked numerically.

Run: python -I mlwe_constants.py   (one core, a few seconds)
"""
import math

import numpy as np

rng = np.random.default_rng(26)


def roots(N):
    # one primitive 2N-th root per conjugate pair
    return np.exp(1j * np.pi * (2 * np.arange(N // 2) + 1) / N)


def emb(w, N):
    """sigma_j(w) for coefficient vectors w (..., N) -> (..., N/2)."""
    z = roots(N)
    V = z[None, :] ** np.arange(N)[:, None]          # N x N/2
    return w @ V


def proj(w, N, j):
    z = roots(N)[j]
    s = emb(w, N)[..., j]
    c = np.arange(N)
    return (2.0 / N) * np.real(s[..., None] * z ** (-c))


def mul(a, b, N):
    """product in Z[x]/(x^N+1) of coefficient vectors."""
    out = np.zeros(N)
    for i in range(N):
        for k in range(N):
            if i + k < N:
                out[i + k] += a[i] * b[k]
            else:
                out[i + k - N] -= a[i] * b[k]
    return out


def conj(a):
    # a(x^{-1}) = a_0 - a_{N-1} x - ... - a_1 x^{N-1}
    return np.concatenate([[a[0]], -a[:0:-1]])


def xmat(N):
    X = np.zeros((N, N))
    for c in range(N - 1):
        X[c + 1, c] = 1
    X[0, N - 1] = -1
    return X


# 1. Slot projections: orthogonal, invariant, normalized by 2/N, multiplicative.
for N in (2, 4, 8, 16):
    X = xmat(N)
    for _ in range(20):
        w = rng.normal(size=N)
        a = rng.normal(size=N)
        P = [proj(w, N, j) for j in range(N // 2)]
        assert np.allclose(sum(P), w)
        assert math.isclose(sum(p @ p for p in P), w @ w, rel_tol=1e-9)
        for j in range(N // 2):
            assert math.isclose(P[j] @ P[j], (2 / N) * abs(emb(w, N)[j]) ** 2, rel_tol=1e-9)
            assert np.allclose(proj(X @ w, N, j), X @ P[j])          # x commutes with P_j
            ab = mul(a, w, N)
            assert np.isclose(emb(ab, N)[j], emb(a, N)[j] * emb(w, N)[j])
            # ||P_j(ab)|| = sqrt(N/2) ||P_j a|| ||P_j b||
            lhs = np.linalg.norm(proj(ab, N, j))
            rhs = math.sqrt(N / 2) * np.linalg.norm(proj(a, N, j)) * np.linalg.norm(P[j])
            assert math.isclose(lhs, rhs, rel_tol=1e-8)
        assert np.allclose(X.T @ X, np.eye(N))
        # coefficient inner product = constant coefficient of a * conj(w)
        assert math.isclose(mul(a, conj(w), N)[0], a @ w, rel_tol=1e-9, abs_tol=1e-12)

# 2. Slot norm |||w|||^2 = max_j sum_k |sigma_j(w_k)|^2, and ||w|| <= |||w||| <= sqrt(N/2) ||w||.
def slotnorm(W, N):          # W: d x N
    return math.sqrt(max(np.sum(np.abs(emb(W, N)[:, j]) ** 2) for j in range(N // 2)))


for N in (4, 8, 16):
    for d in (1, 2, 3):
        for _ in range(20):
            W = rng.normal(size=(d, N))
            s = slotnorm(W, N)
            alt = math.sqrt((N / 2) * max(sum(proj(W[k], N, j) @ proj(W[k], N, j) for k in range(d))
                                         for j in range(N // 2)))
            assert math.isclose(s, alt, rel_tol=1e-9)
            nrm = np.linalg.norm(W)
            assert nrm <= s * (1 + 1e-12) and s <= math.sqrt(N / 2) * nrm * (1 + 1e-12)

# 3. Effective noise rate per slot: rate_j^2 = chi_j^2 + sigma^2 sum_k |sigma_j(u_k)|^2,
#    for b = <z,u>_O + e with z ~ continuous Gaussian of width sigma on R^{Nd},
#    e elliptical with slot widths chi_j (width r: density prop. to exp(-pi |y|^2 / r^2)).
N, d, sig, T = 8, 2, 1.3, 40000
U = rng.normal(size=(d, N)) * 0.4
chi = np.array([0.7, 1.0, 1.4, 0.9])
Z = rng.normal(size=(T, d, N)) * sig / math.sqrt(2 * math.pi)
# elliptical noise: draw slot by slot in an orthonormal basis of each slot plane
basis = []
for j in range(N // 2):
    z = roots(N)[j]
    c = np.arange(N)
    v1 = np.real(z ** (-c)); v2 = np.imag(z ** (-c))
    v1 /= np.linalg.norm(v1); v2 /= np.linalg.norm(v2)
    assert abs(v1 @ v2) < 1e-9
    basis.append((v1, v2))
E = np.zeros((T, N))
for j, (v1, v2) in enumerate(basis):
    g = rng.normal(size=(T, 2)) * chi[j] / math.sqrt(2 * math.pi)
    E += g[:, :1] * v1 + g[:, 1:] * v2
# <z,u>_O = sum_k z_k conj(u_k), computed slot-wise via embeddings
sz = emb(Z, N)                                 # T x d x N/2
su = emb(U, N)                                  # d x N/2
sb = np.sum(sz * np.conj(su)[None], axis=1) + emb(E, N)   # T x N/2
for j in range(N // 2):
    var_real = np.mean(np.abs(sb[:, j]) ** 2) * (2 / N) / 2          # per real coordinate of P_j b
    pred = (chi[j] ** 2 + sig ** 2 * np.sum(np.abs(su[:, j]) ** 2)) / (2 * math.pi)
    assert abs(var_real / pred - 1) < 0.03, (j, var_real, pred)

# 4. The orthogonal complement of J V in V + R^N is {(t*u, t)}: <(t u, t), (p, -<p,u>_O)> = 0.
N, d = 8, 2
for _ in range(20):
    u = rng.normal(size=(d, N)); p = rng.normal(size=(d, N)); t = rng.normal(size=N)
    pu = sum(mul(p[k], conj(u[k]), N) for k in range(d))         # <p,u>_O
    tu = np.stack([mul(t, u[k], N) for k in range(d)])
    assert abs(np.sum(tu * p) - t @ pu) < 1e-9

# 5. Coefficients of elliptical noise with slot widths r_j <= alpha have variance <= alpha^2/(2 pi):
#    variance of coefficient c is (1/2pi) (2/N) sum_j r_j^2.
for N in (4, 8, 16):
    for j in range(N // 2):
        for c in range(N):
            e_c = np.zeros(N); e_c[c] = 1
            assert math.isclose(proj(e_c, N, j) @ proj(e_c, N, j), 2 / N, rel_tol=1e-9)


# 6a. Step 5: the identity K^T G (0,e_i) = 1/2 tr(E_i G) e^{-mu} P_i u0 + J_mu^T G (0,e_i)
#     for self-adjoint G commuting with x (+) x, where u_mu has slot i scaled by e^{-mu};
#     and the e^mu-weighted average A_i = 1/2 Theta_i P_i u0 + W_i (0,e_i).
def multmat(c, N):
    return np.stack([mul(c, np.eye(N)[k], N) for k in range(N)], axis=1)


def slotproj(N, i):
    return np.stack([proj(np.eye(N)[k], N, i) for k in range(N)], axis=1)


for N, d in ((4, 1), (8, 2), (16, 1)):
    n = N * d
    X = xmat(N)
    R1 = np.kron(np.eye(d + 1), X)                          # x on V (+) R^N, V = R^{Nd}
    def sym_commuting():
        S = rng.normal(size=(n + N, n + N)); S = S + S.T
        G = sum(np.linalg.matrix_power(R1, J) @ S @ np.linalg.matrix_power(R1.T, J) for J in range(2 * N))
        return G / (2 * N)
    G0, G1 = sym_commuting(), sym_commuting()
    assert np.allclose(G0 @ R1, R1 @ G0)
    i = N // 2 - 1
    Pi = slotproj(N, i)
    ei = Pi @ np.eye(N)[0]                                   # slot idempotent e_i = P_i(1)
    assert math.isclose(ei @ ei, 2 / N, rel_tol=1e-9)
    Ei = np.zeros((n + N, n + N)); Ei[n:, n:] = Pi
    u0 = rng.normal(size=(d, N)) * 0.3
    def Jmat(ub):                                            # J p = (p, -<p, ub>_O)
        top = np.eye(n)
        bot = -np.concatenate([multmat(conj(ub[k]), N) for k in range(d)], axis=1)
        return np.vstack([top, bot])                         # (n+N) x n
    K = np.vstack([np.eye(n), np.zeros((N, n))])
    vec_ei = np.concatenate([np.zeros(n), ei])
    mus = np.linspace(0, 2.0, 41)
    A = np.zeros(n); Wv = np.zeros(n); Th = 0.0; U = np.zeros(n); Ud = 0.0
    for mu in mus:
        G = G0 + mu * G1                                     # Gamma(c_mu), commutes with R1
        ub = np.stack([u0[k] - (1 - math.exp(-mu)) * Pi @ u0[k] for k in range(d)])
        Jm = Jmat(ub)
        t = np.trace(Ei @ G)
        assert np.allclose(Ei @ G @ Ei, 0.5 * t * Ei)        # Lemma 3(b)
        lhs = K.T @ G @ vec_ei
        rhs = 0.5 * t * math.exp(-mu) * np.concatenate([Pi @ u0[k] for k in range(d)]) + Jm.T @ G @ vec_ei
        assert np.allclose(lhs, rhs)
        A += t * math.exp(mu) * lhs; Wv += t * math.exp(mu) * (Jm.T @ G @ vec_ei); Th += t * t
        U += t * lhs; Ud += t * t * math.exp(-mu)
    A /= len(mus); Wv /= len(mus); Th /= len(mus); U /= len(mus); Ud /= len(mus)
    Piu0 = np.concatenate([Pi @ u0[k] for k in range(d)])
    assert np.allclose(A, 0.5 * Th * Piu0 + Wv)              # weighted average: coefficient Theta_i
    assert abs(Ud / Th - 1) > 0.1                            # unweighted average: coefficient differs


# 6b. Lemma 2: coefficient width w^2 = (2/N) sum_j r_j^2; E cos(2 pi l e_c) = exp(-pi l^2 w^2);
#     >= kappa0 on B_alpha, < kappa0/4 once one slot rate is >= alpha sqrt(2N).
def mean_cos(r, N, l):
    return math.exp(-math.pi * l * l * (2 / N) * sum(x * x for x in r))


for N in (2, 4, 8, 64, 1024):
    for alpha in (0.9, 0.5, 0.1, 1e-3):
        l = math.ceil(1 / (2 * alpha)); k0 = math.exp(-math.pi * l * l * alpha * alpha)
        assert k0 >= math.exp(-math.pi)
        for r in ([alpha] * (N // 2), [alpha / math.sqrt(2)] * (N // 2)):
            assert mean_cos(r, N, l) >= k0 * (1 - 1e-12)
        r = [alpha / math.sqrt(2)] * (N // 2); r[0] = alpha * math.sqrt(2 * N)
        assert mean_cos(r, N, l) < k0 / 4
        h = math.log(2 * math.sqrt(2 * N))                   # step 5, chi0 = alpha/sqrt2, beta = 2 alpha sqrt N
        assert h >= 1 and math.exp(h) <= 3 * math.sqrt(N)
        assert math.isclose(math.exp(h) * alpha / math.sqrt(2), 2 * alpha * math.sqrt(N))
N, alpha, T = 8, 0.3, 200000
l = math.ceil(1 / (2 * alpha))
r = np.array([alpha / math.sqrt(2)] * (N // 2)); r[1] = alpha * math.sqrt(2 * N)
basis = []
for j in range(N // 2):
    z = roots(N)[j]; c = np.arange(N)
    v1 = np.real(z ** (-c)); v2 = np.imag(z ** (-c))
    basis.append((v1 / np.linalg.norm(v1), v2 / np.linalg.norm(v2)))
E = np.zeros((T, N))
for j, (v1, v2) in enumerate(basis):
    g = rng.normal(size=(T, 2)) * r[j] / math.sqrt(2 * math.pi)
    E += g[:, :1] * v1 + g[:, 1:] * v2
emp = np.mean(np.cos(2 * math.pi * l * E))
assert abs(emp - mean_cos(r, N, l)) < 0.01
# Hoeffding constants with m'' = ceil(32 e^{2 pi} ln(10/delta)) and kappa0 >= e^{-pi}
for delta in (1.0, 0.1, 1e-3, 1e-9):
    m2 = math.ceil(32 * math.exp(2 * math.pi) * math.log(10 / delta))
    k0 = math.exp(-math.pi)
    assert math.exp(-m2 * k0 ** 2 / 8) <= delta / 10 and math.exp(-m2 * k0 ** 2 / 32) <= delta / 10
    assert math.log((1 + 0.9 * delta) / (1 + 0.1 * delta)) >= 3 * delta / 8
    assert math.log((1 + 0.89 * delta) / (1 + 0.1 * delta)) >= 3 * delta / 8

# 6c. Normalization of [3]: e ~ nu_r, e' = e/N has width r_j N^{-1/2} in the canonical coordinates
#     sqrt2 Re sigma_j, sqrt2 Im sigma_j (variance (r_j^2/N)/(2 pi) each).
se = emb(E / N, N)
for j in range(N // 2):
    for comp in (np.real(se[:, j]), np.imag(se[:, j])):
        v = np.var(math.sqrt(2) * comp)
        assert abs(v / ((r[j] ** 2 / N) / (2 * math.pi)) - 1) < 0.02

# norm >= 1 on nonzero integer vectors (used for the slot structure)
for N in (4, 8, 16):
    for _ in range(300):
        w = rng.integers(-3, 4, size=N).astype(float)
        if not w.any():
            continue
        nm = np.prod(np.abs(emb(w, N)) ** 2)
        assert nm >= 1 - 1e-6 and abs(nm - round(nm)) < 1e-6 * max(1, nm)

# 6d. Step 5(a): estimates within theta0/400 keep the slot error below 1/4.
e1 = 2 * (1 / 400) / 0.3975 + 2 * (9 / 16) * (1 / 400) / 0.3975
assert 1 / 8 + e1 < 1 / 4


# 6e. Lemma 3: cell centres. With p binary digits, rotating the cell centre and truncating again
#     gives the truncation of the rotated vector: floor_p(x^J c(b)) = floor_p(x^J b) (b off the grid),
#     whereas rotating the truncation itself does not (x negates one coordinate).
def floor_p(v, p):
    return np.floor(v * 2 ** p) / 2 ** p


for N in (4, 8, 16):
    X = xmat(N)
    for p_ in (3, 8, 20):
        bad_direct = 0
        for _ in range(200):
            b = rng.random(N)
            c = floor_p(b, p_) + 2.0 ** (-p_ - 1)
            for J in range(2 * N):
                XJ = np.linalg.matrix_power(X, J)
                want = floor_p(np.mod(XJ @ b, 1.0), p_)
                got = floor_p(np.mod(XJ @ c, 1.0), p_)
                assert np.array_equal(want, got)
                bad_direct += not np.array_equal(want, np.mod(XJ @ floor_p(b, p_), 1.0))
        assert bad_direct > 0

# 7. Corollary 4: rates in [alpha, alpha (1+rho)^{1/2}], rho = delta / (50 sqrt(m'N)),
#    statistical distance of m samples <= sqrt(KL/2), KL <= m N x^2 / 2 with x <= rho.
for x in np.linspace(1e-6, 0.5, 200):
    assert 0.5 * (-x - math.log(1 - x)) <= 0.5 * x * x + 1e-15
for m, N, delta in ((10, 4, 0.1), (1000, 256, 0.01), (5000, 1024, 1e-3)):
    rho = delta / (50 * math.sqrt(m * N))
    x = 1 - 1 / (1 + rho)
    kl = m * N * x * x / 2
    assert math.sqrt(kl / 2) <= delta / 100

# 8. Slot tail: for continuous Gaussian e of width s in R^{N d}, |||e|||^2 <= (s^2/2pi)(N/2)(3d + 4t)
#    with probability >= 1 - (N/2) e^{-t}  (chi-square bound of Laurent-Massart, union over slots).
for N, d in ((8, 1), (16, 2), (32, 4)):
    t = math.log(N / 2 / 1e-3)
    S_ = 20000
    Esamp = rng.normal(size=(S_, d, N)) / math.sqrt(2 * math.pi)       # s = 1
    sl = np.max(np.sum(np.abs(emb(Esamp, N)) ** 2, axis=1), axis=1)   # |||e|||^2
    bound = (N / 2) * (3 * d + 4 * t) / (2 * math.pi)
    assert np.mean(sl > bound) <= 2e-3

# 9. Decoder arithmetic: per-slot error 1/8 + median-of-means margin keeps |||e - xi||| below d_i / 4,
#    and ||w|| <= |||w||| gives the final nearest-plane step of [1, Lemma 21.8].
margin = 1 / 32
assert 1 / 8 + 2 * margin < 1 / 4


# 10. Theorem 5 (conductor c): the normalized canonical norm ||x||^2 = (1/N) sum_sigma |sigma(x)|^2
#     on Q(zeta_c), N = phi(c), elements given by power-basis coefficients.
import sympy


def conductor_setup(c):
    phi = [int(v) for v in sympy.Poly(sympy.cyclotomic_poly(c, sympy.Symbol("y")), sympy.Symbol("y")).all_coeffs()[::-1]]
    N = len(phi) - 1
    Mz = np.zeros((N, N))                                   # multiplication by zeta on coefficients
    for a in range(N - 1):
        Mz[a + 1, a] = 1
    Mz[:, N - 1] = -np.array(phi[:N], dtype=float)
    units = [g for g in range(1, c) if math.gcd(g, c) == 1]
    om = np.exp(2j * np.pi / c)
    V = np.array([[om ** (g * a) for a in range(N)] for g in units])     # all N embeddings
    G = np.real(V.conj().T @ V) / N                                     # Gram matrix of the power basis
    reps = [g for g in units if g < c / 2]                              # one embedding per slot
    Vinv = np.linalg.inv(V)
    P = []
    for g in reps:
        mask = np.array([1.0 if h in (g, c - g) else 0.0 for h in units])
        P.append(np.real(Vinv @ np.diag(mask) @ V))
    Mzi = np.linalg.inv(Mz)
    Mconj = np.stack([np.linalg.matrix_power(Mzi, a)[:, 0] for a in range(N)], axis=1)
    def M(t):                                                           # multiplication by t
        return sum(t[a] * np.linalg.matrix_power(Mz, a) for a in range(N))
    def sig(x, j):
        return np.array([om ** (reps[j] * a) for a in range(N)]) @ x
    return N, Mz, G, P, Mconj, M, sig, reps


for c in (3, 8, 9, 12, 15):
    N, Mz, G, P, Mconj, M, sig, reps = conductor_setup(c)
    nrm2 = lambda x: x @ G @ x
    assert np.allclose(Mz.T @ G @ Mz, G)                              # zeta is an isometry
    if c != 8:
        signed_perm = np.all(np.isin(np.round(Mz, 9), (-1, 0, 1))) and np.all(np.sum(np.abs(Mz) > 1e-9, axis=0) == 1)
        assert not signed_perm                                          # no coordinate rotation for c != 2^a
    for j in range(N // 2):
        assert np.allclose(P[j] @ P[j], P[j]) and np.allclose(G @ P[j], (G @ P[j]).T)   # orthogonal projection
        assert np.allclose(Mz @ P[j], P[j] @ Mz)
        for a in range(N):                                               # ||P_j zeta^a||^2 = 2/N
            e = np.linalg.matrix_power(Mz, a)[:, 0]
            assert math.isclose(nrm2(P[j] @ e), 2 / N, rel_tol=1e-9)
    for _ in range(10):
        x = rng.normal(size=N); y = rng.normal(size=N)
        assert np.allclose(sum(P), np.eye(N))
        for j in range(N // 2):
            assert math.isclose(nrm2(P[j] @ x), (2 / N) * abs(sig(x, j)) ** 2, rel_tol=1e-8)
            # |xy|_j = |x|_j |y|_j with |x|_j = sqrt(N/2) ||P_j x||
            lhs = math.sqrt(N / 2 * nrm2(P[j] @ (M(x) @ y)))
            rhs = math.sqrt(N / 2 * nrm2(P[j] @ x)) * math.sqrt(N / 2 * nrm2(P[j] @ y))
            assert math.isclose(lhs, rhs, rel_tol=1e-8)
    # R* = dual of R for the normalized trace form: basis G^{-1}; it is an R-module (zeta maps it to itself)
    D = np.linalg.inv(G)
    Z = np.linalg.solve(D, Mz @ D)
    assert np.allclose(Z, np.round(Z))
    # adjoint of J p = (p, -h(p,u)) with h(p,u) = p conj(u): <Jp,(y,t)> = <p, y - t u>  (d = 1)
    for _ in range(5):
        p_, y_, t_, u_ = (rng.normal(size=N) for _ in range(4))
        hpu = M(Mconj @ u_) @ p_
        lhs = p_ @ G @ y_ - hpu @ G @ t_
        rhs = p_ @ G @ (y_ - M(t_) @ u_)
        assert math.isclose(lhs, rhs, rel_tol=1e-9, abs_tol=1e-9)
    # step 5 of Theorem 5, for an arbitrary G-self-adjoint Gamma on V + K_R (d = 2):
    # P_i K^T Gamma (0,t) = (P_i E Gamma (0,t)) * P_i u_mu + P_i J_mu^T Gamma (0,t), P_i u_mu = e^{-mu} P_i u_0
    d = 2
    Gb = np.kron(np.eye(d + 1), G)
    S = rng.normal(size=((d + 1) * N, (d + 1) * N)); S = S + S.T
    Gam = np.linalg.solve(Gb, S)
    i = N // 2 - 1
    u0 = [rng.normal(size=N) for _ in range(d)]
    for mu in (0.0, 0.7, 1.9):
        um = [u - (1 - math.exp(-mu)) * (P[i] @ u) for u in u0]
        assert all(np.allclose(P[i] @ a, math.exp(-mu) * (P[i] @ b)) for a, b in zip(um, u0))
        t_ = P[i] @ rng.normal(size=N)
        v = Gam @ np.concatenate([np.zeros(d * N), t_])
        vz, ve = v[:d * N].reshape(d, N), v[d * N:]
        JT = [vz[k] - M(ve) @ um[k] for k in range(d)]               # J^T(y,t) = y - t u
        for k in range(d):
            lhs = P[i] @ vz[k] - P[i] @ JT[k]
            rhs = M(P[i] @ ve) @ (P[i] @ um[k])
            assert np.allclose(lhs, rhs)
    # sampling: slot rates of h(z,u) and the width (2/N) sum r_j^2 of the coordinates <e, zeta^a>
    U = np.linalg.cholesky(G).T                                         # G = U^T U, orthonormal coordinates U x
    Ui = np.linalg.inv(U)
    T_ = 40000; sg = 1.1
    Zs = (Ui @ (rng.normal(size=(N, T_)) * sg / math.sqrt(2 * math.pi)))   # spherical width sg
    u_ = rng.normal(size=N) * 0.5
    Hs = M(Mconj @ u_) @ Zs                                             # h(z,u) = z conj(u)
    for j in range(N // 2):
        emp = np.mean(np.einsum('it,ij,jt->t', P[j] @ Hs, G, P[j] @ Hs))
        pred = 2 * (sg ** 2 / (2 * math.pi)) * (N / 2) * nrm2(P[j] @ u_)
        assert abs(emp / pred - 1) < 0.04
    r = rng.uniform(0.5, 1.5, size=N // 2)
    E_ = np.zeros((N, T_))
    for j in range(N // 2):
        B = Ui @ np.linalg.svd(U @ P[j] @ Ui)[0][:, :2]                 # orthonormal basis of slot j
        E_ += B @ (rng.normal(size=(2, T_)) * r[j] / math.sqrt(2 * math.pi))
    for a in range(N):
        za = np.linalg.matrix_power(Mz, a)[:, 0]
        var = np.var(za @ G @ E_)
        assert abs(var / ((2 / N) * np.sum(r ** 2) / (2 * math.pi)) - 1) < 0.04

# decoding in a slot without rotation: top eigenvector of the 2x2 matrix B~ (trace Theta)
for _ in range(50):
    Bm = rng.normal(size=(2, 2)); Bm = Bm + Bm.T + 3 * np.eye(2)
    lam, vec = np.linalg.eigh(Bm)
    assert lam[-1] >= np.trace(Bm) / 2 - 1e-12
    tc = vec[0, -1] + 1j * vec[1, -1]
    ui = rng.normal(size=3) + 1j * rng.normal(size=3)
    Bt = Bm @ vec[:, -1]
    A_ = (Bt[0] + 1j * Bt[1]) * ui
    assert np.allclose(A_ / (lam[-1] * tc), ui)
assert (1 / 16 + 2 / 160) / (1 / 2 - 1 / 160) < 1 / 4

# 11. Theorem 7 and Lemma 8 (decision Module-LWE).
# (a) smoothing at the end of the hybrid chain: sum over w in R \ 0 of exp(-pi T ||w||^2) <= eps_u for
#     pi T = 2(N ln 5 + ln(1/eps_u) + 1), on a box of coefficient vectors and by the packing bound;
# (b) Galois automorphisms are isometries with integer matrices, permute the slots, and for prime
#     q = 1 mod c act simply transitively on the N roots of Phi_c mod q (the primes above q);
# (c) in CRT coordinates, v uniform in prod_{u != j} q_u times x not in q_j is uniform mod q_j, 0 elsewhere;
# (d) constants of Lemma 8.
def phi_c_roots_mod(c, q):
    x = sympy.symbols('x')
    f = sympy.Poly(sympy.cyclotomic_poly(c, x), x, modulus=q)
    return sorted(r for r in range(q) if f.eval(r) % q == 0)

for c, q in ((3, 7), (5, 11), (8, 17), (12, 13)):
    N, Mz, G, P, Mconj, M, sig, reps = conductor_setup(c)
    eps_u = 1e-3
    T = (2 / math.pi) * (N * math.log(5) + math.log(1 / eps_u) + 1)
    Bx = 6
    W = np.array(list(np.ndindex(*([2 * Bx + 1] * N))), dtype=float) - Bx
    W = W[np.any(W != 0, axis=1)]
    nr = np.einsum('ti,ij,tj->t', W, G, W)
    assert nr.min() >= 1 - 1e-9                                   # ||w|| >= 1 on R \ 0
    assert np.sum(np.exp(-math.pi * T * nr)) <= eps_u
    L = math.log(1 / eps_u)                                       # packing bound: sum_j (5 2^j)^N e^{-pi T 4^j}
    assert sum(math.exp(N * (math.log(5) + j * math.log(2)) - math.pi * T * 4 ** j) for j in range(40)) <= math.exp(-L)
    units = [g for g in range(1, c) if math.gcd(g, c) == 1]
    slot = lambda g: min(g % c, (-g) % c)
    A = 0
    for t in units:
        Tm = np.stack([np.linalg.matrix_power(Mz, (t * a) % c)[:, 0] for a in range(N)], axis=1)
        assert np.allclose(Tm, np.round(Tm)) and np.allclose(Tm.T @ G @ Tm, G)
        assert sorted(slot(t * g) for g in reps) == sorted(reps)  # permutes the slots
        A = max(A, np.abs(np.round(Tm)).sum(axis=0).max())
    assert A >= 1 and math.log2(A) <= c * (N + 2)
    assert q % c == 1 and sympy.isprime(q)
    rts = phi_c_roots_mod(c, q)
    assert len(rts) == N                                          # q splits completely
    for w0 in rts:                                                # sigma_t: (q, zeta - w) -> (q, zeta - w^{1/t})
        assert sorted(pow(w0, pow(t, -1, c), q) for t in units) == rts
    V = np.array([[pow(w0, i, q) for i in range(N)] for w0 in rts], dtype=np.int64) % q
    assert sympy.Matrix(V.tolist()).det() % q != 0               # R_q = F_q^N by evaluation at the roots
    j = 0
    xs = rng.integers(0, q, N); xs[j] = rng.integers(1, q)        # x not in q_j
    prods = []
    for _ in range(4000):
        v = np.zeros(N, dtype=np.int64); v[j] = rng.integers(0, q)  # v in prod_{u != j} q_u, uniform mod q_j
        prods.append((v * xs) % q)
    prods = np.array(prods)
    assert np.all(prods[:, 1:] == 0)
    cnt = np.bincount(prods[:, j], minlength=q)
    assert cnt.min() > 4000 / q * 0.6 and cnt.max() < 4000 / q * 1.4

for N, k, q, m, delta in ((2, 1, 7, 10, 0.5), (256, 3, 7681, 1000, 0.01), (1024, 4, 12289, 10**5, 1e-4)):
    eta = delta / (16 * N)
    Tcalls = math.ceil(128 * N ** 2 * delta ** -2 * math.log(16 * N * k * q))
    beta = 2 * math.exp(-2 * Tcalls * eta ** 2)
    assert beta <= (1 + 1e-9) / (8 * N * k * q)                  # equality up to the ceiling
    assert (N + 1 + N * k * q) * beta <= 0.25                     # success >= 3/4
    chain = 0.975 * delta / N                                     # delta - m eps_u/2 with eps_u = delta/(20 m)
    eta1 = eta + delta / (100 * N)                                # estimate plus sampling or truncation error
    sel = chain - 2 * eta1                                        # estimated gap at i0
    gam = sel - 2 * eta1                                          # true gap at i0
    assert gam >= 0.685 * delta / N - 1e-15
    err = 2 * eta1                                                # |p_g - v_0| for the right guess
    assert err <= 0.145 * delta / N + 1e-15 and gam - err > err
    M = m * N * k * q * Tcalls
    assert M >= 20 * m / delta                                    # ln(1/eps) >= ln(20 m / delta)
    # alpha^2 q^2 >= C^2 n kappa^2 (M_1 N)^{1/2} >= 4 N ln(20 m/delta) >= (2/pi)(N ln 5 + ln(20 m/delta) + 1)
    assert ((M + 1) * N) ** 0.25 <= 4 * N * (m * k * q * math.log(16 * N * k * q)) ** 0.25 * delta ** -0.5
    Lm = math.log(20 * m / delta)
    assert 4 * N * Lm >= (2 / math.pi) * (N * math.log(5) + Lm + 1)

print("mlwe_constants: all asserts passed")
