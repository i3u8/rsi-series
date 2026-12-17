"""Checks for Lemmas 22 to 24 and Theorem 21 (README numbering) on R = Z[zeta_c], n = phi(c).

Norm: ||x||^2 = (1/n) sum_sigma |sigma(x)|^2. zeta acts on K_R^k, realized in R^(nk) by the real canonical embedding,
as an orthogonal matrix Z with Z^c = I.

  S1  Lemma 22: for M = I + R (I a prime ideal of degree one) and composite q, the frequency of draws g in M^2,
      coordinates uniform mod q, for which det(coordinates of zeta^j g_i) is prime to q equals the product
      prod over primes P | q of R of prod_(l <= 2) (1 - Nm(P)^(-l)), and is >= e^(-4w) / (2 ln^(1/2)(2q))
  S2  Lemma 23: H_a = (1/c) sum_(j < c) (Z^j a)(Z^j a)^T / ||a||^2 commutes with Z, 0 <= H_a <= I, and
      tr(pi_V H_a) = ||pi_V a||^2 / ||a||^2 for an invariant V; the average over j < n alone does not commute with Z
      for c = 9, 15, 21
  S3  Lemma 24: the matrix of zbar is the transpose of that of z; Sigma_z = sum_i M(z_i) M(z_i)^T has norm <= n ||z||^2
      and trace k' n ||z||^2 on K_R^(k'); ||X z|| <= n^(1/2) ||z|| ||X||_F
  S4  ||z|| <= tau_c ||coefficients of z||_2 and tau_c^2 <= 3^(omega(c)+1)
  S5  Lemma 25: for R with the norm above (Gram (1/n) Tr(zeta^(i-j)), exact), G = U^T D U and quaternions g_i with
      Nm(g_i) = D_ii, the map S = diag(right mult. by g_i) (U x I_4) satisfies S^T S = G x I_4 exactly, and
      S (zeta x I_4) S^(-1) is a rational orthogonal matrix annihilated by Phi_c, for c = 3, 5, 9, 12, 15
Run: python -I msis_constants.py   (one core, under a minute; numpy, sympy)
"""
import math
import numpy as np
from sympy import totient, primefactors, factorint, n_order, Matrix, cyclotomic_poly, Poly, symbols
from sympy.matrices.normalforms import hermite_normal_form

rng = np.random.default_rng(5)

def primes_above(c, p):           # (number g, norm p^f) of the primes of R above p
    cc = c
    while cc % p == 0: cc //= p
    f = 1 if cc <= 2 else n_order(p, cc)
    return int(totient(cc)) // f, p ** f

x = symbols("x")

def companion(c):                 # integer matrix of multiplication by zeta on the power basis
    n = int(totient(c))
    co = Poly(cyclotomic_poly(c, x), x).all_coeffs()[::-1]          # constant first, monic
    C = np.zeros((n, n), dtype=np.int64)
    for j in range(n - 1): C[j + 1, j] = 1
    C[:, n - 1] = [-int(t) for t in co[:n]]
    return C

def embed(c):                     # real canonical embedding E (n x n) with ||E a|| = ||x|| for coefficient vector a
    n = int(totient(c))
    G = [g for g in range(1, c) if math.gcd(g, c) == 1 and 2 * g < c]
    E = np.zeros((n, n))
    for s, g in enumerate(G):
        w = np.exp(2j * np.pi * g * np.arange(n) / c)
        E[2 * s], E[2 * s + 1] = math.sqrt(2 / n) * w.real, math.sqrt(2 / n) * w.imag
    return E

def full_rank_mod(A, p):          # Gaussian elimination over F_p
    A = A % p; r = 0; m = A.shape[0]
    for col in range(m):
        piv = next((i for i in range(r, m) if A[i, col]), None)
        if piv is None: return False
        A[[r, piv]] = A[[piv, r]]
        A[r] = A[r] * pow(int(A[r, col]), -1, p) % p
        for i in range(m):
            if i != r and A[i, col]: A[i] = (A[i] - A[i, col] * A[r]) % p
        r += 1
    return True

# S1
for c, q0, q in [(12, 13, 6), (12, 13, 12), (23, 47, 6), (23, 47, 10)]:
    n = int(totient(c)); C = companion(c)
    a = next(t for t in range(2, q0) if pow(t, c, q0) == 1 and all(pow(t, c // r, q0) != 1 for r in primefactors(c)))
    gens = [q0 * np.eye(n, dtype=np.int64)[j] for j in range(n)]
    b = np.zeros(n, dtype=np.int64); b[0] = -a; b[1] = 1                  # zeta - a
    for j in range(n): gens.append(b.copy()); b = C @ b
    H = np.array(hermite_normal_form(Matrix(np.array(gens).T)).tolist(), dtype=np.int64)
    assert H.shape == (n, n) and round(abs(np.linalg.det(H.astype(float)))) == q0      # I has index q0: degree one
    B = np.block([[H, np.zeros((n, n), dtype=np.int64)], [np.zeros((n, n), dtype=np.int64), np.eye(n, dtype=np.int64)]])
    Zc = np.kron(np.eye(2, dtype=np.int64), C)
    ZM = np.rint(np.linalg.solve(B.astype(float), (Zc @ B).astype(float))).astype(np.int64)   # zeta on M in basis B
    assert np.array_equal(B @ ZM, Zc @ B)
    T, hits = 3000, 0
    for _ in range(T):
        g = rng.integers(0, q, size=(2, 2 * n))
        cols = []
        for gi in g:
            v = gi.copy()
            for j in range(n): cols.append(v.copy()); v = ZM @ v
        A = np.array(cols, dtype=np.int64)
        hits += all(full_rank_mod(A.copy(), p) for p in factorint(q))
    exact = 1.0
    for p in factorint(q):
        gp, Np = primes_above(c, p)
        exact *= ((1 - Np ** -1.0) * (1 - Np ** -2.0)) ** gp
    w = len(set(primefactors(q)) & set(primefactors(c if c % 2 == 0 else 2 * c)))
    freq = hits / T
    assert abs(freq - exact) < 4 * math.sqrt(exact * (1 - exact) / T) + 0.01, (c, q, freq, exact)
    assert exact >= math.exp(-4 * w) / (2 * math.sqrt(math.log(2 * q)))
    print(f"  S1 c={c} q={q}: generation frequency {freq:.3f}, exact {exact:.3f}, I of norm {q0}")

# S2, S3, S4
for c in [9, 12, 15, 21, 35]:
    n = int(totient(c)); E = embed(c); C = companion(c)
    Z1 = E @ C @ np.linalg.inv(E)
    assert np.allclose(Z1 @ Z1.T, np.eye(n), atol=1e-9) and np.allclose(np.linalg.matrix_power(Z1, c), np.eye(n), atol=1e-8)
    k = 2; Z = np.kron(np.eye(k), Z1)
    a = rng.normal(size=n * k)
    Zp = [np.linalg.matrix_power(Z, j) for j in range(c)]
    H = sum(np.outer(P @ a, P @ a) for P in Zp) / (c * a @ a)
    ev = np.linalg.eigvalsh(H)
    assert np.allclose(Z @ H, H @ Z, atol=1e-9) and ev.min() > -1e-9 and ev.max() < 1 + 1e-9
    if c % 2:                        # n-term average (power-of-two form) fails to commute
        Hn = sum(np.outer(P @ a, P @ a) for P in Zp[:n]) / (n * a @ a)
        assert np.abs(Z @ Hn - Hn @ Z).max() > 1e-3
    bvec = rng.normal(size=n * k)
    V, _ = np.linalg.qr(np.array([P @ bvec for P in Zp[:n]]).T)          # K_R b, invariant of dimension n
    PV = V @ V.T
    assert np.allclose(Z @ PV, PV @ Z, atol=1e-8)
    assert abs(np.trace(PV @ H) - (PV @ a) @ (PV @ a) / (a @ a)) < 1e-9
    def mult(zc):                    # matrix of multiplication by z (coefficients zc) on R^n
        return E @ sum(zc[j] * np.linalg.matrix_power(C, j) for j in range(n)) @ np.linalg.inv(E)
    def norm(zc): return np.linalg.norm(E @ zc)
    for _ in range(20):
        m = 3; zs = [rng.integers(-3, 4, size=n) for _ in range(m)]
        Ms = [mult(z) for z in zs]
        # conjugate: zeta^j -> zeta^(-j) = zeta^(c - j), reduced through C
        zbar = sum(zs[0][j] * np.linalg.matrix_power(C, (c - j) % c)[:, 0] for j in range(n))
        assert np.allclose(mult(zbar), Ms[0].T, atol=1e-8)
        nz2 = sum(norm(z) ** 2 for z in zs)
        Sig = sum(M @ M.T for M in Ms)
        assert np.linalg.norm(Sig, 2) <= n * nz2 * (1 + 1e-9)
        SigV = np.kron(np.eye(k), Sig)
        assert abs(np.trace(SigV) - k * n * nz2) < 1e-6 * (1 + nz2)
        X = rng.normal(size=(n, m))
        Xz = sum(Ms[i] @ X[:, i] for i in range(m))
        assert np.linalg.norm(Xz) <= math.sqrt(n * nz2) * np.linalg.norm(X) * (1 + 1e-9)
    G = E.T @ E                      # Gram matrix of the power basis in the normalized norm
    tau2 = np.linalg.eigvalsh(G).max()
    assert tau2 <= 3 ** (len(primefactors(c)) + 1)
    for _ in range(50):
        z = rng.integers(-5, 6, size=n)
        assert norm(z) <= math.sqrt(tau2) * np.linalg.norm(z) * (1 + 1e-12)
    print(f"  S2-S4 c={c}: dilation, Sigma_z and tau_c^2 = {tau2:.3f} checks hold")
# S5
from sympy import Rational, mobius, gcd as sgcd, diag as sdiag, kronecker_product
def qmul(p, r):
    a1, b1, c1, d1 = p; a2, b2, c2, d2 = r
    return [a1*a2 - b1*b2 - c1*c2 - d1*d2, a1*b2 + b1*a2 + c1*d2 - d1*c2, a1*c2 - b1*d2 + c1*a2 + d1*b2, a1*d2 + b1*c2 - c1*b2 + d1*a2]
def four_squares(m):                                   # shortcut: brute force, small m only
    r = math.isqrt(m)
    for a in range(r + 1):
        for b in range(a, r + 1):
            for c_ in range(b, r + 1):
                e2 = m - a*a - b*b - c_*c_
                if e2 < 0: break
                e = math.isqrt(e2)
                if e * e == e2: return [a, b, c_, e]
for c in [3, 5, 9, 12, 15]:
    n = int(totient(c))
    tr = lambda t: mobius(c // math.gcd(t, c)) * n // int(totient(c // math.gcd(t, c)))
    G = Matrix(n, n, lambda i, j: Rational(tr(i - j), n))
    Lo, D = G.LDLdecomposition()                         # G = Lo D Lo^T, U = Lo^T
    U = Lo.T
    blocks = []
    for i in range(n):
        num, den = D[i, i].p, D[i, i].q
        g = [Rational(v, den) for v in four_squares(num * den)]
        assert sum(v * v for v in g) == D[i, i]
        E4 = [[int(k == l) for l in range(4)] for k in range(4)]
        blocks.append(Matrix(4, 4, lambda r_, k: qmul(E4[k], g)[r_]))
    S = sdiag(*blocks) * kronecker_product(U, Matrix.eye(4))
    assert S.T * S == kronecker_product(G, Matrix.eye(4))
    Zq = S * kronecker_product(Matrix(companion(c).tolist()), Matrix.eye(4)) * S.inv()
    assert Zq.T * Zq == Matrix.eye(4 * n)
    phi = Poly(cyclotomic_poly(c, x), x).all_coeffs()[::-1]
    val = Matrix.zeros(4 * n, 4 * n); Pw = Matrix.eye(4 * n)
    for co in phi: val += int(co) * Pw; Pw = Pw * Zq
    assert val == Matrix.zeros(4 * n, 4 * n)
    print(f"  S5 c={c}: R^4 realized in Q^{4 * n} with a rational orthogonal zeta, det G = {G.det()}")
print("all asserts passed")
