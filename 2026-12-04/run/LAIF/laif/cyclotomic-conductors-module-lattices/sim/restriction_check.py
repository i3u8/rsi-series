"""Checks Lemma 1 on small conductors: for c = 2^a m (a >= 2, m odd) the multiplication by zeta^m on
Z[zeta_c] is an isometry of the canonical norm with (zeta^m)^(2^(a-1)) = -1, so Z[zeta_c]^k becomes a module
lattice over Z[y]/(y^(2^(a-1)) + 1) of rank k phi(m) with the same Euclidean lattice."""
import numpy as np
from sympy import cyclotomic_poly, Poly, symbols, totient

x = symbols("x")

def companion(c):
    coeffs = Poly(cyclotomic_poly(c, x), x).all_coeffs()[::-1]   # constant term first, monic
    n = len(coeffs) - 1
    M = np.zeros((n, n), dtype=np.int64)
    for i in range(1, n):
        M[i, i - 1] = 1
    M[:, n - 1] = [-int(a) for a in coeffs[:n]]
    return M

def canonical_gram(c):
    n = int(totient(c))
    roots = [np.exp(2j * np.pi * j / c) for j in range(1, c) if np.gcd(j, c) == 1]
    V = np.array([[r ** i for i in range(n)] for r in roots])        # rows: embeddings of 1, z, ..., z^(n-1)
    return (V.conj().T @ V).real / n

for c in [12, 20, 24, 36, 40, 48, 60, 72, 96, 120]:
    a = (c & -c).bit_length() - 1
    m = c >> a
    n1 = 2 ** (a - 1)
    Z = companion(c)
    Zm = np.linalg.matrix_power(Z, m)
    assert np.array_equal(np.linalg.matrix_power(Zm, n1), -np.eye(len(Z), dtype=np.int64)), c
    G = canonical_gram(c)
    assert np.allclose(Zm.T @ G @ Zm, G), c                          # isometry of the canonical norm
    assert len(Z) == n1 * int(totient(m))                             # rank over the 2-power subring
    print(f"c={c:4d}: n={len(Z):3d}, ring degree {n1:3d}, rank per copy {int(totient(m))}: ok")
print("all ok")
