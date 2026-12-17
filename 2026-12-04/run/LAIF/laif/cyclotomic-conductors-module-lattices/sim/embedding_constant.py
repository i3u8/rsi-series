"""The embedding lattice over R = Z[zeta_c] (proof of Theorem 3(b) in the README).

With the norm of the Setting (canonical norm divided by sqrt(n)) the quotient X/Lambda of the embedding lattice
X = (Lambda x 0) + R(t, 1) of [1, Definition 11.9] is R with w times this norm, of normalized determinant w*nu_c.
The example c = 3 (n = 2, ||x||^2 = |x|^2), Lambda = R, t = 1/2, rho = w = 0.45 shows that the radius condition
2 rho < nu_c ndmin(Lambda) of Theorem 3(b) and Theorem 10 cannot be replaced by 2 rho < ndmin(Lambda): here
2 rho < ndmin(Lambda) = nu_3, X is semistable, and the decoder of [1, Corollary 11.15] returns D = Lambda, with
nd(D) <= 2 rho/nu_3.  Run: python -I embedding_constant.py (one core, under a second).
"""
import itertools, math

om = complex(-0.5, math.sqrt(3) / 2)
nu = (3 / 4) ** 0.25                       # nd(R): det of the Gram matrix [[1, -1/2], [-1/2, 1]] is 3/4
assert abs(nu ** 2 - math.sqrt(3) / 2) < 1e-12   # nu_c^2 = rd_K / n = sqrt(3) / 2
rho = 0.45; w = rho; lam = math.sqrt(rho ** 2 + w ** 2)
ndX = nu * math.sqrt(w)                    # det X = det(Lambda) det(X/Lambda) = nu^2 (w nu)^2, rank 4 over Z
# X = {(a + b/2, w b) : a, b in R}; R is a principal ideal domain, so the saturated rank-one submodules are R v with
# v primitive, and nd(R v) = nu * |v|
q_min = min(abs(a + b / 2) ** 2 + w ** 2 * abs(b) ** 2
            for a1, a2, b1, b2 in itertools.product(range(-4, 5), repeat=4)
            for a, b in [(a1 + a2 * om, b1 + b2 * om)] if (a1, a2, b1, b2) != (0, 0, 0, 0))
ndL = nu * math.sqrt(q_min)
assert 2 * rho < nu                        # 2 rho < ndmin(Lambda)
assert ndL > ndX                           # X is semistable, so X^{<= lambda} = X ...
assert ndX <= lam                          # ... and F = X, D = F cap Lambda = Lambda is returned
assert nu <= 2 * rho / nu                  # nd(D) <= 2 rho / nu_c
print(f"nu_3={nu:.4f}  nd(X)={ndX:.4f}  min nd(L)={ndL:.4f}  lambda={lam:.4f}  nd(D)={nu:.4f} <= 2rho/nu={2*rho/nu:.4f}")
