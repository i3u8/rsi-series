"""Exact algebra behind the N-uniform dual (Theorem 7 of the README, step 2 of the proof), k = 2, m = 1.
Potential coordinates: p_t = J^T (kappa * phi_t), z_t = J^T (kappa * psi_t), y_t = e2 - p_t, kappa_e = m_e / C(N,2)
(m_e = 1, N-1, N(N-3)/2 the Johnson multiplicities), delta = psi - phi. Checks with sympy, N symbolic:
 (i)   J^T kappa = e2 and <p_0, (1,1,1)> = phi_0[0];
 (ii)  mu = kappa * (1 + delta) solves y + z = J^T mu; rho = -z[2] = -sum_e kappa_e psi_e;
 (iii) the conic multiplier Z = A^{-1}(Sp y + Sm z) has the closed form below (blocks of findallk.blocks_exact, k = 2,
       fitted as polynomials in N and checked at further N), and its PSD conditions are the ones used in unif_verify.py.
usage: unif_formulas.py"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sympy as sp, numpy as np
import findallk as K
N = sp.symbols('N', positive=True)
f = sp.symbols('phi0:3'); d = sp.symbols('d0:3')
J = sp.Matrix([[sp.binomial(N - 2, 2), 2 * (N - 2), 1], [-(N - 3), N - 4, 1], [1, -2, 1]]).applyfunc(sp.expand_func)
kap = sp.Matrix([2 / (N * (N - 1)), 2 / N, (N - 3) / (N - 1)])
e2 = sp.Matrix([0, 0, 1])
assert sp.simplify(J.T * kap - e2) == sp.zeros(3, 1)                                         # (i)
phi = sp.Matrix(f); psi = phi + sp.Matrix(d)
p = J.T * kap.multiply_elementwise(phi); z = J.T * kap.multiply_elementwise(psi); y = e2 - p
assert sp.simplify(p.dot(sp.Matrix([1, 1, 1])) - f[0]) == 0
mu = kap.multiply_elementwise(sp.ones(3, 1) + sp.Matrix(d))
assert sp.simplify(y + z - J.T * mu) == sp.zeros(3, 1)                                         # (ii)
assert sp.simplify(z[2] - kap.dot(psi)) == 0
# (iii) blocks as exact polynomials in N (Lagrange on 5 points, degree <= 4, checked on 3 more)
xs = list(range(7, 12)); data = [K.blocks_exact(2, x) for x in xs]
def poly(vals): return sp.expand(sp.interpolate(list(zip(xs, vals)), N))
blk = []
for b in range(len(data[0])):
    sh = data[0][b].shape
    blk.append([[[poly([int(D[b][q, i, j]) for D in data]) for j in range(sh[2])] for i in range(sh[1])] for q in range(sh[0])])
for x in range(12, 15):
    ch = K.blocks_exact(2, x)
    for b in range(len(blk)):
        for q in range(len(blk[b])):
            for i in range(len(blk[b][q])):
                for j in range(len(blk[b][q][i])): assert blk[b][q][i][j].subs(N, x) == int(ch[b][q, i, j])
Sp_, Sm_ = K.sums(2, 1000)        # entries: counts of x per orbit (linear in N): rebuild symbolically
cnt = [sp.sympify(c) for c in (N - 4, 4, N - 3, 2, 1, N - 2, 2)]; jj = [0, 0, 1, 1, 1, 2, 2]; sg = [1, -1, 1, -1, 1, 1, 1]
for q in range(7):
    assert Sp_[q, jj[q]] == cnt[q].subs(N, 1000) and Sm_[q, jj[q]] == sg[q] * cnt[q].subs(N, 1000)
r = [cnt[q] * (y[jj[q]] + sg[q] * z[jj[q]]) for q in range(7)]
a0, b0, c0, a1, b1, c1, e = Z = sp.symbols('a0 b0 c0 a1 b1 c1 e')
Zb = [sp.Matrix([[a0, b0], [b0, c0]]), sp.Matrix([[a1, b1], [b1, c1]]), sp.Matrix([[e]])]
eqs = [sum(sum(Zb[b].multiply_elementwise(sp.Matrix(blk[b][q]))) for b in range(3)) - r[q] for q in range(7)]
sol = sp.solve(eqs, Z, dict=True); assert len(sol) == 1; sol = sol[0]
D0 = d[0] - d[1]
closed = {a0: 2 * (N * (1 + d[1]) + 2 * D0) / (N * (N - 1) ** 2),
          c0: 4 * (N * (1 + d[0]) - 2 * D0) / (N * (N - 2) * (N - 1) ** 2),
          b0: -4 * (D0 + 2 * (f[0] - f[1])) / (N * (N - 1) ** 2),
          a1: (N * (1 + d[2]) + d[1] - 3 * d[2] - 2) / (N - 1),
          c1: (N * (1 + d[1]) - 3 * d[1] + d[2] - 2) / ((N - 3) * (N - 1)),
          b1: -(d[1] - d[2] + 2 * (f[1] - f[2])) / (N - 1),
          e: (N - 4) * (1 + d[2]) / 4}
for k, v in closed.items(): assert sp.simplify(sol[k] - v) == 0, k
# normalized PSD conditions (s = 1/sqrt N, phi = F/s): det0 * N^2 (N-2)(N-1)^4 / 8 and det1 * (N-3)(N-1)^2 / N^2
s, F0, F1, F2 = sp.symbols('s F0 F1 F2', positive=True)
sub = {N: 1 / s**2, f[0]: F0 / s, f[1]: F1 / s, f[2]: F2 / s}
det0 = sp.simplify(((closed[a0] * closed[c0] - closed[b0] ** 2) * N**2 * (N - 2) * (N - 1) ** 4 / 8 / N**2).subs(sub))
ref0 = ((1 + d[1]) + 2 * s**2 * D0) * ((1 + d[0]) - 2 * s**2 * D0) - 2 * (1 - 2 * s**2) * (s * D0 + 2 * (F0 - F1)) ** 2
assert sp.simplify(det0 - ref0) == 0
det1 = sp.simplify(((closed[a1] * closed[c1] - closed[b1] ** 2) * (N - 3) * (N - 1) ** 2 / N**2).subs(sub))
ref1 = ((1 + d[2]) + s**2 * (d[1] - 3 * d[2] - 2)) * ((1 + d[1]) + s**2 * (-3 * d[1] + d[2] - 2)) - (1 - 3 * s**2) * (s * (d[1] - d[2]) + 2 * (F1 - F2)) ** 2
assert sp.simplify(det1 - ref1) == 0
print("unif_formulas: all identities hold")
