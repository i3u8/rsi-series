"""Independent exact check of the N-uniform certificate at perfect squares N (sqrt N rational, so phi_t is rational):
builds y_t = e2 - J^T(kappa phi_t), z_t = J^T(kappa phi_{t+1}) in exact fractions and checks, with the machinery of
cert_dual.py (blocks of findall2.py, exact 7x7 inverse of A), that mu_t = J^-T (y_t + z_t) >= 0, rho_t = -z_t[2] >= 0
and Z_t = A^-1 (Sp y_t + Sm z_t) is PSD, for t = 0..T-1; also prints the bound <p_0, (1,1,1)> = sqrt(N) F_0(0).
usage: unif_exactcheck.py cert.json N T"""
import os, sys, json
for _v in ("RAYON_NUM_THREADS", "OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"): os.environ[_v] = "1"
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from math import isqrt, comb
import numpy as np, sympy
import findall2 as F2, cert_dual as CD

def F_exact(cert, tau):
    """F_e(tau) in exact fractions: sum_m p_em rho_s^m + sum_k q_ek T_k(2 rho_b - 1)"""
    As, ab = Fr(cert["As"]), Fr(cert["ab"]); M, K = cert["M"], cert["K"]; C = [[Fr(x) for x in row] for row in cert["C"]]
    rs = As / (tau + As); rb = ab / (tau + ab); u = 2 * rb - 1
    T = [Fr(1), u]
    for k in range(1, K): T.append(2 * u * T[k] - T[k - 1])
    out = []
    for e in range(3):
        v = sum(C[m - 1][e] * rs ** m for m in range(1, M + 1)) + sum(C[M + k][e] * T[k] for k in range(K + 1))
        if e == 2: v -= Fr(cert["gam"]) * 0      # shift applied below (needs s)
        out.append(v)
    return out

def main(path, N, T):
    cert = json.load(open(path)); r = isqrt(N); assert r * r == N and N >= 5
    s = Fr(1, r); gam = Fr(cert["gam"])
    kap = [Fr(2, N * (N - 1)), Fr(2, N), Fr(N - 3, N - 1)]
    J = [[comb(N - 2, 2), 2 * (N - 2), 1], [-(N - 3), N - 4, 1], [1, -2, 1]]
    JT = lambda v: [sum(J[i][j] * v[i] for i in range(3)) for j in range(3)]
    def phi(t):
        Fv = F_exact(cert, t * s); Fv[2] -= gam * s * s
        return [x * r for x in Fv]
    blk = F2.blocks(N) if N <= 200 else F2.blocks_poly(N)
    Sp, Sm = F2.sums(N)
    A = [[Fr(int(round(v))) for v in row] for row in CD.zcoords(blk)]; Ainv = sympy.Matrix(A).inv()
    SpF = [[int(v) for v in row] for row in Sp]; SmF = [[int(v) for v in row] for row in Sm]
    Jinv = sympy.Matrix(J).T.inv()
    ph = phi(0); LB = sum(x for x in JT([k * p for k, p in zip(kap, ph)]))      # <p_0, (1,1,1)>
    assert LB == ph[0]
    for t in range(T):
        ph1 = phi(t + 1)
        p = JT([k * x for k, x in zip(kap, ph)]); z = JT([k * x for k, x in zip(kap, ph1)])
        y = [(1 if j == 2 else 0) - p[j] for j in range(3)]
        mu = list(Jinv * sympy.Matrix([y[j] + z[j] for j in range(3)]))
        assert all(m >= 0 for m in mu), ("mu", t)
        assert z[2] <= 0, ("rho", t)
        rhs = sympy.Matrix([sum(SpF[q][j] * y[j] + SmF[q][j] * z[j] for j in range(3)) for q in range(len(A))])
        Zc = list(Ainv * rhs); i = 0
        for Bq in blk:
            if Bq.shape[1] == 2:
                a, b, c = Zc[i:i + 3]; i += 3; assert a >= 0 and c >= 0 and a * c >= b * b, ("Z", t)
            else:
                assert Zc[i] >= 0, ("Z1", t); i += 1
        ph = ph1
    ref = np.pi / 4 * np.sqrt(N) * (1 + 2 ** -0.5)
    print("N=%d: exact dual conditions hold for t = 0..%d; bound sqrt(N) F_0(0) = %.6f (ratio %.5f)" % (N, T - 1, float(LB), float(LB) / ref))

if __name__ == "__main__":
    main(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]))
