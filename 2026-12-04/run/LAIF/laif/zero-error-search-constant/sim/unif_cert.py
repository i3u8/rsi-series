"""Builds an N-uniform dual certificate (Theorem 7 of the README): potential phi_t = sqrt(N) F(t/sqrt N) in Johnson eigen-weight
coordinates, F_e(tau) = sum_{m=1..M} p_em rho_s^m + sum_{k=0..K} q_ek T_k(2 rho_b - 1), rho_x = a_x/(tau + a_x),
F_2 shifted by -gam s^2 (s = 1/sqrt N). The coefficients come from an SOCP whose constraints are the exact dual
conditions (unif_formulas.py) sampled on a (tau, s) grid with s in [0, s0], with margins; the solution is then mixed
with the strictly feasible constant potential (0.7, 0.4, -0.01) (weight 1 - lam) and rounded to multiples of 2^-40.
The result is only a candidate: unif_verify.py proves it.
usage: unif_cert.py As M ab K s0 lam out.json"""
import os, sys, json
for _v in ("RAYON_NUM_THREADS", "OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"): os.environ[_v] = "1"
import numpy as np, cvxpy as cp
REF = np.pi / 4 * (1 + 2 ** -0.5)
GAM = 1.3
def Tvals(u, n):
    T = [np.ones_like(u), u]
    for k in range(1, n): T.append(2 * u * T[k] - T[k - 1])
    return np.array(T[:n + 1]).T
def TDD(x, y, n):
    Ty = Tvals(y, n).T; D = [np.zeros_like(x), np.ones_like(x)]
    for k in range(1, n): D.append(2 * Ty[k] + 2 * x * D[k] - D[k - 1])
    return np.array(D[:n + 1]).T
def mats(tau, s, As, M, ab, K):
    """basis values at tau and exact divided differences (F(tau+s) - F(tau))/s (derivative at s = 0)"""
    rs = As / (tau + As); rsp = As / (tau + s + As)
    V1 = np.array([rs ** m for m in range(1, M + 1)]).T
    D1 = np.array([-(rs * rsp / As) * sum(rs ** j * rsp ** (m - 1 - j) for j in range(m)) for m in range(1, M + 1)]).T
    rb = ab / (tau + ab); rbp = ab / (tau + s + ab); u = 2 * rb - 1; up = 2 * rbp - 1
    return np.hstack([V1, Tvals(u, K)]), np.hstack([D1, -(rb * rbp / ab)[:, None] * 2 * TDD(u, up, K)])
def rsoc(x, y, z): return cp.SOC(x + y, cp.vstack([2 * zz for zz in z] + [x - y]), axis=0)
TAUS = np.unique(np.concatenate([[0.0], np.geomspace(1e-5, 0.05, 200), np.linspace(0.05, 4, 500), np.geomspace(4, 1e8, 200)]))
def solve(As, M, ab, K, svals, taus=TAUS, mr=1e-3, ma=1e-4):
    cs = np.ones(M + K + 1)
    for s in svals:
        Bt, Bd = mats(taus, s, As, M, ab, K); cs = np.maximum(cs, np.abs(np.vstack([Bt, Bd])).max(axis=0))
    Cs = cp.Variable((M + K + 1, 3)); C = cp.multiply(1 / cs[:, None], Cs); cons = []
    for s in svals:
        Bt, Bd = mats(taus, s, As, M, ab, K); F = Bt @ C; d = Bd @ C
        D = d[:, 0] - d[:, 1]; G = F[:, 0] - F[:, 1]; H = F[:, 1] - (F[:, 2] - GAM * s ** 2)
        a0 = (1 + d[:, 1]) + 2 * s * s * D; c0 = (1 + d[:, 0]) - 2 * s * s * D
        a1 = (1 + d[:, 2]) + s * s * (d[:, 1] - 3 * d[:, 2] - 2); c1 = (1 + d[:, 1]) + s * s * (-3 * d[:, 1] + d[:, 2] - 2)
        mv = np.sqrt(ma) * np.ones(len(taus)); f = np.sqrt(1 + mr)
        cons += [rsoc(a0, c0, [f * np.sqrt(2 * (1 - 2 * s * s)) * (s * D + 2 * G), mv]),
                 rsoc(a1, c1, [f * np.sqrt(1 - 3 * s * s) * (s * (d[:, 1] - d[:, 2]) + 2 * H), mv]), d >= -1 + ma]
    Bt, _ = mats(taus, 0, As, M, ab, K)
    cons += [Bt @ C[:, 2] <= -1e-4, 2 * (Bt @ C[:, 1]) <= GAM - 0.05]
    Fz = mats(np.array([0.0]), 0, As, M, ab, K)[0][0]
    cp.Problem(cp.Maximize(Fz @ C[:, 0]), cons).solve(solver="CLARABEL", max_iter=400)
    return Cs.value / cs[:, None]
if __name__ == "__main__":
    As, M, ab, K, s0, lam, out = float(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5]), float(sys.argv[6]), sys.argv[7]
    C = solve(As, M, ab, K, list(np.linspace(0, s0, 5)))
    Cc = np.zeros_like(C); Cc[M, :] = [0.7, 0.4, -0.01]
    Cm = np.round((lam * C + (1 - lam) * Cc) * 2 ** 40) / 2 ** 40
    F00 = float(Cm[:M, 0].sum() + Cm[M:, 0].sum())          # rho = 1, T_k(1) = 1 at tau = 0
    json.dump(dict(As=As, M=M, ab=ab, K=K, gam=GAM, s0=s0, lam=lam, C=Cm.tolist(), F00=F00), open(out, "w"))
    print("candidate F_0(0) = %.6f, ratio %.5f" % (F00, F00 / REF))
