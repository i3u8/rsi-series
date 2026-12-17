"""Scaling law of masked reconstruction (with asserts). Psi(tau) is the mean excess of the top-r eigenspace of
U D U^T + tau Z^T Z (D = diag(a^4/(a^2+s^2)), Z a q x d standard Gaussian), the limit problem at nu = tau n.
Checks: Psi(tau)/tau^2 -> kappa; Psi(tau) -> (1 - r/d) sum gamma_i for q >= r and q (1 - r/d) gamma for q < r with
equal a_i; the full two-view simulation against c/n + Psi(nu/n) for nu/n from 0.001 to 3; and the latent-prediction
(CCA) excess, which does not depend on nu."""
import numpy as np

rng = np.random.default_rng(7)


def top(M, k):
    w, V = np.linalg.eigh((M + M.T) / 2)
    return V[:, np.argsort(w)[::-1][:k]]


class Model:
    def __init__(s, d, r, q, sig, a):
        s.d, s.r, s.q, s.sig, s.a = d, r, q, sig, np.asarray(a, float)
        Q, _ = np.linalg.qr(rng.standard_normal((d, r + 2 * q)))
        s.U = Q[:, :r]; s.A = s.U * s.a; s.B1 = Q[:, r:r + q]; s.B2 = Q[:, r + q:]
        s2 = sig**2; s.g = s.a**2 / (s.a**2 + s2); s.D = s.U @ np.diag(s.a**4 / (s.a**2 + s2)) @ s.U.T
        s.c = (d - r) * np.sum(s2 * (2 * s.a**2 + s2) / (s.a**2 * (s.a**2 + s2)))
        s.kappa = q * (d - r) * np.sum((s.a**2 + s2) / s.a**6)

    def excess_sub(s, V):  # excess = tr(Gamma U^T (I - P_V) U) for an orthonormal basis V of the whitened row space
        P = V @ V.T
        return np.sum(s.g * np.diag(s.U.T @ (np.eye(s.d) - P) @ s.U))

    def psi(s, tau, m):
        v = [s.excess_sub(top(s.D + tau * (Z.T @ Z), s.r)) for Z in rng.standard_normal((m, s.q, s.d))]
        return np.mean(v), np.std(v) / np.sqrt(m)

    def full(s, nu, n, m):
        d, r, q, sig, A = s.d, s.r, s.q, s.sig, s.A
        S11 = A @ A.T + nu * s.B1 @ s.B1.T + sig**2 * np.eye(d)
        risk = lambda E: r - np.trace(np.linalg.solve(E @ S11 @ E.T, E @ A) @ (E @ A).T)
        r0 = r - np.sum(s.g); em, ec = [], []
        for _ in range(m):
            z = rng.standard_normal((n, r))
            x1 = z @ A.T + np.sqrt(nu) * rng.standard_normal((n, q)) @ s.B1.T + sig * rng.standard_normal((n, d))
            x2 = z @ A.T + np.sqrt(nu) * rng.standard_normal((n, q)) @ s.B2.T + sig * rng.standard_normal((n, d))
            T11, T22, T21 = x1.T @ x1 / n, x2.T @ x2 / n, x2.T @ x1 / n
            Co = T21 @ np.linalg.inv(T11); em.append(risk(top(Co @ T21.T, r).T @ Co) - r0)
            L1 = np.linalg.inv(np.linalg.cholesky(T11)); L2 = np.linalg.inv(np.linalg.cholesky(T22)); K = L2 @ T21 @ L1.T
            ec.append(risk((L1.T @ top(K.T @ K, r)).T) - r0)
        return np.mean(em), np.std(em) / np.sqrt(m), np.mean(ec), np.std(ec) / np.sqrt(m)


M = Model(12, 2, 3, 0.5, [1.0, 0.7])
p, se = M.psi(1e-4, 40000)
print(f"kappa {M.kappa:.1f}; Psi(1e-4)/1e-8 = {p / 1e-8:.1f} +- {se / 1e-8:.1f}")
assert abs(p / 1e-8 - M.kappa) < 4 * se / 1e-8 + 0.03 * M.kappa
for mod, inf in [(M, (1 - 2 / 12) * np.sum(M.g)), (Model(10, 3, 2, 0.4, [0.9] * 3), 2 * (1 - 3 / 10) * 0.9**2 / (0.9**2 + 0.16))]:
    p, se = mod.psi(1e4, 20000)
    print(f"q {mod.q} r {mod.r}: Psi(1e4) = {p:.4f} +- {se:.4f}, formula {inf:.4f}")
    assert abs(p - inf) < 4 * se + 1e-3
ps = []
for tau in [0.001, 0.01, 0.03, 0.1, 0.3, 1.0, 3.0]:
    p, se = M.psi(tau, 4000); ps.append(p)
    for n in [1000, 4000]:
        f, fse, cc, cse = M.full(tau * n, n, 200)
        pred = M.c / n + p
        print(f"tau {tau:5} n {n}: MAE {f:.4f} +- {fse:.4f}, c/n + Psi {pred:.4f}; n * CCA {n * cc:.2f} +- {n * cse:.2f} (c {M.c:.2f})")
        assert abs(f - pred) < 4 * (fse + se) + 2 * M.c / n  # the error term of the law is O(1/n) here
        assert abs(n * cc - M.c) < 4 * n * cse + 0.25 * M.c
assert all(x < y for x, y in zip(ps, ps[1:])), "Psi not increasing on the grid"
print("all asserts passed")
