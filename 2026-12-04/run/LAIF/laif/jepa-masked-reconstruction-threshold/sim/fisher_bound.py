"""Theorem 9 (with asserts): local asymptotic minimax bound for the probe excess in the two-view model with unrestricted view covariances
(Sigma_12 = A1 A2^T of rank r, Sigma_11, Sigma_22 free). n * bound equals the constant c of latent prediction with whitened embeddings,
for every nu."""
import numpy as np
rng = np.random.default_rng(0)


def bound(d, r, q, a, s2, nu, structured=False):
    Q, _ = np.linalg.qr(rng.standard_normal((d, d))); U = Q[:, :r]; V = Q[:, r:]; B1 = V[:, :q]; B2 = V[:, q:2 * q] if 2 * q <= d - r else V[:, :q]
    S11 = U @ np.diag(a**2) @ U.T + nu * B1 @ B1.T + s2 * np.eye(d); S22 = U @ np.diag(a**2) @ U.T + nu * B2 @ B2.T + s2 * np.eye(d)
    C0 = np.diag(a**2) @ U.T
    iu = np.triu_indices(d); nW, nC, nS = (d - r) * r, r * d, len(iu[0])
    def sym(v):
        M = np.zeros((d, d)); M[iu] = v; return M + M.T - np.diag(np.diag(M))
    th0 = np.concatenate([np.zeros(nW), C0.ravel(), S11[iu], S22[iu]])
    def unpack(th):
        W = th[:nW].reshape(d - r, r); C = th[nW:nW + nC].reshape(r, d)
        return W, C, sym(th[nW + nC:nW + nC + nS]), sym(th[nW + nC + nS:])
    def Sig(th):
        W, C, A, B = unpack(th); X = (U + V @ W) @ C
        return np.block([[A, X], [X.T, B]])
    def phi(th):
        W, C, A, B = unpack(th); e = np.linalg.solve(A, U + V @ W)
        return ((V.T @ e) @ np.linalg.inv(U.T @ e)).ravel()
    h = 1e-6; p = len(th0); S = Sig(th0); Si = np.linalg.inv(S)
    dS = [(Sig(th0 + h * np.eye(p)[j]) - Sig(th0 - h * np.eye(p)[j])) / (2 * h) for j in range(p)]
    I = np.array([[0.5 * np.trace(Si @ dS[j] @ Si @ dS[k]) for k in range(p)] for j in range(p)])
    G = np.array([(phi(th0 + h * np.eye(p)[j]) - phi(th0 - h * np.eye(p)[j])) / (2 * h) for j in range(p)]).T
    Cov = G @ np.linalg.pinv(I) @ G.T                       # per-sample covariance of Omega (vec, row-major (d-r) x r)
    Gam = a**2 / (a**2 + s2)**2; M = V.T @ S11 @ V; tot = 0.0
    for i in range(r):
        idx = [k * r + i for k in range(d - r)]
        tot += Gam[i] * np.trace(M @ Cov[np.ix_(idx, idx)])
    return tot


for d, r, q, a in [(5, 1, 1, np.array([1.0])), (6, 2, 1, np.array([1.0, 0.7]))]:
    s2 = 0.25; c = (d - r) * np.sum(s2 * (2 * a**2 + s2) / (a**2 * (a**2 + s2)))
    for nu in [0.0, 1.0, 10.0]:
        b = bound(d, r, q, a, s2, nu); assert abs(b / c - 1) < 1e-5, (d, nu, b, c)
        print(f"d {d} r {r} nu {nu:4}: n*bound {b:.6f}   c {c:.6f}", flush=True)
print("all asserts passed")
