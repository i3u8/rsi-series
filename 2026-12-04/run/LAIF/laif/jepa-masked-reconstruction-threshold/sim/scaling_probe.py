"""Same two-view model as first_order.py.  Excess risk of the best linear probe of s from z = E x1 (population risk
with the true covariances) over the population-optimal rank-r encoder, for the encoder of (i) masked linear
reconstruction E = U_hat^T S21 S11^{-1} and (ii) CCA (view-1 canonical weights).  n times the mean excess risk."""
import numpy as np

rng = np.random.default_rng(1)
d, r, q, sig, reps = 12, 2, 3, 0.5, 150
a = np.array([1.0, 0.7])
Q, _ = np.linalg.qr(rng.standard_normal((d, r + 2 * q)))
U = Q[:, :r]; A = U * a; B1 = Q[:, r:r + q]; B2 = Q[:, r + q:]


def top(Mt, k):
    w, V = np.linalg.eigh((Mt + Mt.T) / 2)
    return V[:, np.argsort(w)[::-1][:k]]


for nu, n in [(16.0, 1000), (16.0, 4000), (16.0, 16000), (64.0, 4000), (64.0, 16000), (64.0, 64000), (256.0, 64000)]:
    S11t = A @ A.T + nu * B1 @ B1.T + sig ** 2 * np.eye(d)
    risk = lambda E: r - np.trace(np.linalg.solve(E @ S11t @ E.T, E @ A) @ (E @ A).T)
    r0 = risk(A.T @ np.linalg.inv(S11t))
    em, ec = [], []
    for _ in range(reps):
        s = rng.standard_normal((n, r))
        x1 = s @ A.T + np.sqrt(nu) * rng.standard_normal((n, q)) @ B1.T + sig * rng.standard_normal((n, d))
        x2 = s @ A.T + np.sqrt(nu) * rng.standard_normal((n, q)) @ B2.T + sig * rng.standard_normal((n, d))
        S11, S22, S21 = x1.T @ x1 / n, x2.T @ x2 / n, x2.T @ x1 / n
        Coef = S21 @ np.linalg.inv(S11)
        Uh = top(Coef @ S21.T, r)
        em.append(risk(Uh.T @ Coef) - r0)
        L1i = np.linalg.inv(np.linalg.cholesky(S11)); L2i = np.linalg.inv(np.linalg.cholesky(S22))
        Kc = L2i @ S21 @ L1i.T
        V1 = top(Kc.T @ Kc, r)
        ec.append(risk((L1i.T @ V1).T) - r0)
    print(f"nu {nu:5.1f} n {n:6d}  oracle risk {r0:.4f}   n*excess: MAE encoder {n*np.mean(em):7.3f}   CCA encoder {n*np.mean(ec):7.3f}")
