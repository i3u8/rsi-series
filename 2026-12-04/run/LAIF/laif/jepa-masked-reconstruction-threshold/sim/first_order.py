"""Two views x_v = A s + B_v n_v + sigma e_v with view-specific nuisance n_v ~ N(0, nu I_q), A^T B_v = 0.
Subspace error of span(A) for (i) masked linear reconstruction (rank-r regression of x2 on x1, the column space
of the fitted map) and (ii) CCA (the view-2 canonical directions mapped back, Sigma22 w).  Prints n E||sin Theta||_F^2
against the first-order prediction for (i): (nu ||B2||_F^2 + sigma^2 (d - r)) sum_i (a_i^2 + sigma^2) / a_i^4."""
import numpy as np

rng = np.random.default_rng(0)
d, r, q, sig, n, reps = 12, 2, 3, 0.5, 4000, 300
a = np.array([1.0, 0.7])
Q, _ = np.linalg.qr(rng.standard_normal((d, r + 2 * q)))
U = Q[:, :r]; A = U * a; B1 = Q[:, r:r + q]; B2 = Q[:, r + q:]


def sin2(Uh):
    Uh, _ = np.linalg.qr(Uh)
    return float(np.sum((Uh - U @ (U.T @ Uh)) ** 2))


def top(Mt, k):
    w, V = np.linalg.eigh((Mt + Mt.T) / 2)
    return V[:, np.argsort(w)[::-1][:k]]


for nu in [0.0, 1.0, 4.0, 16.0]:
    em, ec = [], []
    for _ in range(reps):
        s = rng.standard_normal((n, r))
        x1 = s @ A.T + np.sqrt(nu) * rng.standard_normal((n, q)) @ B1.T + sig * rng.standard_normal((n, d))
        x2 = s @ A.T + np.sqrt(nu) * rng.standard_normal((n, q)) @ B2.T + sig * rng.standard_normal((n, d))
        S11, S22, S21 = x1.T @ x1 / n, x2.T @ x2 / n, x2.T @ x1 / n
        em.append(sin2(top(S21 @ np.linalg.solve(S11, S21.T), r)))
        W22 = np.linalg.inv(np.linalg.cholesky(S22))  # S22^{-1/2} up to rotation: L^{-1}
        W11 = np.linalg.inv(np.linalg.cholesky(S11))
        Vc = top(W22 @ S21 @ np.linalg.solve(S11, S21.T) @ W22.T, r)
        ec.append(sin2(np.linalg.cholesky(S22) @ Vc))  # S22 w = L Vc: the direction in view-2 space
    pred = (nu * q + sig ** 2 * (d - r)) * np.sum((a ** 2 + sig ** 2) / a ** 4)
    print(f"nu {nu:5.1f}  MAE n*E sin2 {n*np.mean(em):8.2f} (first order {pred:8.2f})   CCA n*E sin2 {n*np.mean(ec):8.2f}")
