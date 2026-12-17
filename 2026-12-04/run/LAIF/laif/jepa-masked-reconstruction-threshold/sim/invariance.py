"""Proposition 2: with T_v = I + (sigma/sqrt(nu + sigma^2) - 1) B_v B_v^T, the pair (T_1 x_1, T_2 x_2) has the law of
the model with nu = 0, sample CCA is equivariant, and the probe excess is invariant under x_1 -> T_1 x_1, E -> E T_1^{-1}.
Checks pathwise that the excess of the CCA encoder computed in the original model equals the one computed from the
transformed data in the nu = 0 model, and that the masked-reconstruction encoder does not have this property."""
import numpy as np

rng = np.random.default_rng(3)


def top(Mt, k):
    w, V = np.linalg.eigh((Mt + Mt.T) / 2)
    return V[:, np.argsort(w)[::-1][:k]]


def cca_enc(x1, x2, r):
    n = len(x1); S11, S22, S21 = x1.T @ x1 / n, x2.T @ x2 / n, x2.T @ x1 / n
    L1i = np.linalg.inv(np.linalg.cholesky(S11)); L2i = np.linalg.inv(np.linalg.cholesky(S22))
    Kc = L2i @ S21 @ L1i.T
    return (L1i.T @ top(Kc.T @ Kc, r)).T


def mae_enc(x1, x2, r):
    n = len(x1); S11, S21 = x1.T @ x1 / n, x2.T @ x1 / n
    Coef = S21 @ np.linalg.inv(S11)
    return top(Coef @ S21.T, r).T @ Coef


worst, gap = 0.0, 0.0
for d, r, q, sig, nu, same in [(12, 2, 3, 0.5, 50.0, False), (10, 1, 9, 0.1, 1e3, False), (12, 2, 3, 0.5, 20.0, True)]:
    a = np.linspace(1.0, 0.6, r)
    Q, _ = np.linalg.qr(rng.standard_normal((d, r + 2 * q)) if r + 2 * q <= d else rng.standard_normal((d, d)))
    U = Q[:, :r]; A = U * a; B1 = Q[:, r:r + q]
    B2 = B1 if same or r + 2 * q > d else Q[:, r + q:r + 2 * q]
    T1 = np.eye(d) + (sig / np.sqrt(nu + sig**2) - 1) * B1 @ B1.T
    T2 = np.eye(d) + (sig / np.sqrt(nu + sig**2) - 1) * B2 @ B2.T
    S11 = A @ A.T + nu * B1 @ B1.T + sig**2 * np.eye(d); S11_0 = A @ A.T + sig**2 * np.eye(d)
    assert np.allclose(T1 @ S11 @ T1.T, S11_0) and np.allclose(T1 @ A, A)
    risk = lambda E, S: r - np.trace(np.linalg.solve(E @ S @ E.T, E @ A) @ (E @ A).T)
    for _ in range(20):
        n = 400
        s = rng.standard_normal((n, r))
        x1 = s @ A.T + np.sqrt(nu) * rng.standard_normal((n, q)) @ B1.T + sig * rng.standard_normal((n, d))
        x2 = s @ A.T + np.sqrt(nu) * rng.standard_normal((n, q)) @ B2.T + sig * rng.standard_normal((n, d))
        e_orig = risk(cca_enc(x1, x2, r), S11)
        e_tr = risk(cca_enc(x1 @ T1.T, x2 @ T2.T, r), S11_0)
        worst = max(worst, abs(e_orig - e_tr) / e_tr)
        m_orig = risk(mae_enc(x1, x2, r), S11); m_tr = risk(mae_enc(x1 @ T1.T, x2 @ T2.T, r), S11_0)
        gap = max(gap, abs(m_orig - m_tr) / m_tr)
print(f"CCA: worst relative difference {worst:.1e}; masked reconstruction: largest relative difference {gap:.2f}")
assert worst < 1e-8, "CCA excess not invariant"
assert gap > 0.1, "masked reconstruction unexpectedly invariant"
print("all asserts passed")
