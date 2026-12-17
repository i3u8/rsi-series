"""Ridge-whitened latent prediction (with asserts). The view-1 encoder solves S12 (S22 + lam)^{-1} S21 w = rho (S11 + lam) w
(top r); lam = 0 is CCA, lam -> infinity is PLS. First-order constant (sketch of Theorem 8):
  n * E ex -> c(lam, nu) = sum_i f_i(lam) * g(lam, nu),
  f_i = a_i^2 / (a_i^2 + s2)^2 * (k_i^2 (a_i^2 + s2) - 2 k_i a_i^2 + a_i^2 + s2),  k_i = (a_i^2 + s2 + lam) / a_i^2,
  g = q (nu + s2)^2 / (nu + s2 + lam)^2 + (d - r - q) s2^2 / (s2 + lam)^2.
c(0, nu) is the CCA constant for every nu; c(lam, nu) increases in nu to a finite limit for lam > 0."""
import numpy as np
rng = np.random.default_rng(7)
d, r, q, sig = 12, 2, 3, 0.5; s2 = sig**2; a = np.array([1.0, 0.7])
Q, _ = np.linalg.qr(rng.standard_normal((d, r + 2 * q)))
U = Q[:, :r]; A = U * a; B1 = Q[:, r:r + q]; B2 = Q[:, r + q:]
top = lambda M, k: (lambda w, V: V[:, np.argsort(w)[::-1][:k]])(*np.linalg.eigh((M + M.T) / 2))
isq = lambda M: (lambda w, V: V @ np.diag(w**-0.5) @ V.T)(*np.linalg.eigh(M))


def c(lam, nu):
    k = (a**2 + s2 + lam) / a**2
    f = a**2 / (a**2 + s2)**2 * (k**2 * (a**2 + s2) - 2 * k * a**2 + a**2 + s2)
    g = q * (nu + s2)**2 / (nu + s2 + lam)**2 + (d - r - q) * s2**2 / (s2 + lam)**2
    return np.sum(f * g)


assert np.isclose(c(0, 7.0), (d - r) * np.sum(s2 * (2 * a**2 + s2) / (a**2 * (a**2 + s2))))
n, reps, worst = 20000, 150, 0.0
for nu in [0.0, 1.0, 4.0, 100.0]:
    S11 = A @ A.T + nu * B1 @ B1.T + s2 * np.eye(d)
    risk = lambda E: r - np.trace(np.linalg.solve(E @ S11 @ E.T, E @ A) @ (E @ A).T)
    r0 = r - np.sum(a**2 / (a**2 + s2)); lams = [0.0, 0.2, 1.0, 5.0]; ex = {l: [] for l in lams}
    for _ in range(reps):
        s = rng.standard_normal((n, r))
        x1 = s @ A.T + np.sqrt(nu) * rng.standard_normal((n, q)) @ B1.T + sig * rng.standard_normal((n, d))
        x2 = s @ A.T + np.sqrt(nu) * rng.standard_normal((n, q)) @ B2.T + sig * rng.standard_normal((n, d))
        T11, T22, T21 = x1.T @ x1 / n, x2.T @ x2 / n, x2.T @ x1 / n
        for l in lams:
            W1, W2 = isq(T11 + l * np.eye(d)), isq(T22 + l * np.eye(d)); K = W2 @ T21 @ W1
            ex[l].append(risk((W1 @ top(K.T @ K, r)).T) - r0)
    for l, v in ex.items():
        m, se = n * np.mean(v), n * np.std(v) / np.sqrt(reps); z = (m - c(l, nu)) / se
        worst = max(worst, abs(m / c(l, nu) - 1))
        print(f"nu {nu:5}: lam {l:3}: n*ex {m:7.2f} +- {se:5.2f}   c(lam, nu) {c(l, nu):7.2f}   z {z:5.1f}", flush=True)
        assert abs(m / c(l, nu) - 1) < 0.08 or abs(z) < 3, (nu, l)
print(f"largest relative deviation {worst:.3f}; all asserts passed")
