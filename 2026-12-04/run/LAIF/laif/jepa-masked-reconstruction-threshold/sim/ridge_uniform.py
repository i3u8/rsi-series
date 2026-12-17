"""Theorem 8 for large nu and moderate n (with asserts): n times the mean excess of ridge CCA (lam = 0.165) stays within 10 %
of c(lam, nu) up to nu = 1e6 at n = 500 and 2000, and below that of CCA."""
import numpy as np
exec(open("ridge_first_order.py").read().split("assert np.isclose")[0])
for n in [500, 2000]:
    for nu in [1e2, 1e4, 1e6]:
        S11 = A @ A.T + nu * B1 @ B1.T + s2 * np.eye(d)
        risk = lambda E: r - np.trace(np.linalg.solve(E @ S11 @ E.T, E @ A) @ (E @ A).T)
        r0 = r - np.sum(a**2 / (a**2 + s2)); ex = {0.0: [], 0.165: []}
        for _ in range(300):
            s = rng.standard_normal((n, r))
            x1 = s @ A.T + np.sqrt(nu) * rng.standard_normal((n, q)) @ B1.T + sig * rng.standard_normal((n, d))
            x2 = s @ A.T + np.sqrt(nu) * rng.standard_normal((n, q)) @ B2.T + sig * rng.standard_normal((n, d))
            T11, T22, T21 = x1.T @ x1 / n, x2.T @ x2 / n, x2.T @ x1 / n
            for l in ex:
                W1, W2 = isq(T11 + l * np.eye(d)), isq(T22 + l * np.eye(d)); K = W2 @ T21 @ W1
                ex[l].append(risk((W1 @ top(K.T @ K, r)).T) - r0)
        m0, m1 = n * np.mean(ex[0.0]), n * np.mean(ex[0.165])
        assert abs(m1 / c(0.165, nu) - 1) < 0.1 and abs(m0 / c(0, nu) - 1) < 0.1 and m1 < m0
        print(f"n {n} nu {nu:g}: " + "  ".join(f"lam {l}: {n*np.mean(v):6.2f} (c {c(l, nu):5.2f})" for l, v in ex.items()), flush=True)
print("all asserts passed")
