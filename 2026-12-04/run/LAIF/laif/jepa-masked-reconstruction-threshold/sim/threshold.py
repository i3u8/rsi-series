"""Encoders of masked linear reconstruction and of linear JEPA with exact whitening (CCA) in the two-view spiked
model x_v = A s + B_v n_v + sigma e_v with view-specific nuisance n_v ~ N(0, nu I_q), A^T B_v = 0.
Checks, with asserts, on two configurations: the first-order constant c (both encoders), the second-order constant
kappa of the reconstruction encoder, and that the excess of the CCA encoder does not grow with nu.
One core, NumPy, about 15 minutes."""
import numpy as np

CONFIGS = [dict(d=12, r=2, q=3, sig=0.5, a=[1.0, 0.7], seed=1), dict(d=16, r=3, q=2, sig=0.6, a=[1.2, 0.9, 0.8], seed=2)]
REPS = 200


def top(Mt, k):
    w, V = np.linalg.eigh((Mt + Mt.T) / 2)
    return V[:, np.argsort(w)[::-1][:k]]


def run(d, r, q, sig, a, seed):
    rng = np.random.default_rng(seed); a = np.array(a); s2 = sig ** 2
    Q, _ = np.linalg.qr(rng.standard_normal((d, r + 2 * q)))
    U = Q[:, :r]; A = U * a; B1 = Q[:, r:r + q]; B2 = Q[:, r + q:]
    c = (d - r) * np.sum(s2 * (2 * a**2 + s2) / (a**2 * (a**2 + s2)))
    kap = q * (d - r) * np.sum((a**2 + s2) / a**6)
    out = {}
    for nu, n in [(0.0, 20000), (16.0, 20000), (64.0, 64000)]:
        S11t = A @ A.T + nu * B1 @ B1.T + s2 * np.eye(d)
        risk = lambda E: r - np.trace(np.linalg.solve(E @ S11t @ E.T, E @ A) @ (E @ A).T)
        r0 = risk(A.T @ np.linalg.inv(S11t))
        em, ec = [], []
        for _ in range(REPS):
            s = rng.standard_normal((n, r))
            x1 = s @ A.T + np.sqrt(nu) * rng.standard_normal((n, q)) @ B1.T + sig * rng.standard_normal((n, d))
            x2 = s @ A.T + np.sqrt(nu) * rng.standard_normal((n, q)) @ B2.T + sig * rng.standard_normal((n, d))
            S11, S22, S21 = x1.T @ x1 / n, x2.T @ x2 / n, x2.T @ x1 / n
            Coef = S21 @ np.linalg.inv(S11)
            em.append(risk(top(Coef @ S21.T, r).T @ Coef) - r0)
            L1i = np.linalg.inv(np.linalg.cholesky(S11)); L2i = np.linalg.inv(np.linalg.cholesky(S22))
            Kc = L2i @ S21 @ L1i.T
            ec.append(risk((L1i.T @ top(Kc.T @ Kc, r)).T) - r0)
        em, ec = np.array(em), np.array(ec)
        out[nu] = (n, n * em.mean(), n * em.std() / np.sqrt(REPS), n * ec.mean(), n * ec.std() / np.sqrt(REPS))
        print(f"  nu {nu:5.1f} n {n:6d}: n*excess MAE {out[nu][1]:8.2f} +- {out[nu][2]:5.2f}   CCA {out[nu][3]:7.2f} +- {out[nu][4]:4.2f}")
    return c, kap, out


for cf in CONFIGS:
    print({k: v for k, v in cf.items() if k != "seed"})
    c, kap, out = run(**cf)
    n, m, se, _, _ = out[64.0]
    kap_hat, kap_se = (n * m - n * c) / 64.0**2, n * se / 64.0**2
    print(f"  c = {c:.2f}, kappa = {kap:.1f}; estimated kappa {kap_hat:.1f} +- {kap_se:.1f}")
    for nu in out:  # first-order constant, both encoders, where nu^2/n is small
        if nu == 0.0:
            assert abs(out[nu][1] / c - 1) < 0.06 and abs(out[nu][3] / c - 1) < 0.06
        assert abs(out[nu][3] / c - 1) < 0.08, "CCA excess grows with nu"
    assert abs(kap_hat - kap) < 3 * kap_se + 0.15 * kap, "second-order constant"
    assert out[64.0][1] > out[64.0][3] + 5 * (out[64.0][2] + out[64.0][4]), "MAE above CCA at large nu"
print("all asserts passed")
