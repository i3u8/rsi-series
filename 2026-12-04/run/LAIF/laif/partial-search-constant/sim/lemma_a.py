"""Lemma A (exact one-query step, every N) on random instances: Psi in C^N (x) C^d, query O = I - 2 Pi,
Pi = sum_x |x><x| (x) E_x with E_x = |x><x|_query (x) P_x (mutually orthogonal projectors).
Pi_1, Pi_2, Pi_3 = isotypic projectors of S_b wr S_K on C^N (uniform; block-constant minus uniform; in-block zero-sum).
Checks: ||Pi_j Pi Psi||^2 = (d_j/N) h, sqrt(h) <= sigma.X and sigma.X', |dp| <= 2 sqrt(h/N), |ds| <= 2 sqrt(h/N)."""
import numpy as np
rng = np.random.default_rng(7)
for trial in range(300):
    K = int(rng.integers(2, 5)); b = int(rng.integers(2, 5)); N = K * b; w = int(rng.integers(1, 3))   # workspace dim
    D = N * w                                                         # query register (N) x workspace (w)
    Psi = rng.normal(size=(N, D)) + 1j * rng.normal(size=(N, D))
    if trial % 3 == 0: Psi[:] = Psi[0]                               # also states close to the start
    Psi /= np.linalg.norm(Psi)
    blk = np.arange(N) // b
    P1 = np.full((N, N), 1 / N); B = (blk[:, None] == blk[None, :]) / b; Pj = [P1, B - P1, np.eye(N) - B]
    E = []                                                            # E_x on C^D: |x><x| (x) random projector P_x
    for x in range(N):
        Q, _ = np.linalg.qr(rng.normal(size=(w, w)) + 1j * rng.normal(size=(w, w))); k = int(rng.integers(0, w + 1))
        Px = Q[:, :k] @ Q[:, :k].conj().T; Ex = np.zeros((D, D), complex); Ex[x * w:(x + 1) * w, x * w:(x + 1) * w] = Px; E.append(Ex)
    G = np.array([E[x] @ Psi[x] for x in range(N)])                   # Pi Psi (row x = input x)
    h = np.vdot(Psi, G).real; Psi2 = Psi - 2 * G
    nrm = lambda P, V: np.linalg.norm(P @ V)
    d = [1, K - 1, N - K]; sig = np.sqrt(np.array(d) / N)
    for j in range(3): assert abs(nrm(Pj[j], G) ** 2 - d[j] / N * h) < 1e-10
    X = np.array([nrm(P, Psi) for P in Pj]); X2 = np.array([nrm(P, Psi2) for P in Pj])
    assert np.sqrt(h) <= sig @ X + 1e-12 and np.sqrt(h) <= sig @ X2 + 1e-12
    p, s = X[0], X[1] / np.sqrt(K - 1); p2, s2 = X2[0], X2[1] / np.sqrt(K - 1)
    assert abs(p2 - p) <= 2 * np.sqrt(h / N) + 1e-12 and abs(s2 - s) <= 2 * np.sqrt(h / N) + 1e-12
    assert abs(np.linalg.norm(Psi2) - 1) < 1e-12
# final condition: block-diagonal Gram => s = p
for trial in range(50):
    K, b = 3, 4; N = K * b; blk = np.arange(N) // b
    V = rng.normal(size=(N, 3 * K)); V[np.arange(N)[:, None] // b != np.arange(3 * K)[None, :] // 3] = 0   # blocks in orthogonal subspaces
    V /= np.linalg.norm(V, axis=1, keepdims=True); M = V @ V.T
    x1 = M.sum() / N ** 2; x12 = sum(M[blk == k][:, blk == k].sum() for k in range(K)) / (b * N)
    assert abs((x12 - x1) - (K - 1) * x1) < 1e-12
print("lemma A ok")
