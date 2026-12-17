"""README, Lemma F and Theorem 5: one query = a box-system path of duration beta/sqrt K, sin beta = sqrt(K/N).

Step (exact): X'_j^2 = X_j^2 - 4 Re z_j + 4 e_j^2 h, z_j = <Pi_j Psi, Pi_j Pi Psi>, e = sqrt(d/N).
With A_j = Re z_j/(e_j sqrt h) (|A_j| <= X_j), B_j^2 = X_j^2 - A_j^2: e.A = sqrt h and
X'_j^2 = (Refl_e A)_j^2 + B_j^2, and Refl_e followed by r -> -r is the rotation about a by 2 beta.
So t -> moduli(Rot_a(2 beta t) A, B) joins X to X' and obeys the box bound with box time beta/sqrt K.
"""
import os, sys
for v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "RAYON_NUM_THREADS"):
    os.environ[v] = "1"
import numpy as np

rng = np.random.default_rng(11)


def rot(axis, ang):
    k = axis / np.linalg.norm(axis); Kx = np.array([[0, -k[2], k[1]], [k[2], 0, -k[0]], [-k[1], k[0], 0]])
    return np.eye(3) + np.sin(ang) * Kx + (1 - np.cos(ang)) * Kx @ Kx


def check_instances(trials=300):
    worst = 0.0
    for trial in range(trials):
        K = int(rng.integers(2, 5)); b = int(rng.integers(1, 5)); N = K * b; w = int(rng.integers(1, 3)); D = N * w
        Psi = rng.normal(size=(N, D)) + 1j * rng.normal(size=(N, D))
        if trial % 3 == 0: Psi[:] = Psi[0]
        Psi /= np.linalg.norm(Psi)
        blk = np.arange(N) // b
        P1 = np.full((N, N), 1 / N); Bm = (blk[:, None] == blk[None, :]) / b; Pj = [P1, Bm - P1, np.eye(N) - Bm]
        G = np.zeros_like(Psi)
        for x in range(N):
            Q, _ = np.linalg.qr(rng.normal(size=(w, w)) + 1j * rng.normal(size=(w, w))); k = int(rng.integers(0, w + 1))
            Px = Q[:, :k] @ Q[:, :k].conj().T; Ex = np.zeros((D, D), complex); Ex[x * w:(x + 1) * w, x * w:(x + 1) * w] = Px
            G[x] = Ex @ Psi[x]
        h = np.vdot(Psi, G).real; Psi2 = Psi - 2 * G
        if h < 1e-12: continue
        X = np.array([np.linalg.norm(P @ Psi) for P in Pj]); X2 = np.array([np.linalg.norm(P @ Psi2) for P in Pj])
        e = np.sqrt(np.array([1, K - 1, N - K]) / N)
        z = np.array([np.vdot(P @ Psi, P @ G).real for P in Pj])
        A = np.where(e > 0, z / np.where(e > 0, e, 1) / np.sqrt(h), 0.0)
        assert np.all(np.abs(A) <= X + 1e-10) and abs(e @ A - np.sqrt(h)) < 1e-10
        B = np.sqrt(np.maximum(X ** 2 - A ** 2, 0))
        RA = A - 2 * (e @ A) * e
        assert np.allclose(np.sqrt(RA ** 2 + B ** 2), X2, atol=1e-10)
        # Refl_e then flip r = rotation about a by 2 beta
        a = np.array([np.sqrt(K - 1), -1, 0]) / np.sqrt(K); be = np.arcsin(np.sqrt(K / N))
        R = np.diag([1, 1, -1]) @ (np.eye(3) - 2 * np.outer(e, e))
        ang = 2 * be if np.allclose(rot(a, 2 * be), R, atol=1e-10) else -2 * be
        assert np.allclose(rot(a, ang), R, atol=1e-10)
        # the moduli path satisfies |dp|, |ds| <= 2 r dtau with dtau = |ang| dt / (2 sqrt K) (discretized)
        n = 4000; ts = np.linspace(0, 1, n + 1)
        M = np.array([np.sqrt((rot(a, ang * t) @ A) ** 2 + B ** 2) for t in ts])
        assert np.allclose(M[0], X, atol=1e-10) and np.allclose(M[-1], X2, atol=1e-10)
        dtau = abs(ang) / (2 * np.sqrt(K)) / n
        rmax = np.maximum(M[:-1, 2], M[1:, 2]) + abs(ang) / n          # r is |ang|-Lipschitz in t: bound on the cell
        dp = np.abs(np.diff(M[:, 0])); ds = np.abs(np.diff(M[:, 1])) / np.sqrt(K - 1)
        worst = max(worst, np.max(np.maximum(dp, ds) / (2 * rmax * dtau)))
    assert worst <= 1 + 1e-9, worst
    print(f"comparison lemma on {trials} random instances: max box ratio {worst:.6f} (<= 1)")


def tau_grk(K):
    from scan import c_grk
    return np.pi / 4 - c_grk(K) / np.sqrt(K)


def bound(K, N): return np.sqrt(K) * tau_grk(K) / np.arcsin(np.sqrt(K / N))


def tstar(N, K):
    import psym
    if N // K >= 3:
        from scan import tfrac
        return tfrac(N, K)[1]
    T = 1
    while psym.full(N, K, T) > 1e-6: T += 1
    return T


if __name__ == "__main__":
    check_instances(int(sys.argv[1]) if len(sys.argv) > 1 else 300)
    cases = [(2, 2), (3, 3), (4, 4), (5, 5), (2, 4), (3, 6), (4, 8), (2, 6), (3, 9), (4, 12), (2, 20), (5, 25),
             (2, 200), (4, 400), (8, 800), (3, 3000), (4, 10000), (8, 10000), (4, 1000000)]
    for K, N in cases:
        Bd = bound(K, N); T = tstar(N, K)
        old = np.pi / 4 * np.sqrt(N) - (np.pi / 4 - tau_grk(K)) * np.sqrt(N)   # sqrt N tau_GRK
        print(f"K={K} N={N} b={N // K}: bound sqrtK tau/beta = {Bd:.4f}  T* = {T}  sqrtN tau_GRK = {old:.4f}", flush=True)
        assert T >= Bd - 1e-9
    print("ok")
