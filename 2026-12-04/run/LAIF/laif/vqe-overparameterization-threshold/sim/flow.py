"""Empirical over-parameterization threshold for the partially trainable ansatz of 2205.12481 (Def 3.1).
U(theta) = U_p e^{-i theta_p H} ... U_1 e^{-i theta_1 H} U_0, U_l Haar, H = diag(+-1) (flat, traceless), eta = 1/(pZ),
Euler steps of gradient flow; success = fidelity with ground state >= 0.99 at time T."""
import numpy as np, sys, math
from scipy.stats import unitary_group
def run(d, p, M_eig, T=40.0, dt=0.05, seed=0):
    rng = np.random.default_rng(seed)
    Us = [unitary_group.rvs(d, random_state=rng) for _ in range(p + 1)]
    h = np.array([1.0] * (d // 2) + [-1.0] * (d - d // 2)); Z = (h**2).sum() / (d * d - 1)
    theta = rng.uniform(0, 2 * np.pi, p); eta = 1 / (p * Z)
    phi0 = Us[0][:, 0]
    for step in range(int(T / dt)):
        fw = []; v = phi0
        for l in range(p):
            v = np.exp(-1j * theta[l] * h) * v; fw.append(v); v = Us[l + 1] @ v
        psi = v; lam = M_eig * psi; g = np.empty(p)
        for l in range(p - 1, -1, -1):
            lam = Us[l + 1].conj().T @ lam                      # costate at the point after the rotation l
            g[l] = 2 * np.real(np.vdot(lam, -1j * h * fw[l]))
            lam = np.exp(1j * theta[l] * h) * lam
        theta -= dt * eta * g
        if step % 100 == 0 and abs(psi[0])**2 > 0.999: break
    return abs(psi[0])**2
if __name__ == "__main__":
    d = int(sys.argv[1]); ps = [int(x) for x in sys.argv[2].split(",")]; trials = int(sys.argv[3])
    lam = np.concatenate([[0.0], np.linspace(1, 2, d - 1)])     # gap 1, kappa = 2, ground state e_0
    for p in ps:
        f = [run(d, p, lam, seed=s) for s in range(trials)]
        print(f"d={d} p={p} success={np.mean(np.array(f) >= 0.99):.2f} median_fid={np.median(f):.3f}", flush=True)
