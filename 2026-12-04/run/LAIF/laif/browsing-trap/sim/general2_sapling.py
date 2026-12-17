"""Section 8.1 of GENERAL_proof.md: the sapling layer is stable for any number H of satiating browser groups.
Checks y^T W <= theta y^T (y_h = (1 + a_h h_h B_h)/(a_h h_h)), rho(W) < 1, J_nn Hurwitz, at arbitrary sapling
states n >= 0 (not only equilibria), including sequential-stage groups and strong satiation.
Run: python general2_sapling.py"""
import numpy as np
from general_model import rand_species, Nmat

rng = np.random.default_rng(11)
worst = 0.0
for it in range(4000):
    Nsp, H = int(rng.integers(1, 4)), int(rng.integers(2, 5))
    sps = [rand_species(rng, int(rng.integers(1, 7)), H) for _ in range(Nsp)]
    if it % 2:                                            # hard case: group h browses only stage h (sequential stages)
        for sp in sps:
            sp["pi"] = np.array([[rng.uniform(0.5, 50) if c % H == h else 0.0 for h in range(H)] for c in range(sp["k"])])
    Psi = 10 ** rng.uniform(-2, 2, H)
    a = rng.uniform(0.5, 2, H); hh = 10 ** rng.uniform(-1, 4, H)
    ns = [10 ** rng.uniform(-2, 2, sp["k"]) for sp in sps]          # arbitrary positive sapling state
    if it % 4 < 2:                                        # or the quasi-equilibrium state n_i = f_i C_i s N_i^T alpha_i
        ns = [rng.uniform(1, 50) * Nmat(sp, Psi).T @ sp["al"] for sp in sps]
    B = sum(sp["pi"].T @ n for sp, n in zip(sps, ns))
    q = a * hh * Psi / (1 + a * hh * B)
    M = np.zeros((H, H))                                  # M_hk = sum_i n_i^T Pi_ik N_i pi_ih
    for sp, n in zip(sps, ns):
        Nm = Nmat(sp, Psi)
        for k in range(H):
            M[:, k] += (n * sp["pi"][:, k]) @ Nm @ sp["pi"]
    assert (Psi @ M <= B * (1 + 1e-9)).all()              # key inequality: sum_h Psi_h M_hk <= B_k
    W = q[:, None] * M
    y = (1 + a * hh * B) / (a * hh); theta = a * hh * B / (1 + a * hh * B)
    assert (y @ W <= theta * y * (1 + 1e-9)).all()
    rho = np.abs(np.linalg.eigvals(W)).max()
    assert rho <= theta.max() * (1 + 1e-9) < 1
    worst = max(worst, rho)
    # J_nn = blockdiag(G_i^T) + sum_h q_h u_h v_h^T, u_h = (Pi_ih n_i), v_h = (pi_ih)
    K = sum(sp["k"] for sp in sps); J = np.zeros((K, K)); pos = 0
    for sp in sps:
        J[pos:pos + sp["k"], pos:pos + sp["k"]] = (sp["G0"] - np.diag(sp["pi"] @ Psi)).T; pos += sp["k"]
    U = np.vstack([sp["pi"] * n[:, None] for sp, n in zip(sps, ns)]); V = np.vstack([sp["pi"] for sp in sps])
    J += (U * q) @ V.T
    assert np.linalg.eigvals(J).real.max() < 0 and np.sign(np.linalg.det(J)) == (-1) ** K
print("general2_sapling: all checks passed; largest rho(W) =", round(worst, 6))
