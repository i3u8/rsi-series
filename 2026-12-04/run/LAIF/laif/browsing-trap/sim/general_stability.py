"""Checks of Theorem D of GENERAL_proof.md: determinant identity of the full Jacobian, the necessary
condition for stable coexistence, the slow-canopy criterion, the monoculture fold, the composition shift.
Run: python general_stability.py"""
import numpy as np
from general_model import rand_species, Nmat, P, Lbar, bvec

def instance(rng, Nsp, H, hscale=1.0):
    """Random positive equilibrium, built backwards: choose (C, Psi), then e_i from s R_i P_i = 1 and D from Psi."""
    sps = [rand_species(rng, int(rng.integers(1, 5)), H) for _ in range(Nsp)]
    C = rng.dirichlet(np.ones(Nsp + 1))[:Nsp]; s = 1 - C.sum()
    Psi = rng.uniform(0.1, 2.0, H)
    f = rng.uniform(5, 80, Nsp); mC = rng.uniform(0.02, 1.0, Nsp)
    e = np.array([mC[i] / (f[i] * s * P(sps[i], Psi)) for i in range(Nsp)])
    n = [f[i] * C[i] * s * Nmat(sps[i], Psi).T @ sps[i]["al"] for i in range(Nsp)]
    a = rng.uniform(0.5, 2, H); hh = hscale * rng.uniform(0.0, 3.0, H) / s
    B = sum(sps[i]["pi"].T @ n[i] for i in range(Nsp))
    D = Psi * (1 + a * hh * B) / a
    return dict(sps=sps, f=f, mC=mC, e=e, a=a, hh=hh, D=D, Nsp=Nsp, H=H), np.r_[C, np.concatenate(n)], Psi

def rhs(m, y, eps=1.0, D=None):
    D = m["D"] if D is None else D
    Nsp = m["Nsp"]; C = y[:Nsp]; s = 1 - C.sum(); out = np.zeros_like(y); pos = Nsp; ns = []
    for sp in m["sps"]:
        ns.append(y[pos:pos + sp["k"]]); pos += sp["k"]
    B = sum(sp["pi"].T @ nn for sp, nn in zip(m["sps"], ns))
    Psi = m["a"] * D / (1 + m["a"] * m["hh"] * B)
    pos = Nsp
    for i, (sp, nn) in enumerate(zip(m["sps"], ns)):
        out[i] = eps * (m["e"][i] * sp["r"] @ nn - m["mC"][i] * C[i])
        out[pos:pos + sp["k"]] = m["f"][i] * C[i] * s * sp["al"] + (sp["G0"] - np.diag(sp["pi"] @ Psi)).T @ nn
        pos += sp["k"]
    return out

def jac(fun, y, d=1e-6):
    return np.array([(fun(y + d * e_) - fun(y - d * e_)) / (2 * d) for e_ in np.eye(len(y))]).T

def reduced(m, y, Psi):
    """S_ij = mC_i C_i (-1/s - <Lbar_i, dPsi/dC_j>) and dPsi/dC, dPsi/dD from the closed forms."""
    Nsp, H = m["Nsp"], m["H"]; C = y[:Nsp]; s = 1 - C.sum(); sps = m["sps"]; f, a, hh = m["f"], m["a"], m["hh"]
    b = np.array([bvec(sp, Psi) for sp in sps])                           # Nsp x H
    db = np.zeros((Nsp, H, H))                                            # d b_ih / d Psi_k
    for i, sp in enumerate(sps):
        Nm = Nmat(sp, Psi)
        for k in range(H):
            db[i, :, k] = -sp["al"] @ Nm @ np.diag(sp["pi"][:, k]) @ Nm @ sp["pi"]
    Bq = s * (f * C) @ b
    FPsi = np.diag(1 + a * hh * Bq) + (Psi * a * hh)[:, None] * s * np.einsum("i,ihk->hk", f * C, db)
    beta = s * f[:, None] * b - ((f * C) @ b)[None, :]                    # beta_jh = dB_h/dC_j at fixed Psi
    PsiC = -np.linalg.solve(FPsi, (Psi * a * hh)[:, None] * beta.T)       # H x Nsp
    PsiD = np.linalg.solve(FPsi, np.diag(a))
    Lb = np.array([Lbar(sp, Psi) for sp in sps])
    S = (m["mC"] * C)[:, None] * (-1 / s - Lb @ PsiC)
    return S, PsiC, PsiD, Lb, b, FPsi

rng = np.random.default_rng(7)

# 1. Schur identity det J = det J_nn det S for any number of species and herbivore groups
for _ in range(200):
    Nsp, H = int(rng.integers(1, 5)), int(rng.integers(1, 4))
    m, y, Psi = instance(rng, Nsp, H)
    assert np.abs(rhs(m, y)).max() < 1e-9
    J = jac(lambda z: rhs(m, z), y); Jnn = J[Nsp:, Nsp:]
    S, *_ = reduced(m, y, Psi)
    Sn = J[:Nsp, :Nsp] - J[:Nsp, Nsp:] @ np.linalg.solve(Jnn, J[Nsp:, :Nsp])   # Schur complement of the full Jacobian
    assert np.allclose(S, Sn, rtol=1e-6, atol=1e-7)
    if Nsp <= H + 1:
        assert np.isclose(np.linalg.det(J), np.linalg.det(Jnn) * np.linalg.det(S), rtol=1e-4, atol=1e-12)
    else:                                                                 # more than 1 + H species: S is singular
        assert np.linalg.svd(S, compute_uv=False)[H + 1] < 1e-10 * np.abs(S).max()
    if Nsp == H + 1:                                                      # product form of det S
        S, PsiC, _, Lb, _, _ = reduced(m, y, Psi); C = y[:Nsp]; s = 1 - C.sum()
        prod = np.prod(m["mC"] * C) * (-1) ** (H + 1) / s * np.linalg.det(np.c_[np.ones(Nsp), Lb]) \
            * np.linalg.det(np.r_[np.ones((1, Nsp)), PsiC])
        assert np.isclose(np.linalg.det(S), prod, rtol=1e-6, atol=1e-14)

# 2. H = 1: the sapling layer is stable for any number of species (kappa > 0), so sign det J = (-1)^K sign det S
for _ in range(300):
    Nsp = int(rng.integers(1, 5)); m, y, Psi = instance(rng, Nsp, 1, hscale=10 ** rng.uniform(-1, 2))
    J = jac(lambda z: rhs(m, z), y); Jnn = J[Nsp:, Nsp:]
    assert np.linalg.eigvals(Jnn).real.max() < 0
    assert np.sign(np.linalg.det(Jnn)) == (-1) ** len(Jnn)

# 3. H = 1, two species: closed form, necessary condition, instability when it fails, slow-canopy criterion
stats = dict(n=0, cond=0, stable=0, cond_tr_unstable=0, cond_unstable=0); slow_checked = shift_checked = 0
for _ in range(1500):
    m, y, Psi = instance(rng, 2, 1, hscale=10 ** rng.uniform(-1, 1.5))
    C = y[:2]; s = 1 - C.sum()
    S, PsiC, PsiD, Lb, b, FPsi = reduced(m, y, Psi)
    L1, L2 = Lb[:, 0]; fb = m["f"] * b[:, 0]
    closed = m["mC"].prod() * C.prod() * (-1 / s) * (L1 - L2) * (PsiC[0, 1] - PsiC[0, 0])
    assert np.isclose(np.linalg.det(S), closed, rtol=1e-8)
    cond = (L1 - L2) * (fb[0] - fb[1]) < 0                                # same sign as det S > 0
    assert cond == (np.linalg.det(S) > 0)
    J = jac(lambda z: rhs(m, z), y); ev = np.linalg.eigvals(J)
    stable = ev.real.max() < -1e-9
    stats["n"] += 1; stats["cond"] += cond; stats["stable"] += stable
    if stable:
        assert cond                                                       # necessary condition
    if not cond and abs(np.linalg.det(S)) > 1e-8:
        assert ((np.abs(ev.imag) < 1e-7) & (ev.real > 0)).any()           # a positive real eigenvalue
    if cond and not stable:
        stats["cond_unstable"] += 1; stats["cond_tr_unstable"] += np.trace(S) < 0
    # slow canopy: stable iff det S > 0 and tr S < 0
    evS = np.linalg.eigvals(S)
    if np.abs(evS.real).min() > 1e-3 * np.abs(evS).max() and np.abs(evS.real).min() > 1e-4:
        Je = jac(lambda z: rhs(m, z, eps=1e-5), y)
        assert (np.linalg.eigvals(Je).real.max() < 0) == (np.linalg.det(S) > 0 and np.trace(S) < 0); slow_checked += 1
    # composition shift along the coexistence branch: dC1/dD = Psi_D / (Psi_C2 - Psi_C1), dC1 + dC2 = 0, dPsi = 0
    dD = 1e-6
    dy = -np.linalg.solve(J, (rhs(m, y, D=m["D"] + dD) - rhs(m, y, D=m["D"] - dD)) / (2 * dD))
    pred = PsiD[0, 0] / (PsiC[0, 1] - PsiC[0, 0])
    if np.linalg.cond(J) < 1e6:                                           # finite differences are too noisy beyond that
        assert np.isclose(dy[0], pred, rtol=1e-3, atol=1e-9) and np.isclose(dy[0] + dy[1], 0, atol=1e-5 * (1 + abs(pred)))
        shift_checked += 1
    if cond:
        assert np.sign(pred) == -np.sign(L1 - L2)                         # more browsers: less of the more exposed species
assert slow_checked > 500 and shift_checked > 500 and stats["stable"] > 50 and stats["cond"] < stats["n"]

# 4. H = 1, one species: unstable where D'(C) > 0 on the branch, stable for a slow canopy where D'(C) < 0
mono = 0
for _ in range(400):
    m, y, Psi = instance(rng, 1, 1, hscale=10 ** rng.uniform(-1, 1.5))
    S, PsiC, PsiD, Lb, *_ = reduced(m, y, Psi); C = y[0]
    Dprime = S[0, 0] / (m["mC"][0] * C * Lb[0, 0] * PsiD[0, 0])           # D'(C) along the equilibrium branch
    sp = m["sps"][0]                                                      # numerical D'(C): rebuild the branch point at C + dC
    def Dbranch(Cc):
        s = 1 - Cc; p_target = m["mC"][0] / (m["e"][0] * m["f"][0] * s)
        lo, hi = 0.0, 50.0
        for _ in range(200):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if P(sp, np.array([mid])) > p_target else (lo, mid)
        x = np.array([lo]); Bq = s * m["f"][0] * Cc * bvec(sp, x)[0]
        return x[0] * (1 + m["a"][0] * m["hh"][0] * Bq) / m["a"][0]
    num = (Dbranch(C + 1e-5) - Dbranch(C - 1e-5)) / 2e-5
    assert np.isclose(Dprime, num, rtol=2e-3, atol=1e-6)
    ev = np.linalg.eigvals(jac(lambda z: rhs(m, z), y))
    if Dprime > 1e-6:
        assert ev.real.max() > 0; mono += 1
    if Dprime < -1e-4:
        assert np.linalg.eigvals(jac(lambda z: rhs(m, z, eps=1e-5), y)).real.max() < 0
assert mono > 5

# 5. H >= 2: search for an unstable sapling layer at fixed canopy (not covered by the proof for H = 1)
bad = 0
for _ in range(3000):
    Nsp, H = int(rng.integers(1, 4)), int(rng.integers(2, 4))
    m, y, Psi = instance(rng, Nsp, H, hscale=10 ** rng.uniform(0, 3))
    bad += np.linalg.eigvals(jac(lambda z: rhs(m, z), y)[Nsp:, Nsp:]).real.max() > 1e-9

print("general_stability: all checks passed;", stats, "| slow-canopy checks", slow_checked,
      "| unstable monoculture points", mono, "| unstable sapling layers for H>=2:", bad, "of 3000")
