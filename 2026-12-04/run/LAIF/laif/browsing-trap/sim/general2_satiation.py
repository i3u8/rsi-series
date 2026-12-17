"""Section 8.3 of GENERAL_proof.md: monoculture, H = 1, general stage graphs. dPsi/dD = -1/(s Lbar D'(C)) along the
branch, so dPsi/dD > 0 at every linearly stable equilibrium of the full model (any time-scale ratio) and < 0 where
D'(C) > 0. Run: python general2_satiation.py   (imports general_stability, which reruns its own checks)"""
import numpy as np
from general_stability import instance, rhs, jac, reduced

rng = np.random.default_rng(23)
stable = saddle = 0
for _ in range(600):
    m, y, Psi = instance(rng, 1, 1, hscale=10 ** rng.uniform(-1, 2))
    eps = 10 ** rng.uniform(-3, 2)                         # canopy time scale: slow to fast
    S, PsiC, PsiD, Lb, *_ = reduced(m, y, Psi); C = y[0]; s = 1 - C
    Dprime = S[0, 0] / (m["mC"][0] * C * Lb[0, 0] * PsiD[0, 0])
    if abs(Dprime) < 1e-3 * m["D"][0]:
        continue
    pred = -1 / (s * Lb[0, 0] * Dprime)
    J = jac(lambda z: rhs(m, z, eps=eps), y)
    psi_of = lambda z: m["a"][0] * m["D"][0] / (1 + m["a"][0] * m["hh"][0] * (m["sps"][0]["pi"][:, 0] @ z[1:]))
    dD = 1e-6 * m["D"][0]
    dy = -np.linalg.solve(J, (rhs(m, y, eps=eps, D=m["D"] + dD) - rhs(m, y, eps=eps, D=m["D"] - dD)) / (2 * dD))
    grad = np.array([(psi_of(y + 1e-6 * e_) - psi_of(y - 1e-6 * e_)) / 2e-6 for e_ in np.eye(len(y))])
    num = grad @ dy + Psi[0] / m["D"][0]                   # total derivative: through the saplings plus the direct term
    if np.linalg.cond(J) < 1e7:
        assert np.isclose(num, pred, rtol=5e-3, atol=1e-7), (num, pred)
    ev = np.linalg.eigvals(J).real.max()
    if ev < -1e-9:
        assert Dprime < 0 and pred > 0; stable += 1        # stable => dPsi/dD > 0
    if Dprime > 0:
        assert ev > 0 and pred < 0; saddle += 1            # D'(C) > 0 => saddle and dPsi/dD < 0
assert stable > 100 and saddle > 10
print("general2_satiation: all checks passed; stable points", stable, "| saddle points", saddle)
