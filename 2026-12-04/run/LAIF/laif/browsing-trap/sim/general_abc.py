"""Checks of Theorems A, B, C of GENERAL_proof.md on random stage graphs. Run: python general_abc.py"""
import numpy as np
from general_model import rand_species, Nmat, P, Lbar, L2

rng = np.random.default_rng(1)

# (a) gradient and Hessian of log P, convexity, monotonicity, invasion sign
for trial in range(300):
    H = int(rng.integers(1, 4)); k = int(rng.integers(1, 7))
    sp = rand_species(rng, k, H)
    Psi = rng.uniform(0, 2, H)
    p = P(sp, Psi)
    assert 0 < p <= 1 + 1e-12
    eps = 1e-4
    E = np.eye(H) * eps
    lp = lambda x: np.log(P(sp, x))
    grad = np.array([(lp(Psi + E[h]) - lp(Psi - E[h])) / (2 * eps) for h in range(H)])
    Lb = Lbar(sp, Psi)
    assert np.allclose(grad, -Lb, rtol=1e-5, atol=1e-7)
    assert (Lb >= -1e-12).all()                                   # log P decreasing
    hess = np.array([[(lp(Psi + E[h] + E[j]) - lp(Psi + E[h] - E[j]) - lp(Psi - E[h] + E[j]) + lp(Psi - E[h] - E[j]))
                      / (4 * eps * eps) for j in range(H)] for h in range(H)])
    cov = L2(sp, Psi) - np.outer(Lb, Lb)
    assert np.allclose(hess, cov, rtol=2e-3, atol=2e-5)
    assert np.linalg.eigvalsh(cov).min() > -1e-10                 # Hessian PSD: log P convex
    # midpoint log-convexity on a long segment
    Psi2 = rng.uniform(0, 5, H)
    assert lp((Psi + Psi2) / 2) <= (lp(Psi) + lp(Psi2)) / 2 + 1e-12
    # invasion: sign of the spectral bound of the rare-species system equals sign(s R P - 1)
    e, f, mC, s = rng.uniform(0.1, 1), rng.uniform(1, 60), rng.uniform(0.01, 1), rng.uniform(0.05, 1)
    G = sp["G0"] - np.diag(sp["pi"] @ Psi)
    M = np.zeros((k + 1, k + 1)); M[0, 0] = -mC; M[0, 1:] = e * sp["r"]; M[1:, 0] = f * s * sp["al"]; M[1:, 1:] = G.T
    R0 = s * e * f / mC * p
    if abs(R0 - 1) > 1e-6:
        assert np.sign(np.linalg.eigvals(M).real.max()) == np.sign(R0 - 1)

# (a) path check: P = E[exp(-<Psi,L>) ; escape], killing by m and escape r simulated on the browse-free chain
sp = rand_species(rng, 4, 2); Psi = np.array([0.7, 0.4])
G0 = sp["G0"]; k = 4; rate = -np.diag(G0); Qoff = G0 - np.diag(np.diag(G0)); mrate = rate - Qoff.sum(1) - sp["r"]
W = []; WL = []
for _ in range(40000):
    c = rng.choice(k, p=sp["al"]); L = np.zeros(2)
    while True:
        L += sp["pi"][c] * rng.exponential(1 / rate[c])
        u = rng.random() * rate[c]
        if u < sp["r"][c]:
            w = np.exp(-Psi @ L); W.append(w); WL.append(w * L); break
        if u < sp["r"][c] + mrate[c]:
            W.append(0.0); WL.append(np.zeros(2)); break
        c = rng.choice(k, p=Qoff[c] / Qoff[c].sum())
W = np.array(W); WL = np.array(WL)
assert abs(W.mean() - P(sp, Psi)) < 5 * W.std() / np.sqrt(len(W))
assert np.allclose(WL.mean(0) / W.mean(), Lbar(sp, Psi), rtol=0.05)

# (b) d log(R0_j/R0_i) = -<Lbar_j - Lbar_i, dPsi>, with no dependence on s
for trial in range(100):
    H = int(rng.integers(1, 4))
    si, sj = rand_species(rng, 4, H), rand_species(rng, 5, H)
    Psi = rng.uniform(0, 2, H); d = rng.normal(size=H) * 1e-5
    lr = lambda x: np.log(P(sj, x) / P(si, x))
    assert np.isclose(lr(Psi + d) - lr(Psi - d), -2 * (Lbar(sj, Psi) - Lbar(si, Psi)) @ d, rtol=1e-4, atol=1e-12)

# (b) two switches: with two entry stages the invasion ratio can change sign twice in Psi (H = 1)
P1 = lambda x: 0.8 / (1 + x)                      # one stage, growth 1, pi 1, then escape w.p. 0.8
P2 = lambda x: 0.9 / (1 + 10 * x) + 0.1           # entry 0.9 to a stage with pi 10, entry 0.1 to an unbrowsed stage
sg = [np.sign(P2(x) - P1(x)) for x in (0.0, 1.0, 20.0)]
assert sg == [1, -1, 1]

# (c) E P = P(mean)(1 + 1/2 tr(Cov E~[L L^T])) + O(third moment); Jensen; k-chain reduction
for trial in range(100):
    H = int(rng.integers(1, 4)); sp = rand_species(rng, 5, H); Pb = rng.uniform(0.5, 2, H)
    xi = rng.normal(size=(6, H)); xi -= xi.mean(0); xi /= np.abs(xi).max() * 2.5   # zero mean, |xi| < Pb
    Cov0 = xi.T @ xi / len(xi)
    errs = []
    for eps in (0.2, 0.1, 0.05):
        EP = np.mean([P(sp, Pb + eps * x) for x in xi])
        approx = P(sp, Pb) * (1 + 0.5 * eps ** 2 * np.trace(Cov0 @ L2(sp, Pb)))
        assert EP >= P(sp, Pb) - 1e-15                               # Jensen, P convex
        errs.append(abs(EP - approx) / P(sp, Pb))
    assert errs[2] < 5e-3 and errs[2] < max(errs[0] / 3.5, 1e-6), errs   # remainder shrinks like eps^3

for k in (1, 2, 5):                                                  # README Prop. 1: E~[L^2] = k(k+1)(mu a pi/O)^2
    g, m, w, D = 1.3, 0.2, 0.7, 0.9                                  # w = mu a pi
    G0 = -np.eye(k) * (g + m) + np.diag(np.full(k - 1, g), 1)
    sp = dict(k=k, G0=G0, r=np.r_[np.zeros(k - 1), g], pi=np.full((k, 1), w), al=np.eye(k)[0])
    O = g + m + w * D
    assert np.isclose(P(sp, np.array([D])), (g / O) ** k)
    assert np.isclose(L2(sp, np.array([D]))[0, 0], k * (k + 1) * (w / O) ** 2)
    assert np.isclose(Lbar(sp, np.array([D]))[0], k * w / O)

# (c) ODE run, h = 0: the canopy winner is the species with the larger R E[P], and it differs from the
# winner at constant browsing with the same mean
from scipy.integrate import solve_ivp
rng = np.random.default_rng(5)
while True:
    A, B = rand_species(rng, 3, 1), rand_species(rng, 3, 1)
    for s_ in (A, B): s_["G0"] = s_["G0"] * 3
    Pb = 0.8; lo, hi = np.array([0.0]), np.array([2 * Pb]); mid = np.array([Pb])
    gain = lambda s_: 0.5 * (P(s_, lo) + P(s_, hi)) / P(s_, mid)
    if gain(A) / gain(B) > 1.7:
        break
mC = 2e-3; e = 1.0
fB = 4 * mC / P(B, mid)                                             # R_B P_B(mean) = 4
fA = fB * P(B, mid) / P(A, mid) / np.sqrt(gain(A) / gain(B))        # A loses at constant, wins at variable browsing
RA, RB = fA / mC, fB / mC
assert RA * P(A, mid) < 0.8 * RB * P(B, mid) and RA * gain(A) * P(A, mid) > 1.25 * RB * gain(B) * P(B, mid)

def run(variable, T=25.0, tend=12000.0):
    def rhs(t, y):
        Psi = (hi if int(t // T) % 2 else lo) if variable else mid
        C = y[:2]; s = 1 - C.sum(); nA, nB = y[2:5], y[5:8]
        return np.r_[e * A["r"] @ nA - mC * C[0], e * B["r"] @ nB - mC * C[1],
                     fA * C[0] * s * A["al"] + (A["G0"] - np.diag(A["pi"] @ Psi)).T @ nA,
                     fB * C[1] * s * B["al"] + (B["G0"] - np.diag(B["pi"] @ Psi)).T @ nB]
    y = np.r_[0.2, 0.2, np.zeros(6)]
    sol = solve_ivp(rhs, (0, tend), y, method="LSODA", max_step=T / 2, rtol=1e-6, atol=1e-10)
    return sol.y[:2, -1]

Cc, Cv = run(False), run(True)
assert Cc[1] > 20 * Cc[0], Cc                                       # constant browsing: B takes the canopy
assert Cv[0] > 20 * Cv[1], Cv                                       # variable browsing, same mean: A takes it
print("general_abc: all checks passed; constant", Cc.round(4), "variable", Cv.round(4))
