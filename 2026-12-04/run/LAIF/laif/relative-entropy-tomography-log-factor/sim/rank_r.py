"""Rank-r relative-entropy tomography lower bound: pointwise chain and constants.
rho = (1/r) sum_k psi_k (independent Haar pure states), sigma diagonal with S = top r, C = rest,
delta = sigma(C), mu = tr rho P_C, lam = smallest non-zero eigenvalue of rho.
 (a) S(rho||sigma) >= delta and S >= kl(mu||delta) (two-outcome measurements; Ky Fan)
 (b) S(rho||sigma) >= mu log((lam - mu)/delta) + W H(w/W) for 0 <= w_i <= rho_ii on C (if lam > mu)
 (c) prior: P(lambda_min(Gram) < 1/32) <= net bound (computed below)."""
import math, numpy as np
from scipy.special import gammainc, gammaincc
from scipy.linalg import logm
rng = np.random.default_rng(9)
H = lambda q: -(q[q > 0]*np.log(q[q > 0])).sum()
def relent(rho, sig):
    ev, U = np.linalg.eigh(rho); ev = np.clip(ev, 0, None)
    return float(np.real((ev[ev > 1e-14]*np.log(ev[ev > 1e-14])).sum() - np.trace(rho @ logm(sig))))
cnt = 0
for t in range(3000):
    d = int(rng.integers(3, 9)); r = int(rng.integers(1, d))
    Wv = rng.normal(size=(d, r)) + 1j*rng.normal(size=(d, r)); Wv /= np.linalg.norm(Wv, axis=0)
    rho = Wv @ Wv.conj().T/r
    if t % 2:   # sigma close to rho, the relevant regime
        sraw = np.linalg.eigvalsh(rho)[::-1] + rng.uniform(1e-4, 1e-2, d)
        V = np.linalg.eigh(rho)[1][:, ::-1] @ np.linalg.qr(np.eye(d) + .05*rng.normal(size=(d, d)))[0]
    else:
        sraw = rng.dirichlet(rng.uniform(.2, 3, d)); V = np.linalg.qr(rng.normal(size=(d, d)) + 1j*rng.normal(size=(d, d)))[0]
    s = np.sort(sraw/sraw.sum())[::-1]; sig = V @ np.diag(s) @ V.conj().T
    R = V.conj().T @ rho @ V; D = relent(rho, sig); C = np.arange(r, d); delta = s[C].sum()
    mu = float(np.real(np.trace(R[np.ix_(C, C)]))); lam = np.linalg.eigvalsh(Wv.conj().T @ Wv).min()/r
    kl = mu*np.log(mu/delta) + (1-mu)*np.log((1-mu)/(1-delta)) if mu > 0 else (1-mu)*np.log((1-mu)/(1-delta))
    assert D >= delta - 1e-8 and D >= kl - 1e-8, (D, delta, kl)
    if lam > mu:
        rii = np.real(np.diag(R))[C]; w = rii*rng.uniform(0, 1, len(C)); Wt = w.sum()
        assert D >= mu*np.log((lam - mu)/delta) + Wt*H(w/Wt) - 1e-8, (D, mu, lam, delta); cnt += 1
print(f"(a) on 3000 instances, (b) on {cnt} with lam > mu")
# (c) P(Bad) <= (1+8 sqrt(2r))^{2r} P(Gamma(d) < d/4) + P(Gamma(dr) > 2dr) + r P(Gamma(d) > 2d)
def pbad(d, r):
    lognet = 2*r*math.log(1 + 8*math.sqrt(2*r))
    g = gammainc(d, d/4)
    v = lognet + (math.log(g) if g > 1e-280 else d*math.log(0.25*math.exp(0.75)))   # exact, Chernoff when it underflows
    return (math.exp(v) if v < 0 else 1.0) + gammaincc(d*r, 2*d*r) + r*gammaincc(d, 2*d)
for r in list(range(1, 65)) + [128, 256, 1024, 4096]:
    d0 = math.ceil(11*r*math.log(math.e*r))
    assert all(pbad(d, r) <= 0.05 for d in range(d0, d0 + 400)), r   # pbad decreases in d beyond d0
print("P(Bad) <= 0.05 whenever d >= 11 r log(e r) (r <= 64 and r in {128, 256, 1024, 4096}, d up to d0 + 400; Chernoff bound decreasing in d)")
# events: a = .5, b = 2, c = 2: P(Gamma(g(d-r)) < a g(d-r)) with g(d-r) >= 10, r P(Gamma(m) > 2m) with m >= d >= 11 r log(e r)
a, b, c = .5, 2., 2.
t1 = max(gammainc(m, a*m) for m in range(10, 3000))
t2 = max(r*gammaincc(math.ceil(11*r*math.log(math.e*r)), b*math.ceil(11*r*math.log(math.e*r))) for r in range(1, 3000))
tot = 0.05 + t1 + t2 + 1/c
assert tot < 2/3, tot
print("failure budget 0.05 + %.4f + %.2e + %.2f = %.4f < 2/3; constants: prefactor a(1-1/beta)/b = %.3f (beta = 2), inner a^2/(128 c) = 1/%d" % (t1, t2, 1/c, tot, a*.5/b, round(128*c/a**2)))
# for r > 64 the Chernoff exponent 2r log(1+8 sqrt(2r)) - 0.636 d is below -2r - 6 r log r at d = 11 r log(e r)
# Monte Carlo of the prior event for a few sizes
for d, r in ((60, 4), (200, 16)):
    lm = [np.linalg.eigvalsh((lambda Wv: Wv.conj().T @ Wv)((lambda Z: Z/np.linalg.norm(Z, axis=0))(rng.normal(size=(d, r)) + 1j*rng.normal(size=(d, r))))).min() for _ in range(300)]
    print(f"d={d} r={r}: min Gram eigenvalue over 300 draws {min(lm):.3f} (>= 1/32 required)")
