"""Checks for the annual light-competition model with intraspecific growth variation omega (log omega ~ N(0, sig^2)).
(a) The seed formula lam_i = F k_i E[omega^gam min(1/B(r_i omega^del), T^gam)] against a time-stepped
    individual-based PPA simulation.
(b) The growth bound |J(u + i eta)| <= T^gam E[omega^gam] exp(eta^2/(2 tau^2)) used in the uniform species bound.
(c) Diversity unbounded as sig -> 0: n strict-hierarchy species stay a stable equilibrium for small sig."""
import numpy as np
from scipy.optimize import fsolve
gam, dl, T, F = 2.0, 1.0, 1.0, 1.0
rng = np.random.default_rng(7)

def lam_formula(N, k, sig, M=4001):
    x = np.linspace(-8, 8, M); w = np.exp(-x**2/2); w /= w.sum(); om = np.exp(sig*x)
    a = (N[:, None]*k[:, None]*w[None, :]*om[None, :]**gam).ravel(); rho = (om[None, :]**dl/k[:, None]).ravel()
    o = np.argsort(-rho); cum = np.cumsum(a[o]); r = rho[o]
    out = []
    for kk in k:
        rv = om**dl/kk; B = np.interp(-rv, -r, np.concatenate([[0.0], cum[:-1]]), left=0.0, right=cum[-1])
        out.append(F*kk*np.sum(w*om**gam*np.minimum(1/np.maximum(B, 1e-300), T**gam)))
    return np.array(out)

def lam_ibm(N, k, sig, n=600000, steps=8000):
    sp = rng.choice(len(k), n, p=N/N.sum()); om = np.exp(sig*rng.standard_normal(n)); mass = N.sum()/n
    rho = om**dl/k[sp]; o = np.argsort(-rho); sp, om = sp[o], om[o]; crown1 = mass*k[sp]*om**gam   # crown at t = 1
    seeds = np.zeros(len(k)); alive = np.ones(n, bool)
    for t in np.linspace(T/steps, T, steps):
        cum = np.cumsum(np.where(alive, crown1*t**gam, 0.0)); over = alive & (cum > 1)
        np.add.at(seeds, sp[over], F*crown1[over]*t**gam/mass); alive &= ~over
    np.add.at(seeds, sp[alive], F*crown1[alive]*T**gam/mass)
    return seeds/np.bincount(sp, minlength=len(k))

# (a)
for trial in range(3):
    k = np.sort(rng.uniform(1, 8, 3)); N = rng.uniform(0.5, 3, 3); sig = rng.uniform(0.1, 0.5)
    lf, li = lam_formula(N, k, sig), lam_ibm(N, k, sig)
    print(f"(a) sig={sig:.2f} formula {np.round(lf, 4)} ibm {np.round(li, 4)}")
    assert np.max(np.abs(lf - li)/lf) < 0.015

# (b) J(u) = int q(x) E(x + u) dx with q(x) = p(x) e^{gam x/del}, here E = phi(B(e^s)) for a random community
for trial in range(3):
    sig = rng.uniform(0.1, 0.5); tau = dl*sig; k = np.sort(rng.uniform(1, 8, 4)); N = rng.uniform(0.5, 3, 4)
    x = np.linspace(-10*tau, 10*tau, 8001); h = x[1] - x[0]
    xx = np.linspace(-8, 8, 4001); ww = np.exp(-xx**2/2); ww /= ww.sum(); om = np.exp(sig*xx)
    a = (N[:, None]*k[:, None]*ww*om**gam).ravel(); logrho = (dl*np.log(om)[None, :] - np.log(k)[:, None]).ravel()
    o = np.argsort(-logrho); cum = np.cumsum(a[o]); lr = logrho[o]
    def E(s):
        B = np.interp(-s, -lr, np.concatenate([[0.0], cum[:-1]]), left=0.0, right=cum[-1])
        return np.minimum(1/np.maximum(B, 1e-300), T**gam)
    p = np.exp(-x**2/(2*tau**2))/np.sqrt(2*np.pi*tau**2)
    Jmax = T**gam*np.exp(gam**2*sig**2/2)          # T^gam E[omega^gam]
    for u in np.linspace(-2, 0, 5):
        for eta in [0.5*tau, tau, 2*tau]:
            z = u + 1j*eta                            # J(z) = int p(s - z) e^{gam (s - z)/del} E(s) ds
            s = x + u; pz = np.exp(-(s - z)**2/(2*tau**2))/np.sqrt(2*np.pi*tau**2)*np.exp(gam*(s - z)/dl)
            Jz = np.sum(pz*E(s))*h
            assert abs(Jz) <= Jmax*np.exp(eta**2/(2*tau**2))*(1 + 1e-6)
print("(b) growth bound holds on all test points")

# (c) strict hierarchy: n species coexisting; persistence and stability for small sig
def strict_eq(k):
    N = []; A = 0.0
    for j, kk in enumerate(k):
        if j == 0:   # top species: seeds F (log(N k T^gam) + 1) when N k T^gam > 1
            Nj = fsolve(lambda n: F*(np.log(n*kk*T**gam) + 1) - n, 3.0)[0]
        else:
            if F*kk <= A: return None
            Nj = fsolve(lambda n: F*np.log((A + n*kk)/A) - n, 5.0)[0]
        N.append(Nj); A += Nj*kk
    return np.array(N)
k = [1.2]                                          # each next species: k_j = 1.5 A_{j-1}/F
for _ in range(4):
    N_ = strict_eq(np.array(k)); k.append(1.5*np.dot(N_, k)/F)
k = np.array(k)
N0 = strict_eq(k); assert N0 is not None and np.all(N0 > 0)
for sig in [0.04, 0.02, 0.01]:
    Ns = fsolve(lambda n: lam_formula(np.abs(n), k, sig) - 1, N0, xtol=1e-12)
    Jm = np.zeros((5, 5)); S = lambda n: n*lam_formula(n, k, sig)
    for j in range(5):
        e = np.zeros(5); e[j] = 1e-6*Ns[j]; Jm[:, j] = (S(Ns + e) - S(Ns - e))/(2*e[j])
    rad = max(abs(np.linalg.eigvals(Jm)))
    print(f"(c) sig={sig}: N {np.round(Ns, 4)} (strict {np.round(N0, 4)}), spectral radius {rad:.4f}")
    assert np.all(Ns > 0) and rad < 1 and np.max(np.abs(lam_formula(Ns, k, sig) - 1)) < 1e-8
print("all checks passed")
