"""Section 8.2 of GENERAL_proof.md: two species, one stage each (k = 1), H = 1. Normalized linearization, its
quartic, the equal-rate Routh-Hurwitz determinant, the sufficient condition, and a Hopf example with numbers.
Run: python general2_hopf.py"""
import numpy as np
from numpy.polynomial import polynomial as Pl

def build(gam, mu, phi, theta, w1, rho):
    """Full model (k = 1 per species) with the given normalized parameters at the equilibrium; returns rhs, y."""
    gam, mu, phi, rho = map(np.asarray, (gam, mu, phi, rho)); w = np.array([w1, 1 - w1])
    s = 1 / (1 + rho.sum()); C = rho * s; Psi = 1.0
    pi = phi * gam / Psi; r = gam * (1 - phi)             # no background death: escape rate = gam - Psi pi
    f = w * 7.0 * gam / (pi * C); n = f * C * s / gam; B = pi @ n
    a = 1.0; h = theta / ((1 - theta) * a * B); D = Psi * (1 + a * h * B) / a
    e = mu * gam / (f * s * r)
    def rhs(y):
        Cc, nn = y[:2], y[2:]; ss = 1 - Cc.sum(); P = a * D / (1 + a * h * pi @ nn)
        return np.r_[e * r * nn - mu * Cc, f * Cc * ss - (gam - Psi * pi + P * pi) * nn]
    y = np.r_[C, n]
    assert np.abs(rhs(y)).max() < 1e-10
    return rhs, y

def jac(fun, y):
    """Complex-step Jacobian (the right-hand side is rational, so this is exact to rounding)."""
    return np.array([fun(y + 1e-30j * e_).imag / 1e-30 for e_ in np.eye(len(y))]).T

def quartic(gam, mu, phi, theta, w1, rho):
    """Coefficients (ascending) of t1 t2 + t1 M22 + t2 M11 + det M, M_ij = rho_j - theta phi_i w_j z_j."""
    w = [w1, 1 - w1]
    z = [np.array([1, 1 / mu[i]]) for i in range(2)]
    t = [Pl.polysub(Pl.polymul(z[i], [1, 1 / gam[i]]), [1]) for i in range(2)]
    Mij = lambda i, j: Pl.polysub([rho[j]], theta * phi[i] * w[j] * z[j])
    p = Pl.polymul(t[0], t[1])
    p = Pl.polyadd(p, Pl.polymul(t[0], Mij(1, 1))); p = Pl.polyadd(p, Pl.polymul(t[1], Mij(0, 0)))
    return Pl.polyadd(p, Pl.polysub(Pl.polymul(Mij(0, 0), Mij(1, 1)), Pl.polymul(Mij(0, 1), Mij(1, 0))))

def H3(x, A, d, psi):
    """Routh-Hurwitz determinant / x for equal rates, gamma = 1, x = gamma/mu."""
    return (A * A * x * (x + 1) * (psi * x + 1) - (1 - psi) * A * d * x ** 3 - d * d * x ** 3
            + A * (x + 1) ** 2 * (psi * x + 1) * ((1 + psi) * x + 2) + d * x * (psi * x * x - 1) * ((1 + psi) * x + 2))

rng = np.random.default_rng(5)
# 1. the quartic is the characteristic polynomial of the full Jacobian (unequal rates)
for _ in range(300):
    gam, mu = rng.uniform(0.3, 3, 2), 10 ** rng.uniform(-1.5, 1, 2)
    phi, theta, w1, rho = rng.uniform(0.05, 0.95, 2), rng.uniform(0.05, 0.95), rng.uniform(0.05, 0.95), rng.uniform(0.1, 3, 2)
    rhs, y = build(gam, mu, phi, theta, w1, rho)
    ev = np.sort_complex(np.linalg.eigvals(jac(rhs, y))); rt = np.sort_complex(Pl.polyroots(quartic(gam, mu, phi, theta, w1, rho)))
    assert np.allclose(ev, rt, rtol=1e-4, atol=1e-5)

# 2. equal rates: coefficients, Routh-Hurwitz, sufficient condition d <= psi A, fast-canopy instability for A < 0
suff = hopf = fast = half = 0
for _ in range(20000):
    x = 10 ** rng.uniform(-2, 2); mu = 1 / x
    phi, theta, w1, rho = rng.uniform(0.01, 0.99, 2), rng.uniform(0.01, 0.999), rng.uniform(0.01, 0.99), 10 ** rng.uniform(-2.5, 1.5, 2)
    w = np.array([w1, 1 - w1]); R = rho.sum(); pb = theta * (w @ phi); psi = 1 - pb
    A = R - pb; d = theta * (phi[0] - phi[1]) * (rho[0] * w[1] - rho[1] * w[0])
    co = quartic([1, 1], [mu, mu], phi, theta, w1, rho)
    mine = [d, (x + 1) * A + d * x, (x + 1) * (psi * x + 1) + x * A, x * ((1 + psi) * x + 2), x * x]
    assert np.allclose(co, mine, rtol=1e-9, atol=1e-12)
    re = Pl.polyroots(co).real.max()
    if d > 0 and A + d > 0:                               # det S > 0 and tr S < 0: stable for a slow canopy
        rh = (x + 1) * A + d * x > 0 and H3(x, A, d, psi) > 0
        if abs(re) > 1e-9:
            assert (re < 0) == rh
        if A > 0 and d <= psi * A:
            assert re < 0; suff += 1                      # Proposition 8.2(b)
        if R >= 1:
            assert d < psi * R and re < 0; half += 1      # Proposition 8.2(a): canopy covers at least half
        if A < 0 and x < -A / (A + d):
            assert re > 0; fast += 1                      # Proposition 8.2(c)
        hopf += (re > 1e-9 and A > 0)
assert suff > 500 and half > 500 and fast > 10 and hopf > 0, (suff, half, fast, hopf)

# 2b. the positive expansion used in the proof of Proposition 8.2(a): H3 at A = u + psi, d = psi (1 + u)
for _ in range(2000):
    x, u, p = 10 ** rng.uniform(-2, 2), 10 ** rng.uniform(-2, 2), rng.uniform(0, 1)
    ex = (x**4*u*p*(1+p)**2 + x**4*2*p*p*(1+p) + x**3*u*(1+p)*(p*p+3*p+1) + x**3*p*(1+p)*(4*p+1) + x*x*u*u*(1+p)
          + x*x*u*2*(p*p+4*p+2) + x*x*p*(p+3)*(2*p+1) + x*u*u + x*u*(3*p+5) + x*p*(4*p+3) + 2*u + 2*p)
    assert np.isclose(H3(x, u + p, p * (1 + u), p), ex, rtol=1e-9)

# 3. the example of the text: A > 0, det S > 0, tr S < 0, a complex pair crosses for intermediate gamma/mu (full model)
phi, theta, w1, rho = np.array([0.99, 0.11]), 0.84, 0.14, np.array([0.19, 0.018])
w = np.array([w1, 1 - w1]); pb = theta * (w @ phi); A = rho.sum() - pb; d = theta * (phi[0] - phi[1]) * (rho[0] * w[1] - rho[1] * w[0])
assert d > 0 and A > 0 and d > (1 - pb) * A and rho.sum() < 1
tops = {}
for x, sign in [(0.01, -1), (0.3, 1), (100, -1)]:         # stable for fast and for slow canopy, unstable in between
    rhs, y = build([1, 1], [1 / x, 1 / x], phi, theta, w1, rho)
    ev = np.linalg.eigvals(jac(rhs, y)); tops[x] = ev[np.argmax(ev.real)]
    assert np.sign(tops[x].real) == sign and np.sign(H3(x, A, d, 1 - pb)) == -sign
assert abs(tops[0.3].imag) > 0.01
print("general2_hopf: all checks passed; example A=%.5f d=%.5f psi=%.5f, top eigenvalue at gamma/mu=0.3: %.5f%+.5fi; "
      "sufficient-condition cases %d, half-cover cases %d, Hopf-unstable with A>0: %d" % (A, d, 1 - pb, tops[0.3].real, abs(tops[0.3].imag), suff, half, hopf))
