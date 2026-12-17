"""R2: pure-state tomography in divergences of the form g(Z), Z = sum_i p_i s_i^{-b} (weights p of psi in sigma's eigenbasis).
 (1) formulas: sandwiched Renyi alpha > 1 = (1/b) log Z with b = 1 - 1/alpha; D_max = log Z (b = 1); Petz alpha in (1,2]
     = (1/(alpha-1)) log Z with b = alpha - 1; standard (geometric-mean) chi^2 = Z^2 - 1 (b = 1/2); Petz chi^2 = Z - 1 (b = 1).
 (2) chain: Z >= (1-delta)^{-b} >= 1 + b delta; Z - 1 >= K/(2 delta^b) when delta^b <= 1/2, K = (sum_B w^q)^{1+b},
     q = 1/(1+b), any 0 <= w <= p on B; and sum x^q >= (sum x)^{2-q}/(sum x^2)^{1-q}.
 (3) hedge upper bound: sigma = (1-delta) phi + delta (I - phi)/(d-1) gives Z <= (1-delta)^{-b} + g (d-1)^b delta^{-b},
     g = 1 - |<phi|psi>|^2."""
import numpy as np, math
from scipy.linalg import fractional_matrix_power as fmp
rng = np.random.default_rng(11)
def mpow(M, x):
    ev, U = np.linalg.eigh(M); return (U*np.clip(ev, 1e-300, None)**x) @ U.conj().T
for _ in range(400):
    d = int(rng.integers(2, 7)); v = rng.normal(size=d) + 1j*rng.normal(size=d); v /= np.linalg.norm(v); psi = np.outer(v, v.conj())
    s = rng.dirichlet(rng.uniform(.3, 3, d)); U = np.linalg.qr(rng.normal(size=(d, d)) + 1j*rng.normal(size=(d, d)))[0]
    sig = U @ np.diag(s) @ U.conj().T; p = np.abs(U.conj().T @ v)**2
    Z = lambda b: (p*s**(-b)).sum()
    for al in (1.3, 2.0, 5.0):
        b = 1 - 1/al; X = mpow(sig, (1-al)/(2*al)) @ psi @ mpow(sig, (1-al)/(2*al))
        sand = np.log(np.real(np.trace(mpow(X, al))))/(al - 1); assert abs(sand - np.log(Z(b))/b) < 1e-7
    for al in (1.5, 2.0):
        petz = np.log(np.real(np.trace(psi @ mpow(sig, 1 - al))))/(al - 1); assert abs(petz - np.log(Z(al - 1))/(al - 1)) < 1e-7
    dmax = np.log(np.real(v.conj() @ np.linalg.solve(sig, v))); assert abs(dmax - np.log(Z(1))) < 1e-7
    R = U.conj().T @ psi @ U; T = R - np.diag(s)
    std = (np.abs(T)**2/np.sqrt(np.outer(s, s))).sum(); assert abs(std - (Z(.5)**2 - 1)) < 1e-7
print("(1) divergence formulas for pure states match matrix computations")
for _ in range(20000):
    d = int(rng.integers(2, 12)); p = rng.dirichlet(rng.uniform(.2, 3, d)); s = rng.dirichlet(rng.uniform(.2, 3, d)); b = rng.uniform(.05, 1)
    k = s.argmax(); de = 1 - s[k]; B = np.arange(d) != k; Zb = (p*s**(-b)).sum(); q = 1/(1+b)
    assert Zb >= (1-de)**(-b) - 1e-12 and (1-de)**(-b) >= 1 + b*de - 1e-12
    w = p[B]*rng.uniform(0, 1, B.sum()); K = ((w**q).sum())**(1+b)
    if de**b <= .5: assert Zb - 1 >= K/(2*de**b) - 1e-9
    x = rng.exponential(size=d); assert (x**q).sum() >= x.sum()**(2-q)/((x**2).sum())**(1-q) - 1e-12
print("(2) chain ok on 20000 random instances")
for _ in range(5000):
    d = int(rng.integers(2, 12)); b = rng.uniform(.05, 1); de = rng.uniform(1e-4, .5)
    v = rng.normal(size=d) + 1j*rng.normal(size=d); v /= np.linalg.norm(v); phi = np.zeros(d); phi[0] = 1
    s = np.full(d, de/(d-1)); s[0] = 1 - de; p = np.abs(v)**2; g = 1 - p[0]   # sigma eigenbasis: e_0 = phi, rest arbitrary
    assert (p*s**(-b)).sum() <= (1-de)**(-b) + g*(d-1)**b*de**(-b) + 1e-12
print("(3) hedge bound ok")
# (4) Z - 1 >= K (delta^{-b} - 1) without conditions, and delta <= delta0 = 1 - (1+eta)^{-1/b} when Z <= 1 + eta
for _ in range(20000):
    d = int(rng.integers(2, 12)); p = rng.dirichlet(rng.uniform(.2, 3, d)); s = rng.dirichlet(rng.uniform(.2, 3, d)); b = rng.uniform(.05, 1)
    k = s.argmax(); de = 1 - s[k]; B = np.arange(d) != k; Zb = (p*s**(-b)).sum(); q = 1/(1+b)
    w = p[B]*rng.uniform(0, 1, B.sum()); K = ((w**q).sum())**(1+b)
    assert Zb - 1 >= K*(de**(-b) - 1) - 1e-9 and de <= 1 - Zb**(-1/b) + 1e-12
print("(4) unconditional chain ok")
# (5) theorem constants: events A >= a(d-1), T <= beta(n+d), Q <= 2c(d-1) with a = .5, beta = 2.1, c = 9 (failure .5826 incl. n+d = 2, pure.py)
# give sum_B E^q >= a^{2-q} (2c)^{q-1} (d-1), hence K >= a^{1+2b} (2c)^{-b} (d-1)^{1+b} / T.
a, beta, c = .5, 2.1, 9.
def lower(d, b, eta):
    d0 = 1 - (1 + eta)**(-1/b); return a**(1+2*b)*(2*c)**(-b)/beta*(d-1)**(1+b)*(d0**(-b) - 1)/eta
def upper(d, b, eta):   # covariant measurement, E g = (d-1)/(n+d), Markov, hedge with delta1 = 1 - (1+eta/2)^{-1/b}
    d1 = 1 - (1 + eta/2)**(-1/b); return 6*(d-1)**(1+b)/(eta*d1**b)
worst = 0
for b in np.linspace(.02, 1, 50):
    for eta in np.geomspace(1e-8, 1, 60):
        d0 = 1 - (1 + eta)**(-1/b)
        if d0**b > .5: continue
        for d in (2, 10, 1000):
            worst = max(worst, upper(d, b, eta)/lower(d, b, eta))
assert worst < 7300, worst
print("(5) upper/lower ratio <= %.0f whenever delta0^b <= 1/2 (b in [.02,1], eta in [1e-8,1])" % worst)
for name, b, eta in (("D_max", 1, math.exp(.01) - 1), ("sandwiched alpha=2", .5, math.exp(.005) - 1), ("standard chi^2", .5, math.sqrt(1.01) - 1), ("Petz chi^2", 1, .01)):
    print(f"{name}, eps=0.01, d=100: lower n+d >= {lower(100, b, eta):.3g}, upper n+d = {upper(100, b, eta):.3g}")
