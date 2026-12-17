"""Rank-r version: checks of the pointwise inequalities and the constants.
rho = (1/r) sum_k psi_k (independent pure states), sigma with eigenvalues s in a random basis, S = top r, C = rest,
delta = sigma(C), mu = tr(rho P_C), Q_CC(X) = sum_{i,j in C} 2|X_ij|^2/(s_i+s_j) in sigma's eigenbasis.
 (i)   D(rho||sigma) >= delta                       (two-outcome measurement on supp rho, Ky Fan)
 (ii)  D >= (mu - delta)^2/delta >= mu/3
 (iii) D >= Q_CC(rho) - 2 mu + delta
 (iv)  Q_CC(rho) >= (1/r^2) sum_k Q_CC(psi_k)        (Schur product: cross terms are >= 0)
 (v)   phase lemma for r = 2 labelled blocks: joint moduli law = mixture of product Dirichlets (moments)
 (vi)  constants: f = P(Gamma(d-r) < a(d-r)) + P(Gamma(m) > b m) + 1/c < 1/3 for all d-r >= 1, m >= 2;
       c0 = sqrt(a^3/(28 b^2 c))."""
import itertools, math, numpy as np
from scipy.special import gammainc, gammaincc
rng = np.random.default_rng(3)
def bures_chi2(rho, s, V):          # sigma = V diag(s) V^dag
    R = V.conj().T @ rho @ V
    return (2*np.abs(R)**2/(s[:, None] + s[None, :])).sum() - 1, R
for trial in range(4000):
    d = int(rng.integers(2, 9)); r = int(rng.integers(1, d)); 
    W = rng.normal(size=(d, r)) + 1j*rng.normal(size=(d, r)); W /= np.linalg.norm(W, axis=0)
    rho = sum(np.outer(W[:, k], W[:, k].conj()) for k in range(r))/r
    s = np.sort(rng.dirichlet(rng.uniform(.2, 3, d)))[::-1]; V = np.linalg.qr(rng.normal(size=(d, d)) + 1j*rng.normal(size=(d, d)))[0]
    if trial % 2: V = np.linalg.eigh(rho)[1][:, ::-1] @ np.linalg.qr(np.eye(d) + .3*rng.normal(size=(d, d)))[0]  # near-aligned
    D, R = bures_chi2(rho, s, V); C = np.arange(r, d); delta = s[C].sum(); mu = np.real(np.trace(R)[()] - np.trace(R[:r, :r])).real
    QCC = lambda X: (2*np.abs(X[np.ix_(C, C)])**2/(s[C][:, None] + s[C][None, :])).sum()
    assert D >= delta - 1e-10, (D, delta)
    assert D >= (mu - delta)**2/delta - 1e-10 and D >= mu/3 - 1e-10
    assert D >= QCC(R) - 2*mu + delta - 1e-10
    Rk = [V.conj().T @ np.outer(W[:, k], W[:, k].conj()) @ V for k in range(r)]
    assert QCC(R) >= sum(QCC(X) for X in Rk)/r**2 - 1e-10
print("(i)-(iv) hold on 4000 random instances")
# (v) r = 2, d = 2, n_1 = 1, n_2 = 2: posterior ~ |<phi|w1 (x) w2^{(x)2}>|^2 with phi in C^2 (x) Sym^2(C^2)
F1 = [(1, 0), (0, 1)]; F2 = [(2, 0), (1, 1), (0, 2)]
co = lambda N, n: math.sqrt(math.factorial(n)/math.prod(math.factorial(x) for x in N))
phi = rng.normal(size=(2, 3)) + 1j*rng.normal(size=(2, 3)); phi /= np.linalg.norm(phi)
M = 800000
def sph(M): g = rng.normal(size=(M, 2)) + 1j*rng.normal(size=(M, 2)); return g/np.linalg.norm(g, axis=1)[:, None]
w1, w2 = sph(M), sph(M)
amp = sum(np.conj(phi[a, b])*co(N1, 1)*co(N2, 2)*np.prod(np.conj(w1)**np.array(N1), 1)*np.prod(np.conj(w2)**np.array(N2), 1)
          for a, N1 in enumerate(F1) for b, N2 in enumerate(F2))
wt = np.abs(amp)**2; wt /= wt.sum(); p1, p2 = np.abs(w1)**2, np.abs(w2)**2
def dm(alpha, e): A = sum(alpha); return math.prod(math.gamma(x+y)/math.gamma(x) for x, y in zip(alpha, e))*math.gamma(A)/math.gamma(A+sum(e))
for e1, e2 in [((1, 0), (1, 0)), ((1, 0), (0, 1)), ((2, 0), (1, 1)), ((0, 1), (2, 0)), ((1, 1), (0, 2))]:
    mc = (wt*np.prod(p1**np.array(e1), 1)*np.prod(p2**np.array(e2), 1)).sum()
    mix = sum(abs(phi[a, b])**2*dm([x+1 for x in N1], e1)*dm([x+1 for x in N2], e2) for a, N1 in enumerate(F1) for b, N2 in enumerate(F2))
    assert abs(mc - mix) < 4e-3*max(mix, 1e-2), (e1, e2, mc, mix)
print("(v) product phase lemma: joint moduli moments match the mixture of product Dirichlets")
# (vi) constants: success => delta <= eps, mu <= 2 eps, A <= 5 eps. G = {k : n_k <= beta n/r}, |G| >= r(1 - 1/beta);
# P(more than theta|G| of G fail an event) <= f/theta < 2/3. Then n > (c1 sqrt(r) (d-r)^1.5/eps - r d)/beta,
# c1 = sqrt((1-theta)(1-1/beta) a^3/(5 b^2 c)); m = n_k + d >= 2.
K = 3000
def T1(a, k0): k = np.arange(k0, K); return max(gammainc(k, a*k).max(), (a*math.exp(1-a))**K)
def T2(b): m = np.arange(2, 4*K); return max(gammaincc(m, b*m).max(), (b*math.exp(1-b))**(4*K))
B = [(b, T2(b)) for b in np.linspace(1.05, 6, 100)]
for k0 in (1, 10, 100):
    A = [(a, T1(a, k0)) for a in np.linspace(.02, .98, 97)]
    best = (0,)
    for th in np.linspace(.1, .9, 33):
        for be in (1.5, 2, 3, 4, 6):
            for a, t1 in A:
                for b, t2 in B:
                    if t1 + t2 >= 2*th/3 - 1e-6: continue
                    c = 1/(2*th/3 - t1 - t2 - 1e-9)
                    v = math.sqrt((1-th)*(1-1/be)*a**3/(5*b*b*c))/be
                    if v > best[0]: best = (v, th, be, a, b, c, (t1+t2+1/c)/th)
    assert best[6] < 2/3
    print("d-r >= %d: c1/beta = %.5f (beta/c1 = %.1f) theta=%.3f beta=%.1f a=%.3f b=%.3f c=%.3f, P(success) <= %.4f" % (k0, best[0], 1/best[0], *best[1:]))

# constants as printed in the statement, rounded in the safe direction (a down, b and c up)
def check(k0, th, be, a, b, c, bound):
    f = gammainc(np.arange(k0, K), a*np.arange(k0, K)).max() + T2(b) + 1/c
    v = be/math.sqrt((1-th)*(1-1/be)*a**3/(5*b*b*c))
    assert f/th < 2/3 and v < bound, (k0, f/th, v)
    print("d-r >= %d: P(success) <= %.6f, constant %.2f < %d" % (k0, f/th, v, bound))
check(1, .85, 1.5, .53, 2.35, 9.67, 285)
check(100, .675, 1.5, .82, 1.5, 4.52, 44)
