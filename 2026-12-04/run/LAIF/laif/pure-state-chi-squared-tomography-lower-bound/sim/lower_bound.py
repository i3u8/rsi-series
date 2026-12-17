"""Pure-state Bures chi^2 tomography lower bound: checks of the two non-trivial steps.
(1) Phase lemma: for a rank-one outcome phi in Sym^n(C^d), the posterior law of p = (|w_i|^2) (Haar prior, density
    ~ |<phi|w^{(x)n}>|^2) is the mixture sum_N |c_N|^2 Dir(N+1), c_N = <N|phi> in the Fock basis. Checked on moments.
(2) Constants: P(Gamma(k) < a k) + P(Gamma(m) > b m) + 1/c < 2/3 for all k >= 1, m >= k+2, and gamma = a^1.5/(b sqrt c)."""
import itertools, math, numpy as np
from scipy.special import gammainc, gammaincc
rng = np.random.default_rng(7)
# (1) d = 3, n = 3: Fock states |N>, <N|w^{(x)n}> = sqrt(n!/prod N_i!) prod conj(w_i)^{N_i}
d, n = 3, 3
Ns = [N for N in itertools.product(range(n+1), repeat=d) if sum(N) == n]
coef = lambda N: math.sqrt(math.factorial(n)/np.prod([math.factorial(x) for x in N]))
phi = rng.normal(size=len(Ns)) + 1j*rng.normal(size=len(Ns)); phi /= np.linalg.norm(phi)
M = 600000; g = rng.normal(size=(M, d)) + 1j*rng.normal(size=(M, d)); w = g/np.linalg.norm(g, axis=1)[:, None]
amp = sum(np.conj(c)*coef(N)*np.prod(np.conj(w)**np.array(N), axis=1) for c, N in zip(phi, Ns))
wt = np.abs(amp)**2; wt /= wt.sum(); p = np.abs(w)**2
def dir_moment(alpha, e):   # E prod p_i^{e_i} under Dirichlet(alpha)
    A = sum(alpha); return math.prod(math.gamma(a+x)/math.gamma(a) for a, x in zip(alpha, e))*math.gamma(A)/math.gamma(A+sum(e))
for e in [(1,0,0), (2,0,0), (1,1,0), (2,1,0), (1,1,1), (3,0,1)]:
    mc = (wt*np.prod(p**np.array(e), axis=1)).sum()
    mix = sum(abs(c)**2*dir_moment([x+1 for x in N], e) for c, N in zip(phi, Ns))
    assert abs(mc - mix) < 3e-3*max(mix, 1e-2), (e, mc, mix)
print("phase lemma: posterior moments of p match the Dirichlet mixture")
# (2) constants: worst case over k >= k0, m >= k0 + 2 on a grid up to K, Chernoff (x e^{1-x})^K bounds the rest
K = 3000
def T1(a, k0): k = np.arange(k0, K); return max(gammainc(k, a*k).max(), (a*math.exp(1-a))**K)
def T2(b, k0): m = np.arange(k0+2, 4*K); return max(gammaincc(m, b*m).max(), (b*math.exp(1-b))**(4*K))
for k0 in (1, 9, 99):
    A = [(a, T1(a, k0)) for a in np.linspace(.02, .99, 98)]; B = [(b, T2(b, k0)) for b in np.linspace(1.02, 4, 150)]
    best = max(((a**1.5/(b*math.sqrt(c)), a, b, c, t1+t2+1/c) for a, t1 in A for b, t2 in B
                for c in [1/(2/3 - t1 - t2 - 1e-9)] if t1 + t2 < 2/3 - 1e-6), key=lambda t: t[0])
    assert best[4] < 2/3
    print("d >= %d: gamma = %.4f (1/gamma = %.2f) at a=%.3f b=%.3f c=%.3f, failure sum %.4f" % (k0+1, best[0], 1/best[0], *best[1:]))
