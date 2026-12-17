"""Pure-state tomography in relative entropy: lower bound with the log factor.
Loss for pure psi with weights p in sigma's eigenbasis: L = S(psi||sigma) = sum_i p_i log(1/s_i).
Chain (k = argmax s, delta = 1 - s_k, B = rest):
 (1) L >= log(1/sum p_i s_i) >= log(1/(1-delta)) >= delta            (Jensen)
 (2) L >= sum_B p_i log(1/s_i) >= W log(1/delta) + W H(w/W) for any 0 <= w_i <= p_i on B, W = sum w (Gibbs)
 (3) H(w/W) >= log(W^2/sum w^2)                                       (Renyi-2 <= Shannon)
 Coupling p_i >= E_i/T: with A = sum_B E, Q = sum_B E^2, success L <= eps gives (A/T) log(A^2/(Q eps)) <= eps.
 Events: A >= a(d-1), T <= b(n+d), Q <= 2c(d-1) (Markov, E Q = 2(d-1)); then
 n + d >= (a/b) ((d-1)/eps) log(a^2 (d-1)/(2 c eps)) whenever the log is positive."""
import math, numpy as np
from scipy.special import gammainc, gammaincc
rng = np.random.default_rng(5)
H = lambda q: -(q[q > 0]*np.log(q[q > 0])).sum()
for _ in range(20000):
    d = int(rng.integers(2, 12)); p = rng.dirichlet(rng.uniform(.2, 3, d)); s = rng.dirichlet(rng.uniform(.2, 3, d))
    L = (p*np.log(1/s)).sum(); k = s.argmax(); de = 1 - s[k]; B = np.arange(d) != k
    assert L >= np.log(1/(p*s).sum()) - 1e-12 >= np.log(1/(1-de)) - 2e-12 and np.log(1/(1-de)) >= de - 1e-12
    w = p[B]*rng.uniform(0, 1, B.sum()); W = w.sum()
    assert L >= (p[B]*np.log(1/s[B])).sum() - 1e-12 >= W*np.log(1/de) + W*H(w/W) - 1e-9
    assert H(w/W) >= np.log(W**2/(w**2).sum()) - 1e-12
print("chain (1)-(3) ok on 20000 random instances")
# constants: P(Gamma(k) < a k) + P(Gamma(m) > b m) + 1/c < 2/3 for all k = d-1 >= 1, m = n+d >= 2
K = 3000
def T1(a): k = np.arange(1, K); return max(gammainc(k, a*k).max(), (a*math.exp(1-a))**K)
def T2(b): m = np.arange(2, 4*K); return max(gammaincc(m, b*m).max(), (b*math.exp(1-b))**(4*K))
best = (0,)
for a in np.linspace(.05, .9, 86):
    t1 = T1(a)
    for b in np.linspace(1.05, 4, 119):
        t2 = T2(b)
        if t1 + t2 >= 2/3 - 1e-6: continue
        c = 1/(2/3 - t1 - t2 - 1e-9)
        if a/b > best[0]: best = (a/b, a, b, c, t1 + t2 + 1/c, 2*c/a**2)
print("prefactor a/b = %.4f (1/%.2f), a=%.3f b=%.3f c=%.3f, failure %.4f, inner constant 2c/a^2 = %.2f" % (best[0], 1/best[0], *best[1:]))
a, b, c = 0.5, 2.1, 9.0   # rounded statement constants: a down, b and c up
f = T1(a) + T2(b) + 1/c; assert f < 2/3, f
print("statement constants a=%.2f b=%.2f c=%.1f: failure %.4f; n + d >= ((d-1)/(%.2f eps)) log((d-1)/(%.0f eps))" % (a, b, c, f, b/a, 2*c/a**2))
# Monte Carlo: Dirichlet posterior N = (n,0,...,0), best sigma of the form (1-delta, delta/(d-1), ...): success rate at the bound
for d, eps in ((10, .02), (50, .01), (200, .005)):
    n = int(((d-1)/(b/a*eps))*math.log((d-1)/(2*c/a**2*eps)) - d)
    if n < 1: continue
    P = rng.dirichlet([n+1] + [1]*(d-1), size=3000); succ = 0
    for de in np.geomspace(eps/100, eps, 15):
        s = np.full(d, de/(d-1)); s[0] = 1 - de
        succ = max(succ, np.mean((P*np.log(1/s)).sum(1) <= eps))
    print(f"d={d} eps={eps} n={n}: best success over delta grid {succ:.3f}"); assert succ < 2/3
