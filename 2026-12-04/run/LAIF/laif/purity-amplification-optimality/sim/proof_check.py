"""Exact checks of the ingredients of Theorem A (Theorem 3 of the README), all d, sampled sectors:
(1) alpha_nu(mu*) is nonincreasing and alpha_nu(s - m e_d) nondecreasing in each nu_i on I(s)
    (m=1 any s; m>=1 when s_1 - s_2 >= m);
(2) dim_{d-1}(nu) is log-supermodular on I(s);
(3) Phi_{nu+e_i}(x) <= Phi_nu(x) for 0 <= x <= 1 (normalised Schur), exact rationals."""
import qpa
import itertools, random
from fractions import Fraction
from cert_all import alpha_exact, branch, schur_poly
from qpa import overhang
from scan import partitions

def dim(nu):
    r = Fraction(1)
    for a in range(len(nu)):
        for b in range(a + 1, len(nu)): r *= Fraction(nu[a] - nu[b] + b - a, b - a)
    return r

def ev(nu, x):
    return sum(c * Fraction(1) * eval_mono(w, x) for w, c in schur_poly(nu).items())

def eval_mono(w, x):
    r = Fraction(1)
    for wi, xi in zip(w, x): r *= xi ** wi
    return r

random.seed(5)
for d in (3, 4, 5):
    for n in range(2, 10 if d < 5 else 8):
        for s in partitions(n, d):
            I = branch(s)
            for m in range(1, 4):
                if m > 1 and s[0] - s[1] < m: continue
                ms = overhang(s, m); md = tuple(s[i] - (m if i == d - 1 else 0) for i in range(d))
                if ms == md: continue
                for nu in I:
                    for i in range(d - 1):
                        up = tuple(nu[j] + (j == i) for j in range(d - 1))
                        if up in I:
                            assert alpha_exact(s, ms, up) <= alpha_exact(s, ms, nu)
                            assert alpha_exact(s, md, up) >= alpha_exact(s, md, nu)
            for a, b in itertools.combinations(I, 2):
                j = tuple(max(p, q) for p, q in zip(a, b)); k = tuple(min(p, q) for p, q in zip(a, b))
                assert dim(j) * dim(k) >= dim(a) * dim(b)
            for nu in random.sample(I, min(4, len(I))):
                x = [Fraction(random.randint(0, 7), 7) for _ in range(d - 1)]
                for i in range(d - 1):
                    up = tuple(nu[j] + (j == i) for j in range(d - 1))
                    if all(up[j] >= up[j + 1] for j in range(d - 2)):
                        assert ev(up, x) / dim(up) <= ev(nu, x) / dim(nu)
print("Theorem A ingredients ok")
