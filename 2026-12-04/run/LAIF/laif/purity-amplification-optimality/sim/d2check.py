"""Independent check of qpa.coeffs for d=2 against sympy SU(2) Clebsch-Gordan coefficients."""
from sympy.physics.quantum.cg import CG
from sympy import Rational, S
import numpy as np
from qpa import coeffs, interlace_mu

def brute(s, mu, m, kind):
    # SU(2): irrep (a,b) -> spin (a-b)/2, weight (w1,w2) -> m_z=(w1-w2)/2; target coordinate 2 -> m_z of [m] = -m/2
    J = S(s[0]-s[1])/2; J1 = S(mu[0]-mu[1])/2; J2 = S(m)/2
    c = {}
    for k in range(int(2*J)+1):
        M = J - k
        w2 = (sum(s) - 2*M)/2; w = (int(sum(s) - w2), int(w2))
        tot = 0
        for r in range(m+1):  # [m] state with r copies of coordinate 2
            M2 = J2 - r; M1 = M - M2
            if abs(M1) > J1: continue
            o = (1 if r == m else 0) if kind == 'all' else Rational(r, m)
            tot += o * CG(J1, M1, J2, M2, J, M).doit()**2
        if tot != 0: c[w] = float(tot)
    return c

for s in [(4,1),(5,0),(3,3),(6,2)]:
    for m in (1,2,3):
        for mu in interlace_mu(s, m):
            for kind in ('all','one'):
                a,_ = coeffs(s, mu, m, kind); b = brute(s, mu, m, kind)
                assert set(a) == set(b) and all(abs(a[w]-b[w]) < 1e-10 for w in a), (s, mu, m, kind, a, b)
print("d=2 CG check ok")
