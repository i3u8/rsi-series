"""Fit/verify a closed product formula for the branching scalars alpha_nu(s, mu, m)."""
import qpa
import itertools, math
from qpa import alpha, interlace_mu

def ff(x, r, step):  # step=-1 falling, +1 rising
    out = 1
    for t in range(r): out *= (x + step * t)
    return out

def cand(s, mu, nu, m, sn, sd):
    d = len(s)
    l = [s[i] - (i + 1) for i in range(d)]
    k = [nu[i] - (i + 1) for i in range(d - 1)]
    mm = [s[i] - mu[i] for i in range(d)]
    val = math.factorial(m) / math.prod(math.factorial(x) for x in mm)
    for i in range(d):
        if mm[i] == 0: continue
        for j in range(d - 1): val *= ff(l[i] - k[j], mm[i], sn)
        for j in range(d):
            if j != i: val /= ff(l[i] - l[j] - 1, mm[i], sd)
    return val

cases = [((4, 2, 0), 2), ((5, 2, 1), 2), ((5, 3, 0), 3), ((6, 2, 1), 3), ((4, 3, 1, 0), 2), ((3, 3, 0), 2)]
for sn, sd in itertools.product([-1, 1], [-1, 1]):
    err = 0
    for s, m in cases:
        for mu in interlace_mu(s, m):
            for nu, v in alpha(s, mu, m).items():
                ok = all(s[i] >= nu[i] >= s[i + 1] for i in range(len(s) - 1))
                c = cand(s, mu, nu, m, sn, sd) if ok else 0.0
                err = max(err, abs(c - v))
    print(sn, sd, err)
