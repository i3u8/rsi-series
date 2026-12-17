"""One-site utility (symmetric output), m >= 2: certificates for overhang removal (k=1).
Tracing m-1 of the m symmetric outputs turns the channel with environment mu into a convex
combination of m=1 channels with environments s - e_i (recoupling weights w_i >= 0, sum 1,
independent of the spectrum). The weights are given in closed form (w_closed), checked against the GT construction
(qpa.coeffs, 'one'), and the difference of exact numerators is then checked on the ordered cone."""
import sys
from fractions import Fraction
import numpy as np
import qpa
from qpa import interlace_mu, overhang, coeffs
from scan import partitions
from cert_all import numerator, to_cone


def w_closed(s, mu, i):
    """Recoupling weight of kappa = s - e_i (source Lemma S2.1 / eq. S19, squared F-symbol):
    w_i = (1/m) prod_j (l_i - l^mu_j) / prod_{j!=i} (l_i - l_j), l_j = s_j - j, l^mu_j = mu_j - j.
    Sum_i w_i = 1 is the residue sum of prod(z-l^mu_j)/prod(z-l_j) (= sum_j (l_j - l^mu_j) / m)."""
    d = len(s); m = sum(s) - sum(mu)
    l = [s[j] - j for j in range(d)]; lm = [mu[j] - j for j in range(d)]
    num = Fraction(1, m)
    for j in range(d): num *= (l[i] - lm[j])
    for j in range(d):
        if j != i: num /= (l[i] - l[j])
    return num


def one_site_closed(s, mu, m):
    d = len(s)
    out = {}; ws = []
    for i in range(d):
        k = tuple(s[j] - (1 if j == i else 0) for j in range(d))
        w = w_closed(s, mu, i)
        if not all(k[j] >= k[j + 1] for j in range(d - 1)):
            assert w == 0, (s, mu, i, w)
            continue
        assert w >= 0
        ws.append(w)
        for e, v in numerator(s, k).items():
            out[e] = out.get(e, 0) + w * v
    assert sum(ws) == 1
    return out


def one_site_exact(s, mu, m):
    d = len(s)
    c, _ = coeffs(s, mu, m, 'one')
    kap = [tuple(s[j] - (1 if j == i else 0) for j in range(d)) for i in range(d)]
    kap = [k for k in kap if all(k[j] >= k[j + 1] for j in range(d - 1))]
    base = [numerator(s, k) for k in kap]
    keys = sorted(set(c) | set().union(*base))
    A = np.array([[float(b.get(e, 0)) for b in base] for e in keys])
    y = np.array([c.get(e, 0.0) for e in keys])
    w, *_ = np.linalg.lstsq(A, y, rcond=None)
    wq = [Fraction(x).limit_denominator(10**6) for x in w]
    assert sum(wq) == 1 and min(wq) >= 0, (s, mu, wq)
    res = np.abs(A @ np.array([float(x) for x in wq]) - y).max()
    assert res < 1e-10, (s, mu, res)
    out = {}
    for wi, b in zip(wq, base):
        for e, v in b.items():
            out[e] = out.get(e, 0) + wi * v
    return out, wq


def check_closed_vs_gt(cases):
    """closed-form weights reproduce the independent GT one-site numerators (float, 1e-10)."""
    for s, m in cases:
        for mu in interlace_mu(s, m):
            Nc = one_site_closed(s, mu, m); Ng, _ = coeffs(s, mu, m, 'one')
            for e in set(Nc) | set(Ng):
                assert abs(float(Nc.get(e, 0)) - Ng.get(e, 0.0)) < 1e-10, (s, mu, e)


if __name__ == "__main__":
    check_closed_vs_gt([((3, 3, 0), 2), ((4, 2, 1), 3), ((5, 1, 0), 4), ((2, 2, 2), 3), ((4, 3, 1, 0), 2), ((3, 2, 2, 1), 3), ((6, 3, 1), 4)])
    print("closed-form weights match GT construction")
    d, nmax, ms = int(sys.argv[1]), int(sys.argv[2]), [int(x) for x in sys.argv[3].split(',')]
    for n in range(1, nmax + 1):
        for m in ms:
            tot = bad = 0
            for s in partitions(n, d):
                ms_ = overhang(s, m)
                Ns = one_site_closed(s, ms_, m)
                for mu in interlace_mu(s, m):
                    if mu == ms_: continue
                    Nm = one_site_closed(s, mu, m)
                    C = to_cone({e: Ns.get(e, 0) - Nm.get(e, 0) for e in set(Ns) | set(Nm)}, d)
                    tot += 1
                    if C and min(C.values()) < 0:
                        bad += 1; print("  NEGCOEF", s, mu, m, float(min(C.values())), flush=True)
            print(f"one-site d={d} n={n} m={m}: pairs={tot} nonneg-certified={tot-bad}", flush=True)
