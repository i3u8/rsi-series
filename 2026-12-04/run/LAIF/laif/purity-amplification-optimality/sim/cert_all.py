"""Exact certificates (integer arithmetic) that overhang removal (k=1) is sector-wise optimal
for the all-site utility (m=1: also the one-site utility), for every spectrum with p_1 = max.

Sector numerator for environment mu (GT convention, target = coordinate d, q_d = p_1):
  N_mu(q) = sum_nu alpha_nu(s,mu) q_d^{|s|-|nu|} s_nu(q_1..q_{d-1}),
  alpha_nu = multinom(m; m_1..m_d) prod_{i: m_i>0} prod_{j<d} (l_i-k_j)_{m_i} / prod_{j!=i} (l_i-l_j-1)_{m_i}
  (falling factorials, l_i = s_i - i, k_j = nu_j - j, m_i = s_i - mu_i), checked against the
  GT construction in qpa.py (alpha_fit.py).
Certificate: D = N_{mu*} - N_mu after q_d = z_0+q_1, q_i = z_i + q_{i+1} (i<d-1), q_{d-1} = z_{d-1}
has only nonnegative coefficients; s_nu symmetric => covers every q with q_d >= max(q')."""
import sys, math, itertools
from fractions import Fraction
from qpa import interlace_mu, overhang, patterns
from scan import partitions


def ff(x, r):
    out = 1
    for t in range(r): out *= (x - t)
    return out


def alpha_exact(s, mu, nu):
    d = len(s); m = sum(s) - sum(mu)
    l = [s[i] - (i + 1) for i in range(d)]
    k = [nu[j] - (j + 1) for j in range(d - 1)]
    mm = [s[i] - mu[i] for i in range(d)]
    num = Fraction(math.factorial(m), math.prod(math.factorial(x) for x in mm))
    for i in range(d):
        if mm[i] == 0: continue
        for j in range(d - 1): num *= ff(l[i] - k[j], mm[i])
        for j in range(d):
            if j != i: num /= ff(l[i] - l[j] - 1, mm[i])
    return num


def branch(s):
    d = len(s)
    return [nu for nu in itertools.product(*[range(s[i + 1], s[i] + 1) for i in range(d - 1)])]


SCH = {}
def schur_poly(nu):
    """dict exponent(len d-1) -> int"""
    if nu not in SCH:
        c = {}
        if len(nu) == 0:
            c[()] = 1
        else:
            for p in patterns(tuple(nu)):
                s_ = [sum(r) for r in p]
                w = tuple(s_[0] if k == 0 else s_[k] - s_[k - 1] for k in range(len(p)))
                c[w] = c.get(w, 0) + 1
        SCH[nu] = c
    return SCH[nu]


def numerator(s, mu):
    d = len(s); n = sum(s)
    out = {}
    for nu in branch(s):
        a = alpha_exact(s, mu, nu)
        if a == 0: continue
        for w, c in schur_poly(nu).items():
            e = w + (n - sum(nu),)
            out[e] = out.get(e, 0) + a * c
    return out


def shift(P, a, b, zi):
    """substitute x_a -> z_zi + x_b; exponent tuples carry x_0..x_{d-1} then z_0..z_{d-1}."""
    out = {}
    for e, c in P.items():
        ea = e[a]
        for t in range(ea + 1):
            f = list(e); f[a] = 0; f[b] += ea - t; f[zi] += t
            f = tuple(f); out[f] = out.get(f, 0) + c * math.comb(ea, t)
    return out


def to_cone(D, d):
    P = {tuple(e) + (0,) * d: c for e, c in D.items() if c != 0}
    P = shift(P, d - 1, 0, d + 0)            # q_d = z_0 + q_1
    for i in range(0, d - 2):               # q_{i+1} = z_{i+1} + q_{i+2}
        P = shift(P, i, i + 1, d + i + 1)
    # q_{d-1} -> z_{d-1}
    out = {}
    for e, c in P.items():
        f = list(e); f[d + d - 1] += f[d - 2]; f[d - 2] = 0
        out[tuple(f[d:])] = out.get(tuple(f[d:]), 0) + c
    return {e: c for e, c in out.items() if c != 0}


def certify(d, n, m, verbose=False):
    res = []
    for s in partitions(n, d):
        mus = interlace_mu(s, m); ms_ = overhang(s, m)
        Nst = numerator(s, ms_)
        for mu in mus:
            if mu == ms_: continue
            Nmu = numerator(s, mu)
            D = {e: Nst.get(e, 0) - Nmu.get(e, 0) for e in set(Nst) | set(Nmu)}
            C = to_cone(D, d)
            neg = [c for c in C.values() if c < 0]
            res.append((s, mu, len(neg), min(C.values()) if C else 0))
    return res


if __name__ == "__main__":
    # self-test: alpha_exact equals the GT construction on a few sectors
    from qpa import alpha
    for s, m in [((4, 2, 0), 2), ((5, 2, 1), 3), ((4, 3, 1, 0), 2)]:
        for mu in interlace_mu(s, m):
            for nu, v in alpha(s, mu, m).items():
                if all(s[i] >= nu[i] >= s[i + 1] for i in range(len(s) - 1)):
                    assert abs(float(alpha_exact(s, mu, nu)) - v) < 1e-12
    # cone map self-tests (d=3): q_3 - q_1 = z_0 >= 0, q_1 - q_3 = -z_0, q_1 - q_2 = z_1
    assert to_cone({(0, 0, 1): 1, (1, 0, 0): -1}, 3) == {(1, 0, 0): 1}
    assert to_cone({(1, 0, 0): 1, (0, 0, 1): -1}, 3) == {(1, 0, 0): -1}
    assert to_cone({(1, 0, 0): 1, (0, 1, 0): -1}, 3) == {(0, 1, 0): 1}
    # non-vacuity: every D is nonzero, and the reversed comparison fails (negative coefficients)
    for s, m in [((4, 2, 0), 1), ((3, 3, 1), 2), ((5, 1, 0), 3)]:
        Ns = numerator(s, overhang(s, m))
        for mu in interlace_mu(s, m):
            if mu == overhang(s, m): continue
            Nm = numerator(s, mu)
            Rv = {e: Nm.get(e, 0) - Ns.get(e, 0) for e in set(Ns) | set(Nm)}
            C = to_cone(Rv, 3)
            assert C and min(C.values()) < 0
            # equal at the maximally mixed point (all channels are unital up to normalization)
            assert sum(Ns.values()) * 1 == sum(Nm.values())
    d, nmax, ms = int(sys.argv[1]), int(sys.argv[2]), [int(x) for x in sys.argv[3].split(',')]
    for n in range(1, nmax + 1):
        for m in ms:
            r = certify(d, n, m)
            bad = [x for x in r if x[2] > 0]
            print(f"d={d} n={n} m={m}: pairs={len(r)} nonneg-certified={len(r)-len(bad)}", flush=True)
            for x in bad: print("  NEGCOEF", x, flush=True)
