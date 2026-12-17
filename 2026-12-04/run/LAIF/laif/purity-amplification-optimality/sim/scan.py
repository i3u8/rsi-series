"""Scan: is overhang removal (k=1) the sector-wise argmax for every spectrum?
For each sector s |- n (<= d rows), each m, each kind, compare mu* with every admissible mu:
 (a) on random sorted spectra; (b) cone test: D(q) = num_{mu*} - num_mu with p_i = y_i+...+y_d,
     q = (p_2..p_d, p_1); all y-coefficients >= 0 proves D >= 0 on the sorted simplex."""
import qpa  # sets thread caps before numpy
import sys, itertools
import numpy as np
from qpa import coeffs, interlace_mu, overhang, schur, evalpoly

def partitions(n, d):
    def rec(n, maxp, k):
        if k == 0:
            if n == 0: yield ()
            return
        for a in range(min(n, maxp), -1, -1):
            for r in rec(n - a, a, k - 1): yield (a,) + r
    return list(rec(n, n, d))

def poly_mul(a, b):
    c = {}
    for ea, va in a.items():
        for eb, vb in b.items():
            e = tuple(x + y for x, y in zip(ea, eb)); c[e] = c.get(e, 0) + va * vb
    return c

def to_cone(c, d):
    """substitute q_j (GT coordinates) by linear forms in y; q = (p2..pd, p1), p_i = sum_{j>=i} y_j."""
    lin = []
    for j in range(d):
        i = j + 2 if j < d - 1 else 1  # q_{j+1} = p_i
        lin.append({tuple(1 if t == l else 0 for t in range(d)): 1.0 for l in range(i - 1, d)})
    out = {}
    for w, v in c.items():
        term = {tuple([0] * d): v}
        for j, e in enumerate(w):
            for _ in range(e): term = poly_mul(term, lin[j])
        for e, x in term.items(): out[e] = out.get(e, 0) + x
    return out

rng = np.random.default_rng(1)
def spectra(d, K=300):
    P = np.sort(rng.dirichlet(np.ones(d) * 0.5, size=K), axis=1)[:, ::-1]
    return P

def run(d, nmax, ms, kinds):
    bad = []
    for n in range(1, nmax + 1):
        for s in partitions(n, d):
            sch = schur(s)
            for m in ms:
                mus = interlace_mu(s, m); ms_ = overhang(s, m)
                assert ms_ in mus, (s, m, ms_)
                for kind in kinds:
                    cs = {mu: coeffs(s, mu, m, kind)[0] for mu in mus}
                    for mu in mus:
                        if mu == ms_: continue
                        D = {w: cs[ms_].get(w, 0) - cs[mu].get(w, 0) for w in set(cs[ms_]) | set(cs[mu])}
                        cone = to_cone(D, d)
                        neg = min(cone.values()) if cone else 0
                        gmin = min(evalpoly(D, list(p[1:]) + [p[0]]) / evalpoly(sch, list(p[1:]) + [p[0]]) for p in spectra(d))
                        if neg < -1e-9 or gmin < -1e-9:
                            bad.append((n, s, m, kind, ms_, mu, neg, gmin))
                            print("FLAG", n, s, m, kind, "mu*", ms_, "mu", mu, "cone min %.3g grid min %.3g" % (neg, gmin), flush=True)
        print("done d=%d n=%d" % (d, n), flush=True)
    return bad

if __name__ == "__main__":
    d, nmax = int(sys.argv[1]), int(sys.argv[2])
    ms = [int(x) for x in sys.argv[3].split(',')]
    run(d, nmax, ms, ['all', 'one'])
