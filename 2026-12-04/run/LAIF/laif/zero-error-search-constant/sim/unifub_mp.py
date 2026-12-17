"""independent high-precision check of Theorem 8 at arbitrary N (non-squares too): the construction of unifub_exact.py in mpmath (60 digits),
exact integer blocks (Lagrange in Fractions), g solved from the 7 block entries, then the ORIGINAL program constraints of
findall2.py: pre C_t = g Sp, post g Sm - d e2 = C_{t+1}, d >= 0, blocks PSD, J C >= 0. Reports min relative margins,
max equality residual, exact-ish cost and the claimed bound.  usage: advp_mp.py design.json dinf N1 N2 ..."""
import os, sys, json
import numpy as np, mpmath as mp
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import findall2 as F, unifub_conds as conds
mp.mp.dps = 60; DBG = False
F.blocks_poly(1024)
XS = list(range(12, 18))
def lag(vals, x): return sum(Fr(int(round(v))) * np.prod([Fr(x - xm, xi - xm) for xm in XS if xm != xi]) for xi, v in zip(XS, vals))
def exact_blocks(N):
    out = []
    for arr in F._POLY:
        sh = arr.shape[1:]; B = np.empty(sh, object)
        for idx in np.ndindex(*sh): B[idx] = lag([a[idx] for a in arr], N)
        out.append(B)
    return out
M = lambda q: mp.mpf(q.numerator) / q.denominator
def run(A, N, ntail=8):
    AF = dict(A); AF["ITE"] = M(Fr(A["ite"])); te = 1 / AF["ITE"]
    for k in "uvh": AF[k] = [mp.mpf(x) for x in A[k]]
    AF["r"] = mp.mpf(A["r"]); dinf = mp.mpf(A["dinf"])
    s = 1 / mp.sqrt(N); s2 = s * s; NN = mp.mpf(N)
    blk = exact_blocks(N); Sp, Sm = F.sums(N)
    Sp = [[mp.mpf(int(v)) for v in r] for r in Sp]; Sm = [[mp.mpf(int(v)) for v in r] for r in Sm]
    J = mp.matrix([[(NN - 2) * (NN - 3) / 2, 2 * (NN - 2), 1], [-(NN - 3), NN - 4, 1], [1, -2, 1]])
    kap = [2 * s2 * s2 / (1 - s2), 2 * s2, (1 - 3 * s2) / (1 - s2)]
    CfromW = lambda W: mp.lu_solve(J, mp.matrix([W[e] / kap[e] for e in range(3)]))
    idx = [(0, 0, 0), (0, 0, 1), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 1), (2, 0, 0)]
    Mg = mp.matrix([[M(blk[b][q][i][j]) for q in range(7)] for b, i, j in idx])
    T = int(mp.ceil(te / s)); r = AF["r"]; rho = 1 - r * s
    def Wt(t):
        if t == 0: return [mp.mpf(1), mp.mpf(0), mp.mpf(0)], mp.mpf(1)
        return conds.W(AF, t * s, s)
    C = CfromW(Wt(0)[0]); WT, mT = Wt(T)
    minpsd = mp.inf; maxres = 0; mind = mp.inf; minlam = mp.inf; where = None
    for t in range(T + ntail):
        Wp, mp_ = (Wt(t) if t <= T else ([w * rho ** (t - T) for w in WT], mT * rho ** (t - T)))
        Wn, mn = (Wt(t + 1) if t < T else ([w * rho ** (t + 1 - T) for w in WT], mT * rho ** (t + 1 - T)))
        if t == 0: g = mp.matrix([mp.mpf(1) / N] * 7)
        else:
            d = mp_ - mn; b0 = (Wp[0] - Wn[0] - kap[0] * d) / (4 * s); b1 = (Wn[2] + kap[2] * d - Wp[2]) / (4 * s)
            wh = [(Wp[e] + Wn[e] + kap[e] * d) / 2 for e in range(3)]
            dl = dinf if t >= T else dinf + (1 - dinf) * (mp.mpf(1) / t) * (1 + mp.mpf(1) / t) / 2
            c1 = (1 + dl) * (1 - 3 * s2) * b1 * b1 / wh[2]; a1 = (wh[2] - s2 * c1 / (1 - 3 * s2)) / (1 - 3 * s2)
            R = wh[1] - c1 - s2 * a1; a0 = (R - 2 * s2 * wh[0] / (1 - 2 * s2)) / ((1 - 2 * s2) / 2 - 2 * s2 * s2 / (1 - 2 * s2)); c0 = wh[0] - s2 * a0
            fa = NN * (NN - 1) ** 2 / 4; fb = NN - 1
            g = mp.lu_solve(Mg, mp.matrix([fa * s2 * a0, fa * s * b0, fa * c0, fb * s2 * a1, fb * s * b1, fb * c1, 0]))
        X = Mg * g
        for (a, b_, c) in [(X[0], X[1], X[2]), (X[3], X[4], X[5])]:
            if t == 0 or (t == 1 and a is X[3]):   # rank-one faces: check determinant ~ 0 and diag >= 0
                assert a >= -mp.mpf(10) ** -40 * abs(c) and c >= -mp.mpf(10) ** -40, ("face", t)
                rel = (a * c - b_ * b_) / (a * c) if a * c != 0 else 0
                assert rel > -mp.mpf(10) ** -35, ("face det", t, rel)
            else:
                rel = min(a, c) / max(a, c) if max(a, c) > 0 else -1; rd = (a * c - b_ * b_) / (a * c)
                if t <= 3 and DBG: print("  t=%d blk=%d a=%.4g c=%.4g reldet=%.4g" % (t, 0 if a is X[0] else 1, a, c, rd))
                if rd < minpsd: minpsd, where = rd, t
                assert a > 0 and c > 0 and rd > 0, ("block not PSD", N, t, a, c, rd)
        assert abs(X[6]) < mp.mpf(10) ** -40 * (1 + abs(X[0]))
        pre = [sum(g[q] * Sp[q][j] for q in range(7)) for j in range(3)]
        maxres = max(maxres, max(abs(pre[j] - C[j]) for j in range(3)))
        post = [sum(g[q] * Sm[q][j] for q in range(7)) for j in range(3)]
        Cn = CfromW(Wn); dd = post[2] - Cn[2]
        maxres = max(maxres, abs(post[0] - Cn[0]), abs(post[1] - Cn[1]), abs(dd - (mp_ - mn)) if t > 0 else abs(dd))
        if t > 0: mind = min(mind, dd / mp_)
        lam = J * Cn; minlam = min(minlam, min(lam[e] * kap[e] for e in range(3)) / mn) if t > 0 else minlam
        C = Cn
    cost = sum(Wt(t)[1] for t in range(T)) + mT / (r * s)
    U = mp.pi / 4 * (1 + 1 / mp.sqrt(2)); bound = mp.mpf("0.783229") * U * mp.sqrt(N) + mp.mpf("1.000001")
    print("N=%d T=%d: PSD ok (min rel margin %.3g at t=%s), max eq residual %.1e, min d/m %.3g, min w/m post %.3g; cost %.6f ratio %.5f, bound %.6f, slack %.4f"
          % (N, T, minpsd, where, maxres, mind, minlam, cost, cost / (U * mp.sqrt(N)), bound, bound - cost), flush=True)
    assert maxres < mp.mpf(10) ** -30 and mind > 0 and minlam > 0 and cost <= bound
    return cost
if __name__ == "__main__":
    A = json.load(open(sys.argv[1])); A["dinf"] = float(sys.argv[2]); A["ite"] = A.get("ite", 1 / A["te"])
    for N in map(int, sys.argv[3:]): run(A, N)
