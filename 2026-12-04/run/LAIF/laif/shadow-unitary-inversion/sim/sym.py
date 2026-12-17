"""Symmetry-reduced dual SDP for exact shadow inversion under a rank-1 projector (k = 1).

Same task and dual as sdp.py, written in the factor order (A | B): A = P, O_1..O_i carry U, B = I_1..I_i.
All dual variables can be taken invariant under U^{(x)A} (x) W^{(x)B}, U in U(d), W in U(1) x U(d-1)
(the constraints are covariant and Omega_b is invariant). An invariant X is PSD iff each compression
V^T X V to a space of joint highest-weight vectors HW(lambda, mu) is PSD (X = sum I (x) B_{lambda mu}).
Spanning set of invariants: P_sigma (A) (x) Q_{S,S',pi} (B), Q maps the B-positions S (index 0) to S' and
the other positions by the bijection pi (index in 1..d-1 kept).

Exact certificate: integer coefficients over q, integer HW bases, int64/Python-int products, exact LDL.
usage: sym.py d t [exact]
"""
import os
for v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "RAYON_NUM_THREADS"):
    os.environ[v] = "1"
import sys, itertools, math
from fractions import Fraction
import numpy as np
import scipy.sparse as ssp
import sympy as sp


def states(n, d):
    return list(itertools.product(range(d), repeat=n))


def invariants(nA, nB, d):
    """Symmetrized spanning set of invariant operators, as integer CSR matrices on (A|B)."""
    DA, DB = d ** nA, d ** nB
    sA, sB = states(nA, d), states(nB, d)
    idxB = {s: i for i, s in enumerate(sB)}
    idxA = {s: i for i, s in enumerate(sA)}
    Qs = []
    for m in range(nB + 1):
        for S in itertools.combinations(range(nB), m):
            for S2 in itertools.combinations(range(nB), m):
                rest, rest2 = [p for p in range(nB) if p not in S], [p for p in range(nB) if p not in S2]
                for pi in itertools.permutations(rest2):
                    rows, cols = [], []
                    for c, s in enumerate(sB):
                        if any(s[p] != 0 for p in S) or any(s[p] == 0 for p in rest):
                            continue
                        o = [0] * nB
                        for a, b in zip(rest, pi):
                            o[b] = s[a]
                        rows.append(idxB[tuple(o)]); cols.append(c)
                    Qs.append(ssp.csr_matrix((np.ones(len(rows), dtype=np.int64), (rows, cols)), shape=(DB, DB)))
    Ps = []
    for sig in itertools.permutations(range(nA)):
        rows = [idxA[tuple(s[sig.index(a)] for a in range(nA))] for s in sA]
        Ps.append(ssp.csr_matrix((np.ones(DA, dtype=np.int64), (rows, range(DA))), shape=(DA, DA)))
    out, seen = [], set()
    for P in Ps:
        for Q in Qs:
            E = ssp.kron(P, Q, format="csr")
            E = (E + E.T).tocsr()
            key = (tuple(E.indices), tuple(E.indptr), tuple(E.data))
            if key not in seen:
                seen.add(key); out.append(E)
    return out


def weyl_dim(lam):
    n = len(lam)
    num = den = 1
    for i in range(n):
        for j in range(i + 1, n):
            num *= lam[i] - lam[j] + j - i; den *= j - i
    return num // den


def hw_blocks(nA, nB, d):
    """Integer bases of the joint highest-weight spaces. Returns list of (V int array (D x m), dimA*dimB)."""
    N = nA + nB
    sts = states(N, d)
    idx = {s: i for i, s in enumerate(sts)}
    def wt(s):
        a = tuple(sum(1 for x in s[:nA] if x == c) for c in range(d))
        b = tuple(sum(1 for x in s[nA:] if x == c) for c in range(d))
        return a, b
    groups = {}
    for s in sts:
        groups.setdefault(wt(s), []).append(s)
    raises = [(a, range(nA)) for a in range(d - 1)] + [(a, range(nA, N)) for a in range(1, d - 1)]
    blocks, total = [], 0
    for (wa, wb), ss in groups.items():
        if any(wa[i] < wa[i + 1] for i in range(d - 1)) or any(wb[i] < wb[i + 1] for i in range(1, d - 1)):
            continue
        col = {s: j for j, s in enumerate(ss)}
        rowsd, R = {}, []
        for a, pos in raises:                 # E_{a,a+1}: replace one a+1 by a
            for s in ss:
                for p in pos:
                    if s[p] == a + 1:
                        o = list(s); o[p] = a; o = (a, tuple(o))
                        r = rowsd.setdefault(o, len(rowsd))
                        R.append((r, col[s]))
        M = sp.zeros(max(1, len(rowsd)), len(ss))
        for r, c in R:
            M[r, c] += 1
        ns = M.nullspace() if rowsd else [sp.eye(len(ss))[:, j] for j in range(len(ss))]
        if not ns:
            continue
        V = np.zeros((d ** N, len(ns)), dtype=np.int64)
        for j, v in enumerate(ns):
            l = sp.ilcm(1, 1, *[sp.fraction(x)[1] for x in v])
            for i, s in enumerate(ss):
                V[idx[s], j] = int(v[i] * l)
        dim = weyl_dim(wa) * weyl_dim(wb[1:])
        blocks.append((V, dim))
        total += dim * len(ns)
    assert total == d ** N, (total, d ** N)
    return blocks


def ptrace_A_last(E, nA, nB, d):
    """Trace out the last A factor of a sparse operator on (A|B)."""
    E = E.tocoo()
    DA, DB = d ** nA, d ** nB
    ra, rb = divmod(E.row, DB); ca, cb = divmod(E.col, DB)
    ra1, ra2 = divmod(ra, d); ca1, ca2 = divmod(ca, d)
    keep = ra2 == ca2
    D2 = (DA // d) * DB
    return ssp.csr_matrix((E.data[keep], (ra1[keep] * DB + rb[keep], ca1[keep] * DB + cb[keep])), shape=(D2, D2))


def omega_AB(d, t):
    """Omega_b * den = sum_sigma P_sigma (A) (x) B_sigma (B), exact integers, never formed densely.
    Twirl of X_j = |j><j|_P (x) |Phi><Phi|_{O,I}: C_tau[x,y] = <j,x|P_tau|j,y>, B = Gram^+ C."""
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import sdp
    n = t + 1
    perms = list(itertools.permutations(range(n)))
    Ps = [sdp.perm_op(sg, d) for sg in perms]
    G = sp.Matrix(len(perms), len(perms), lambda a, b: int(np.trace(Ps[a].T @ Ps[b])))
    Gi = G.pinv()
    den = int(sp.ilcm(1, 1, *[sp.fraction(x)[1] for x in Gi]))
    Gi = np.array([[int(v * den) for v in row] for row in Gi.tolist()], dtype=np.int64)
    DA = d ** n
    out = []
    for cls, w in ((range(1), d - 1), (range(1, d), 1)):
        C = [sum(P.reshape(d, DA // d, d, DA // d)[j, :, j, :] for j in cls) * w for P in Ps]
        terms = []
        for a in range(len(perms)):
            B = sum(Gi[a, b] * C[b] for b in range(len(perms)))
            assert np.abs(B).max() < 2 ** 40
            terms.append((ssp.csr_matrix(Ps[a]), B))
        out.append(terms)
    return out, den * 2 * (d - 1)


def om_apply(terms, V, d, t):
    """(Omega_b * den) @ V for V of shape (d^(2t+1), m), in the (A|B) order."""
    DA, DB = d ** (t + 1), d ** t
    V3 = V.reshape(DA, DB, -1)
    out = 0
    for P, B in terms:
        Y = np.einsum("xy,ayk->axk", B, V3).reshape(DA, -1)
        out = out + (P @ Y).reshape(DA * DB, -1)
    return out


def generators(nA, nB, d):
    """Integer Lie-algebra generators of U(d) on A and U(1) x U(d-1) on B (sparse, on (A|B))."""
    gens = []
    def single(a, b):
        return ssp.csr_matrix(([1], ([a], [b])), shape=(d, d), dtype=np.int64)
    I = ssp.identity(d, dtype=np.int64, format="csr")
    pairs = [(a, b, range(nA)) for a in range(d) for b in range(d)] + \
            [(a, b, range(nA, nA + nB)) for a in range(d) for b in range(d) if (a == 0) == (b == 0)]
    for a, b, pos in pairs:
        G = None
        for p in pos:
            T = ssp.identity(1, dtype=np.int64, format="csr")
            for q in range(nA + nB):
                T = ssp.kron(T, single(a, b) if q == p else I, format="csr")
            G = T if G is None else G + T
        if G is not None:
            gens.append(G)
    return gens


def assert_invariant(X, nA, nB, d):
    X = ssp.csr_matrix(X)
    for G in generators(nA, nB, d):
        C = (G @ X - X @ G)
        assert C.count_nonzero() == 0 or abs(C).max() == 0, "operator not invariant"


def compress(E, V):
    return V.T @ (E @ V) if ssp.issparse(E) else V.T @ E @ V


def build(d, t):
    """Levels i = 0..t: Z_i on (nA=i+1, nB=i). Constraint c_i (i=1..t) on (nA=i, nB=i)."""
    lev = {i: invariants(i + 1, i, d) for i in range(t + 1)}
    con = {i: hw_blocks(i, i, d) for i in range(1, t + 1)}
    top = hw_blocks(t + 1, t, d)
    return lev, con, top


def ortho(V):
    q, _ = np.linalg.qr(V.astype(float))
    return q


def solve(d, t):
    import cvxpy as cp
    lev, con, top = build(d, t)
    Om, den = omega_AB(d, t)
    x = {i: cp.Variable(len(lev[i])) for i in range(t + 1)}
    cons = []
    for V, _ in top:
        Q = ortho(V)
        Ms = [compress(E, Q) for E in lev[t]]
        Zb = sum(x[t][j] * Ms[j] for j in range(len(Ms)))
        for terms in Om:
            Ob = Q.T @ om_apply(terms, Q, d, t) / den
            cons.append(Zb - (Ob + Ob.T) / 2 >> 0)
    for i in range(t, 0, -1):
        Tr = [ptrace_A_last(E, i + 1, i, d) for E in lev[i]]
        Kr = [ssp.kron(E, ssp.identity(d, dtype=np.int64), format="csr") for E in lev[i - 1]]
        for V, _ in con[i]:
            Q = ortho(V)
            S = sum(x[i - 1][j] * compress(Kr[j], Q) for j in range(len(Kr))) - \
                sum(x[i][j] * compress(Tr[j], Q) for j in range(len(Tr)))
            cons.append((S + S.T) / 2 >> 0)
    obj = sum(x[0][j] * lev[0][j].diagonal().sum() for j in range(len(lev[0])))
    prob = cp.Problem(cp.Minimize(obj), cons)
    prob.solve(solver="CLARABEL")
    return prob.value, {i: x[i].value for i in x}, (lev, con, top, Om, den)


def ldl_pd(M):
    n = len(M)
    A = [[Fraction(int(v)) for v in row] for row in M]
    for i in range(n):
        if A[i][i] <= 0:
            return False
        for r in range(i + 1, n):
            f = A[r][i] / A[i][i]
            for c in range(i + 1, n):
                A[r][c] -= f * A[i][c]
    return True


def certify(d, t, xs, data, q=2 ** 24, eps=1e-5):
    """Integer coefficients x*q, identity shifts, exact PD of every compressed block. Returns bound."""
    lev, con, top, Om, den = data
    def op(i, xv):
        Z = sum(int(round(v * q)) * E for v, E in zip(xv, lev[i]))
        return Z.tocsr()
    def pd_blocks(X, blocks, mult=1):
        for V, _ in blocks:
            assert abs(X).max() * int(np.abs(V).sum(axis=0).max()) < 2 ** 62
            B = V.T.astype(object) @ np.array(X @ V, dtype=object)
            if not ldl_pd(B):
                return False
        return True
    I = lambda D: ssp.identity(D, dtype=np.int64, format="csr")
    Z = op(t, xs[t]) + int(eps * q) * I(d ** (2 * t + 1))
    gB = [G.toarray() for G in generators(0, t, d)]
    for terms in Om:                              # P_sigma commutes with U^{(x)A}; check B_sigma for W
        for _, B in terms:
            assert all((g @ B == B @ g).all() for g in gB), "Omega not W-invariant"
    assert_invariant(Z, t + 1, t, d)
    for terms in Om:
        for V, _ in top:
            assert abs(Z).max() * den * int(np.abs(V).sum(axis=0).max()) < 2 ** 62
            ZV = np.array(Z @ V, dtype=object) * den
            assert len(terms) * max(int(np.abs(B).max()) for _, B in terms) * d ** t * int(np.abs(V).max()) < 2 ** 62
            OV = np.array(om_apply(terms, V, d, t), dtype=object) * q
            assert ldl_pd(V.T.astype(object) @ (ZV - OV)), "top block not PD"
    for i in range(t, 0, -1):
        Tr = ptrace_A_last(Z, i + 1, i, d)
        Zp = op(i - 1, xs[i - 1])
        sh = eps
        while True:
            Zc = Zp + int(sh * q) * I(d ** (2 * i - 1))
            S = (ssp.kron(Zc, I(d)) - Tr).tocsr()
            if pd_blocks(S, con[i]):
                break
            sh *= 2
        assert_invariant(Zc, i, i - 1, d)
        Z = Zc
    return Fraction(int(Z.diagonal().sum()), q)


if __name__ == "__main__":
    d, t = int(sys.argv[1]), int(sys.argv[2])
    val, xs, data = solve(d, t)
    print(f"sym d={d} t={t}: dual optimum {val:.9f}  (#vars {sum(len(v) for v in xs.values())})", flush=True)
    if len(sys.argv) > 3:
        b = certify(d, t, xs, data)
        print(f"exact certified bound {b} = {float(b):.9f}")
        assert b < 1
