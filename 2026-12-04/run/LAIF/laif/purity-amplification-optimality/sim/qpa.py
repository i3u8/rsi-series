"""Sector-wise QPA utilities for k=1 (principal eigenstate), all-site and one-site.

Orthonormal Gelfand-Tsetlin bases of gl(d) irreps (mixed highest weights allowed).
Target eigenvector is coordinate d (GT convention), carrying the largest eigenvalue.
For input irrep s (sigma), environment mu, output [m]: the covariant channel is
Tr_mu of the CG isometry W_s -> W_mu (x) W_[m]; numerator = Tr[Pi_s (q^wt (x) q^wt O)],
O = |d^m><d^m| (all-site) or diag(r_d/m) (one-site, symmetric output).
c[w] collects the coefficient of the monomial q^w.
"""
import os
for v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "RAYON_NUM_THREADS"):
    os.environ[v] = "1"
import itertools
from functools import lru_cache
import numpy as np
import scipy.sparse as sp


@lru_cache(None)
def patterns(top):
    top = tuple(top)
    if len(top) == 1:
        return [(top,)]
    out = []
    rng = [range(top[i + 1], top[i] + 1) for i in range(len(top) - 1)]
    for row in itertools.product(*rng):
        for p in patterns(tuple(row)):
            out.append(p + (top,))
    return out


def weight(p):
    s = [sum(r) for r in p]
    return tuple(s[0] if k == 0 else s[k] - s[k - 1] for k in range(len(p)))


@lru_cache(None)
def rep(top):
    """Orthonormal GT basis: returns (patterns, weights, raise[k], lower[k]) for k=0..d-2."""
    P = patterns(tuple(top))
    idx = {p: i for i, p in enumerate(P)}
    d = len(top)
    N = len(P)
    R, L = [], []
    for k in range(1, d):  # E_{k,k+1}, rows of length k (1-based)
        Rk = np.zeros((N, N)); Lk = np.zeros((N, N))
        for p, a in idx.items():
            lk = [p[k - 1][i] - i for i in range(k)]
            lk1 = [p[k][i] - i for i in range(k + 1)]
            lkm = [p[k - 2][i] - i for i in range(k - 1)] if k >= 2 else []
            for i in range(k):
                num = -np.prod([lk[i] - x for x in lk1]) * np.prod([lk[i] - x + 1 for x in lkm])
                den = np.prod([(lk[i] - lk[j]) * (lk[i] - lk[j] + 1) for j in range(k) if j != i])
                q = list(map(list, p)); q[k - 1][i] += 1; q = tuple(map(tuple, q))
                if q in idx and num / den > 0:
                    Rk[idx[q], a] = np.sqrt(num / den)
                num = -np.prod([lk[i] - x - 1 for x in lk1]) * np.prod([lk[i] - x for x in lkm])
                den = np.prod([(lk[i] - lk[j]) * (lk[i] - lk[j] - 1) for j in range(k) if j != i])
                q = list(map(list, p)); q[k - 1][i] -= 1; q = tuple(map(tuple, q))
                if q in idx and num / den > 0:
                    Lk[idx[q], a] = np.sqrt(num / den)
        R.append(Rk); L.append(Lk)
    W = [weight(p) for p in P]
    return P, W, R, L


def check_rep(top):
    P, W, R, L = rep(tuple(top))
    d = len(top)
    for k in range(d - 1):
        assert np.allclose(L[k], R[k].T)
        H = np.diag([w[k] - w[k + 1] for w in W])
        assert np.allclose(R[k] @ L[k] - L[k] @ R[k], H)
    # Weyl dimension formula
    num = np.prod([top[i] - top[j] + j - i for i in range(d) for j in range(i + 1, d)])
    den = np.prod([j - i for i in range(d) for j in range(i + 1, d)])
    assert len(P) == round(num / den)


def interlace_mu(s, m):
    """Environment irreps mu with s in mu (x) [m]: s_1>=mu_1>=s_2>=...>=s_d>=mu_d, |s|-|mu|=m."""
    d = len(s)
    out = []
    rng = [range(s[i + 1], s[i] + 1) for i in range(d - 1)]
    for head in itertools.product(*rng):
        last = sum(s) - m - sum(head)
        if last <= s[-1]:
            out.append(tuple(head) + (last,))
    return out


def overhang(s, m):
    """Definition 2 of the source with k=1: i* = min{i: s_1 - s_{i+1} > m} (s_{d+1} = -inf);
    mu_i = s_{i+1} (i < i*), mu_{i*} = s_1 - m, mu_i = s_i (i > i*)."""
    d = len(s)
    ss = list(s) + [-10**9]
    istar = min(i for i in range(1, d + 1) if ss[0] - ss[i] > m)
    return tuple(ss[i + 1] if i + 1 < istar else (s[0] - m if i + 1 == istar else s[i]) for i in range(d))


def submodule(mu, m, s):
    """Orthonormal basis (columns) of the s-component of mu (x) [m] (GT product basis)."""
    d = len(s)
    Pm, Wm, Rm, Lm = rep(tuple(mu))
    Pn, Wn, Rn, Ln = rep(tuple([m] + [0] * (d - 1)))
    Im, In = sp.identity(len(Pm), format='csr'), sp.identity(len(Pn), format='csr')
    Rt = [(sp.kron(sp.csr_matrix(Rm[k]), In) + sp.kron(Im, sp.csr_matrix(Rn[k]))).tocsr() for k in range(d - 1)]
    Lt = [(sp.kron(sp.csr_matrix(Lm[k]), In) + sp.kron(Im, sp.csr_matrix(Ln[k]))).tocsr() for k in range(d - 1)]
    Wt = [tuple(a + b for a, b in zip(wa, wb)) for wa in Wm for wb in Wn]
    # GT weights: coordinate order 1..d; highest weight of s in GT is s itself
    sel = [i for i, w in enumerate(Wt) if w == tuple(s)]
    A = np.vstack([Rk[:, sel].toarray() for Rk in Rt])
    u, sv, vt = np.linalg.svd(A)
    null = vt[np.sum(sv > 1e-9):].T
    assert null.shape[1] == 1, null.shape
    hw = np.zeros(len(Wt)); hw[sel] = null[:, 0]
    # BFS over lowering operators, orthonormalising per weight space
    basis = {tuple(s): hw[:, None]}
    frontier = [tuple(s)]
    while frontier:
        new = []
        for w in frontier:
            for k in range(d - 1):
                V = Lt[k] @ basis[w]
                if np.linalg.norm(V) < 1e-8:  # exact zeros carry roundoff ~1e-11
                    continue
                w2 = list(w); w2[k] -= 1; w2[k + 1] += 1; w2 = tuple(w2)
                M = np.hstack([basis[w2], V]) if w2 in basis else V
                uu, sv, _ = np.linalg.svd(M, full_matrices=False)
                r = np.sum(sv > 1e-8)  # columns of basis[w2] are orthonormal
                if w2 not in basis or r > basis[w2].shape[1]:
                    basis[w2] = uu[:, :r]
                    new.append(w2)
        frontier = list(dict.fromkeys(new))
    Q = np.hstack(list(basis.values()))
    assert Q.shape[1] == len(patterns(tuple(s))), (mu, m, s, Q.shape)
    return Q, Wt, Wm, Wn


def coeffs(s, mu, m, kind):
    """dict weight -> coefficient of q^w in the numerator of the sector-wise utility."""
    d = len(s)
    Q, Wt, Wm, Wn = submodule(mu, m, s)
    nd = len(Wn)
    diag = np.einsum('ij,ij->i', Q, Q)
    o = np.array([(1.0 if wb[-1] == m else 0.0) if kind == 'all' else wb[-1] / m for wb in Wn])
    c = {}
    for i, w in enumerate(Wt):
        x = diag[i] * o[i % nd]
        if abs(x) > 1e-13:
            c[w] = c.get(w, 0.0) + x
    return c, Q.shape[1]


def schur(s):
    P, W, _, _ = rep(tuple(s))
    c = {}
    for w in W:
        c[w] = c.get(w, 0) + 1
    return c


def evalpoly(c, q):
    return sum(v * np.prod([qi ** wi for qi, wi in zip(q, w)]) for w, v in c.items())


if __name__ == "__main__":
    for top in [(2, 1, 0), (3, 1, -1), (2, 2, 1, 0), (4, 0)]:
        check_rep(top)
    print("rep checks ok")


def alpha(s, mu, m):
    """Branching scalars: T^dagger(|d^m><d^m|) = sum_nu alpha_nu Proj(nu-branch of s), nu = row d-1.
    Read from the product basis states (pattern of mu with row d-1 = nu) (x) e_d^m; asserts constancy."""
    Q, Wt, Wm, Wn = submodule(mu, m, s)
    Pm = rep(tuple(mu))[0]
    nd = len(Wn)
    jt = [j for j, w in enumerate(Wn) if w[-1] == m][0]
    diag = np.einsum('ij,ij->i', Q, Q)
    out = {}
    for a, p in enumerate(Pm):
        nu = p[-2]
        v = diag[a * nd + jt]
        if nu in out:
            assert abs(out[nu] - v) < 1e-9, (s, mu, nu, out[nu], v)
        else:
            out[nu] = v
    return out
