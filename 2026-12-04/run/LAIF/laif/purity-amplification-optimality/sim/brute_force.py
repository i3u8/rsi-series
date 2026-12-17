"""Independent brute force (d = 3): covariant QPA channel built from scratch in tensor space
(irreps from column-antisymmetrized highest weight vectors + lowering operators, no GT formulas),
compared with the closed product formula (cert_all.numerator) and the one-site closed weights
(cert_one.one_site_closed). Also: argmax over all mu at random spectra (k = 1), and the k = 2
negative control (spectrum (1-l, 4l/5, l/5), sector (2,1,0), m = 1)."""
import os
for v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "RAYON_NUM_THREADS"):
    os.environ[v] = "1"
import itertools
import numpy as np
import scipy.sparse as sp
from cert_all import numerator, schur_poly
from cert_one import one_site_closed
from qpa import interlace_mu, overhang
from scan import partitions

d = 3
_OPS = {}


def tensor_ops(N):
    if N not in _OPS:
        idx = list(itertools.product(range(d), repeat=N))
        pos = {t: a for a, t in enumerate(idx)}
        E = {}
        for i in range(d):
            for j in range(d):
                r, c = [], []
                for a, t in enumerate(idx):
                    for k in range(N):
                        if t[k] == j:
                            u = list(t); u[k] = i; r.append(pos[tuple(u)]); c.append(a)
                E[i, j] = sp.csr_matrix((np.ones(len(r)), (r, c)), shape=(len(idx), len(idx)))
        _OPS[N] = (idx, E)
    return _OPS[N]


def module(hw, ops, wt_of, wdim):
    """Cyclic module of hw under lowering ops E_{i+1,i}; orthonormal weight-vector basis."""
    basis = {}
    def add(v):
        w = wt_of(v)
        B = basis.get(w)
        if B is not None:
            v = v - B @ (B.T @ v)
        nv = np.linalg.norm(v)
        if nv < 1e-9: return False
        v = v / nv
        basis[w] = v[:, None] if B is None else np.hstack([B, v[:, None]])
        return True
    add(hw)
    frontier = [hw / np.linalg.norm(hw)]
    while frontier:
        new = []
        for v in frontier:
            for i in range(d - 1):
                u = ops[i + 1, i] @ v
                if np.linalg.norm(u) > 1e-9 and add(u):
                    new.append(basis[wt_of(u)][:, -1])
        frontier = new
    cols, wts = [], []
    for w, B in basis.items():
        for c in range(B.shape[1]): cols.append(B[:, c]); wts.append(w)
    M = np.array(cols).T
    assert M.shape[1] == wdim(), (M.shape, wdim())
    return M, wts


def weyl_dim(lam):
    num = np.prod([lam[i] - lam[j] + j - i for i in range(d) for j in range(i + 1, d)])
    den = np.prod([j - i for i in range(d) for j in range(i + 1, d)])
    return int(round(num / den))


def irrep(lam):
    """lam: partition (len d). Returns (Lie algebra matrices X[i,j], weights) in an orthonormal basis."""
    N = sum(lam)
    idx, E = tensor_ops(N)
    pos = {t: a for a, t in enumerate(idx)}
    cols = [sum(1 for r in lam if r > c) for c in range(lam[0])]
    hw = np.zeros(len(idx))
    for perms in itertools.product(*[itertools.permutations(range(h)) for h in cols]):
        sign = 1; t = []
        for pm in perms:
            sign *= np.linalg.det(np.eye(len(pm))[list(pm)]); t += list(pm)
        hw[pos[tuple(t)]] += sign
    wt = np.array([[t.count(i) for i in range(d)] for t in idx])
    def wt_of(v):
        a = np.argmax(np.abs(v)); return tuple(wt[a])
    for i in range(d - 1):
        assert np.linalg.norm(E[i, i + 1] @ hw) < 1e-9
    B, wts = module(hw, E, wt_of, lambda: weyl_dim(lam))
    X = {k: B.T @ (E[k] @ B) for k in E}
    return X, wts


def bf_fidelity(s, mu, m, qs, kind='all'):
    """f_mu(q) for target coordinate d, rho = diag(q), by explicit CG submodule in W_mu (x) W_[m]."""
    c = max(0, -min(mu))
    Xa, wa = irrep(tuple(x + c for x in mu))
    Xb, wb = irrep((m,) + (0,) * (d - 1))
    Ia, Ib = np.eye(len(wa)), np.eye(len(wb))
    P = {k: np.kron(Xa[k], Ib) + np.kron(Ia, Xb[k]) for k in Xa}
    W = [tuple(np.array(x) - c + np.array(y)) for x in wa for y in wb]
    sel = [i for i, w in enumerate(W) if w == tuple(s)]
    A = np.vstack([P[i, i + 1][:, sel] for i in range(d - 1)])
    _, sv, vt = np.linalg.svd(A)
    null = vt[np.sum(sv > 1e-9):]
    assert null.shape[0] == 1, (s, mu, null.shape)
    hw = np.zeros(len(W)); hw[sel] = null[0]
    def wt_of(v):
        a = np.argmax(np.abs(v)); return W[a]
    Q, _ = module(hw, P, wt_of, lambda: weyl_dim(s))
    diagQ = (Q ** 2).sum(axis=1)
    bidx = [y for x in wa for y in wb]
    if kind == 'all':
        O = np.array([1.0 if y == tuple([0] * (d - 1) + [m]) else 0.0 for y in bidx])
    else:
        O = np.array([y[d - 1] / m for y in bidx])
    out = []
    for q in qs:
        pw = np.array([np.prod(np.array(q, float) ** np.array(w)) for w in W])
        out.append((diagQ * pw * O).sum() / (diagQ * pw).sum())
    return np.array(out)


def ev(P, q):
    return sum(float(c) * np.prod(np.array(q, float) ** np.array(e)) for e, c in P.items())


def formula(s, mu, m, q, kind):
    N = numerator(s, mu) if kind == 'all' else one_site_closed(s, mu, m)
    return ev(N, q) / ev(schur_poly(s), q)


rng = np.random.default_rng(7)
qs = [tuple(rng.dirichlet(np.ones(d))) for _ in range(4)] + [(0.2, 0.3, 0.5), (0.3, 0.3, 0.4), (0.25, 0.25, 0.5), (0.0, 0.4, 0.6), (1/3, 1/3, 1/3)]
maxerr = 0; pairs = 0; argfail = []
for n in range(1, 5):
    for m in (1, 2, 3):
        for s in partitions(n, d):
            mus = interlace_mu(s, m)
            vals = {}
            for mu in mus:
                for kind in (('all', 'one') if m > 1 else ('all',)):
                    bf = bf_fidelity(s, mu, m, qs, kind)
                    fo = np.array([formula(s, mu, m, q, kind) for q in qs])
                    maxerr = max(maxerr, np.abs(bf - fo).max()); pairs += 1
                    vals[mu, kind] = bf
            # brute-force argmax: target coordinate d is max in sorted-ascending q's except the last two tests
            for kind in (('all', 'one') if m > 1 else ('all',)):
                best = np.max([vals[mu, kind] for mu in mus], axis=0)
                star = vals[overhang(s, m), kind]
                for j, q in enumerate(qs):
                    if q[-1] >= max(q) - 1e-15 and star[j] < best[j] - 1e-12:
                        argfail.append((s, m, kind, q))
print(f"brute force vs formula: {pairs} (s,mu,kind) checks, max |diff| = {maxerr:.2e}")
print(f"argmax failures (k=1, q_d = max): {len(argfail)}", argfail[:5])
assert maxerr < 1e-10 and not argfail

# negative control k = 2: spectrum (1-l, 4l/5, l/5), target = eigenvector of 4l/5 (coordinate d)
s, m = (2, 1, 0), 1
k2 = (2, 0, 0)            # Def. 2 with k = 2: i* = 3, mu = (s_1, s_3, s_2 - 1)
ls = np.linspace(0.40, 0.55, 301)
qq = [(1 - l, l / 5, 4 * l / 5) for l in ls]
F = {mu: bf_fidelity(s, mu, m, qq) for mu in interlace_mu(s, m)}
gap = F[k2] - np.max([F[mu] for mu in F if mu != k2], axis=0)
cross = ls[np.argmax(gap < 0)] if (gap < 0).any() else None
print("k=2 control: overhang loses from l =", cross, " source threshold", 5 * (7 - np.sqrt(7)) / 42)
assert cross is not None and abs(cross - 5 * (7 - np.sqrt(7)) / 42) < 1e-3
