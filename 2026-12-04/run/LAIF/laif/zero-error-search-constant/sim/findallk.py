"""Find-All / Find-Any for any known k, m = 1: the program of findall.py with problem size independent of N.
Stab(0) = S_{N-1} acts on k-sets as ((k-1)-sets of [N-1]) + (k-sets of [N-1]); the irreducible (N-1-r, r) occurs in
both for r < k and in the second only for r = k. With u_r = (e1 - e2)(e3 - e4)...(e_{2r-1} - e_{2r}) in the r-set module
(a vector of the top irreducible) and the equivariant up-maps phi_A: r-sets -> (k-1)-sets (then add 0), phi_B: r-sets ->
k-sets, the compression [<phi_a u_r, M phi_b u_r>] of a Stab(0)-invariant M is ||u_r||^2 times the block of M on that
isotypic component in the basis (phi_A, phi_B); so M is PSD iff these 2x2 (r < k) and 1x1 (r = k) compressions are.
Block entries are integer polynomials in N of degree <= 2k: exact Lagrange fit, checked on further N.
usage: findallk.py k N T [all|any] | findallk.py selftest"""
import os, sys, itertools
for _v in ("RAYON_NUM_THREADS", "OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"): os.environ[_v] = "1"
import numpy as np
from math import comb
from fractions import Fraction as Fr

def keys(k):
    """Stab(0)-orbits of ordered pairs (S, S') merged with their transposes: (|S cap S'|, min, max of [0 in .])"""
    out = []
    for j in range(k + 1):
        for lo, hi in ((0, 0), (0, 1), (1, 1)):
            if j == k and lo != hi: continue           # S = S'
            if lo == 1 and j == 0: continue            # both contain 0
            out.append((j, lo, hi))
    return out

def up(vec, size, N):
    """equivariant up-map on [1, N-1]: r-set -> sum of the size-sets containing it (dict frozenset -> int)"""
    out = {}
    for s, c in vec.items():
        rest = [x for x in range(1, N) if x not in s]
        for add in itertools.combinations(rest, size - len(s)):
            t = s | frozenset(add); out[t] = out.get(t, 0) + c
    return {t: c for t, c in out.items() if c}

def u(r):
    v = {frozenset(): 1}
    for i in range(r):
        nv = {}
        for s, c in v.items():
            nv[s | {2 * i + 1}] = nv.get(s | {2 * i + 1}, 0) + c; nv[s | {2 * i + 2}] = nv.get(s | {2 * i + 2}, 0) - c
        v = nv
    return v

def inner(k, wa, wb):
    """<wa, B_q wb> for every key q (wa, wb: dicts of k-subsets of [N])"""
    K = keys(k); idx = {kk: i for i, kk in enumerate(K)}
    def arr(w):
        m = np.array([sum(1 << x for x in s) for s in w], dtype=np.uint64); c = np.array(list(w.values()), dtype=object)
        return m, c
    ma, ca = arr(wa); mb, cb = arr(wb)
    inter = np.vectorize(lambda x: bin(int(x)).count("1"))(ma[:, None] & mb[None, :])
    a0 = (ma & np.uint64(1)).astype(int); b0 = (mb & np.uint64(1)).astype(int)
    lo = np.minimum(a0[:, None], b0[None, :]); hi = np.maximum(a0[:, None], b0[None, :])
    W = ca[:, None] * cb[None, :]
    out = [0] * len(K)
    for kk, q in idx.items():
        sel = (inter == kk[0]) & (lo == kk[1]) & (hi == kk[2])
        out[q] = int(W[sel].sum()) if sel.any() else 0
    return out

def blocks_exact(k, N):
    """list of blocks; each block: [ [ [entry_q] ] ] integer arrays, shape (q, d, d)"""
    out = []
    for r in range(k + 1):
        ur = u(r)
        vs = []
        if r < k: vs.append({s | {0}: c for s, c in up(ur, k - 1, N).items()})
        vs.append(up(ur, k, N))
        d = len(vs)
        out.append(np.array([[inner(k, vs[a], vs[b]) for b in range(d)] for a in range(d)], dtype=object).transpose(2, 0, 1))
    return out

_POLY = {}
def blocks(k, N):
    """exact integer blocks at any N via Lagrange fit (degree <= 2k) on N0..N0+2k, checked on 3 more points"""
    if k not in _POLY:
        N0 = 2 * k + 3; xs = list(range(N0, N0 + 2 * k + 1))
        data = [blocks_exact(k, x) for x in xs]
        _POLY[k] = (xs, data)
        for x in range(xs[-1] + 1, xs[-1] + 4):
            ch = blocks_exact(k, x); pr = _eval(k, x)
            for b in range(len(ch)): assert (ch[b] == pr[b]).all(), ("poly fit", k, b, x)
    return _eval(k, N)

def _eval(k, N):
    xs, data = _POLY[k]
    L = [np.prod([Fr(N - xm, xi - xm) for xm in xs if xm != xi]) for xi in xs]
    out = []
    for b in range(len(data[0])):
        acc = sum(L[i] * data[i][b] for i in range(len(xs)))
        assert all(v.denominator == 1 for v in acc.flat)
        out.append(np.vectorize(lambda v: int(v))(acc).astype(object))
    return out

def sums(k, N):
    """sum over x of pi_x(B_q) in the Johnson basis J_0..J_k, without (Sp) and with (Sm) the query sign"""
    K = keys(k); idx = {kk: i for i, kk in enumerate(K)}
    Sp = np.zeros((len(K), k + 1), dtype=object); Sm = np.zeros((len(K), k + 1), dtype=object)
    for j in range(k + 1):
        for (a, b), cnt in (((1, 1), j), ((0, 1), 2 * (k - j)), ((0, 0), N - 2 * k + j)):
            if cnt == 0: continue
            q = idx[(j, a, b)]; Sp[q, j] += cnt; Sm[q, j] += -cnt if a != b else cnt
    return Sp, Sm

def johnson(k, N):
    """eigenvalue matrix: E[i, j] = eigenvalue of A_j = [|S cap S'| = j] on the i-th eigenspace (Eberlein)"""
    E = np.zeros((k + 1, k + 1), dtype=object)
    for i in range(k + 1):
        for j in range(k + 1):
            r = k - j
            E[i, j] = sum((-1) ** l * comb(i, l) * comb(k - i, r - l) * comb(N - k - i, r - l) for l in range(r + 1))
    return E

def solve(k, N, T, mode="all", verbose=False):
    import cvxpy as cp
    K = keys(k); nq = len(K); both0 = [i for i, kk in enumerate(K) if kk[1] == 1]
    blk = [np.array(b, float) for b in blocks(k, N)]
    Sp, Sm = (np.array(x, float) for x in sums(k, N))
    w = 1 / np.abs(Sp).max(axis=1); Sp = Sp * w[:, None]; Sm = Sm * w[:, None]
    blk = [Bq * w[:, None, None] for Bq in blk]
    for i, Bq in enumerate(blk):
        dg = np.sqrt(np.abs(np.einsum("qii->qi", Bq)).max(axis=0)); dg[dg == 0] = 1
        blk[i] = Bq / np.outer(dg, dg)[None]
    J = np.array(johnson(k, N), float); J = J / np.abs(J).max(axis=1, keepdims=True)
    g = cp.Variable((T, nq)); gn = cp.Variable((T, k + 1)); c = cp.Variable((T + 1, k + 1)); d = cp.Variable(T, nonneg=True)
    cons = [c[0] == np.ones(k + 1), c[T] == 0]
    psd = lambda M, n: M >> 0 if n > 1 else M[0, 0] >= 0
    for t in range(T):
        for Bq in blk: cons.append(psd(sum(g[t, q] * Bq[q] for q in range(nq)), Bq.shape[1]))
        cons += [J @ gn[t] >= 0, c[t] == g[t] @ Sp + gn[t]]
        post = g[t] @ Sm + gn[t]
        if mode == "all":
            cons += [c[t + 1][:k] == post[:k], c[t + 1][k] == post[k] - d[t]]
        else:
            hz = cp.Variable(len(both0))
            for Bq in blk: cons.append(psd(sum(hz[i] * Bq[q] for i, q in enumerate(both0)), Bq.shape[1]))
            cons += [c[t + 1] == post - hz @ Sp[both0]]
        cons += [J @ c[t + 1] >= 0]
    prob = cp.Problem(cp.Minimize(cp.sum(c[:T, k])), cons)
    prob.solve(solver="CLARABEL", tol_gap_abs=1e-8, tol_gap_rel=1e-8, tol_feas=1e-8, max_iter=1000)
    if verbose: print("status", prob.status, file=sys.stderr)
    return prob.value, prob.status

if __name__ == "__main__":
    if sys.argv[1] == "selftest":
        sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
        import findall as D
        for k, N, T, mode in [(2, 10, 20, "all"), (3, 9, 16, "all"), (3, 9, 12, "any"), (3, 10, 18, "all")]:
            v, st = solve(k, N, T, mode); ref = D.solve(N, k, T, mode)
            print(k, N, T, mode, v, ref, st, flush=True); assert abs(v - ref) < 1e-4 * max(1, ref)
        print("ok"); sys.exit()
    k, N, T = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); mode = sys.argv[4] if len(sys.argv) > 4 else "all"
    v, st = solve(k, N, T, mode)
    Hk = sum(r ** -0.5 for r in range(1, k + 1))
    ref = np.pi / 4 * (np.sqrt(N) * Hk if mode == "all" else np.sqrt(N / k))
    print("k=%d N=%d T=%d %s: min E = %.4f, ratio = %.5f, status %s" % (k, N, T, mode, v, v / ref, st), flush=True)
