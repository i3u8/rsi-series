"""Helpers for the proof_*.py checks of the README. Convention: M[j, i] = to j, from i (columns = source).
All matrix products are done in the log domain (entries are nonnegative, so there is no cancellation),
which keeps tiny but structurally relevant entries at large T."""
import numpy as np
from scipy.special import logsumexp
NEG = -np.inf

def lmm(X, Y):                       # log(exp(X) @ exp(Y))
    return logsumexp(X[:, :, None] + Y[None, :, :], axis=1)

def mp(X, Y):                        # max-plus product
    return (X[:, :, None] + Y[None, :, :]).max(axis=1)

def lexpm(A, s):                     # log of exp(s A) for Metzler A, via shifted positive Taylor series + squaring
    n = len(A); c = max(0.0, -A.diagonal().min()); B = A + c*np.eye(n)
    q = max(0, int(np.ceil(np.log2(max(s*np.abs(B).sum(0).max(), 1e-300)))))
    s0 = s/2**q; E = np.eye(n); term = np.eye(n)
    for k in range(1, 40):
        term = term @ (s0*B)/k; E = E + term
    with np.errstate(divide="ignore"):
        L = np.log(E) - c*s0
    for _ in range(q):
        L = lmm(L, L)
    return L

def Lam(As, sig, T, squarings=40):   # (1/T) log rho(Phi(T)), Phi = exp(sig_K T A_K) ... exp(sig_1 T A_1)
    n = len(As[0])
    with np.errstate(divide="ignore"):
        L = np.log(np.eye(n))
    for A, s in zip(As, sig):
        L = lmm(lexpm(A, s*T), L)
    for _ in range(squarings):       # rho = lim ||Phi^N||^(1/N), N = 2^squarings
        L = lmm(L, L)
    return L.max()/(2.0**squarings*T)

def reach(M):                        # reach[j, i]: i ~> j in the graph of M (edge i -> j iff M[j, i] > 0, j != i)
    n = len(M); G = (M > 0) | np.eye(n, dtype=bool)
    return np.linalg.matrix_power(G.astype(float), n) > 0

def season_weights(A, r=None):
    """W[j, i] = max over l with i ~> l ~> j of val(l); val(l) = r[l] (Theorem A) if r is given,
    else the principal eigenvalue of A on the strongly connected class of l (Theorem B)."""
    n = len(A); Rch = reach(A)
    if r is None:
        val = np.empty(n)
        for l in range(n):
            C = np.where(Rch[l] & Rch[:, l])[0]
            val[l] = np.linalg.eigvals(A[np.ix_(C, C)]).real.max()
    else:
        val = np.asarray(r, float)
    W = np.full((n, n), NEG)
    for i in range(n):
        for j in range(n):
            if Rch[j, i]:
                W[j, i] = max(val[l] for l in range(n) if Rch[l, i] and Rch[j, l])
    return W

def cycle_mean(V):                   # max-plus spectral radius: max over l <= n of max_i (V^l)_ii / l
    n = len(V); P = V.copy(); best = NEG
    for l in range(1, n + 1):
        best = max(best, P.diagonal().max()/l); P = mp(V, P)
    return best

def mu(As, sig, rs=None):            # max cycle mean per period of W_K (x) ... (x) W_1
    V = None
    for k, (A, s) in enumerate(zip(As, sig)):
        W = s*season_weights(A, None if rs is None else rs[k])
        V = W if V is None else mp(W, V)
    return cycle_mean(V)
