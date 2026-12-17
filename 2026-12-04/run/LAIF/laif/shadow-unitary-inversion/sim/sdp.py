"""Exact shadow inversion under a rank-k projector O = sum_{j<k} |j><j| as a tester SDP.

Shadow inversion (2510.24880, Def. 1) under O = P_k is equivalent to a t-query sequential tester with
POVM {U P_k U^dag, 1 - U P_k U^dag} on the input rho (channel then {P_k, 1-P_k}; conversely prepare
|0> or |k> by outcome). For a qubit every non-trivial O reduces to P_1 = |0><0|.

Score: input U|j> with prob w_j (1/(2k) for j<k, 1/(2(d-k)) else), win if the outcome is the class
of j. An exact protocol scores 1. Spaces ordered P, I1, O1, ..., It, Ot (each C^d).
Value = sum_b Tr[T_b Omega_b], Omega_b = sum_{j in b} w_j Haar-avg (U|j><j|U^dag (x) J_U^{(x)t})^T.
Omega is real symmetric and computed exactly (permutation twirl with an exact pseudo-inverse).

Dual (weak duality, see the README): any real symmetric Z_t,...,Z_0 with
  Z_t >= Omega_b (all b),  Z_{k-1} (x) 1_{I_k} >= Tr_{O_k} Z_k  (k = t..1),  Z_0 on P
gives value <= Tr Z_0.

usage: sdp.py d t k [exact]
"""
import os
for v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "RAYON_NUM_THREADS"):
    os.environ[v] = "1"
import sys, itertools
from fractions import Fraction
import numpy as np
import sympy as sp


def perm_op(sig, d):
    """Matrix of P_sig on (C^d)^{(x)n}: |i_1..i_n> -> |i_{sig^-1(1)}..>, as integer array."""
    n = len(sig)
    D = d ** n
    M = np.zeros((D, D), dtype=np.int64)
    for idx in itertools.product(range(d), repeat=n):
        out = [0] * n
        for a in range(n):
            out[sig[a]] = idx[a]
        M[np.ravel_multi_index(out, (d,) * n), np.ravel_multi_index(idx, (d,) * n)] = 1
    return M


def omega_exact(d, t, k):
    """Return (list of integer matrices N_b, common denominator den) with Omega_b = N_b / den."""
    ns = 2 * t + 1
    A = [0] + [2 * i + 2 for i in range(t)]          # P, O_1..O_t carry U
    B = [2 * i + 1 for i in range(t)]                # I_1..I_t
    n = len(A)
    perms = list(itertools.permutations(range(n)))
    Ps = [perm_op(s, d) for s in perms]
    G = sp.Matrix(len(perms), len(perms), lambda a, b: int(np.trace(Ps[a].T @ Ps[b])))
    Gi = G.pinv()
    den = sp.ilcm(*[sp.fraction(x)[1] for x in Gi])
    Gi_int = np.array([[int(v) for v in row] for row in (Gi * den).tolist()], dtype=np.int64)
    phi = np.zeros(d * d, dtype=np.int64); phi[[i * d + i for i in range(d)]] = 1
    J = np.outer(phi, phi)
    perm_axes = A + B
    inv = np.argsort(perm_axes)
    NA, NB = d ** n, d ** t
    out = []
    w = [Fraction(1, 2 * k) if j < k else Fraction(1, 2 * (d - k)) for j in range(d)]
    wden = 2 * k * (d - k)
    for cls in (range(k), range(k, d)):
        acc = np.zeros((d ** ns, d ** ns), dtype=np.int64)
        for j in cls:
            X = np.zeros((d, d), dtype=np.int64); X[j, j] = 1
            for _ in range(t):
                X = np.kron(X, J)
            Xt = X.reshape((d,) * (2 * ns)).transpose(perm_axes + [ns + a for a in perm_axes]).reshape(NA * NB, NA * NB)
            Xt4 = Xt.reshape(NA, NB, NA, NB)
            C = [np.einsum("ab,bxay->xy", P.T, Xt4) for P in Ps]      # Tr_A[(P^T (x) 1) X]
            Tw = np.zeros((NA * NB, NA * NB), dtype=np.int64)
            assert np.abs(Gi_int).max() * max(np.abs(c).max() for c in C) * len(perms) ** 2 < 2 ** 60
            for a in range(len(perms)):
                Bs = sum(Gi_int[a, b] * C[b] for b in range(len(perms)))
                Tw = Tw + np.kron(Ps[a], Bs)
            # back to original order
            Tw = Tw.reshape((d,) * (2 * ns)).transpose(list(inv) + [ns + a for a in inv]).reshape(d ** ns, d ** ns)
            acc = acc + Tw * int(w[j] * wden)
        out.append(acc)
    return out, int(den) * wden


def ptrace_last(M, dl, d):
    """Trace out the last factor (dim d) of a square array of size dl*d."""
    return M.reshape(dl, d, dl, d).trace(axis1=1, axis2=3)


def solve_dual(Om, d, t):
    import cvxpy as cp
    Zs = [cp.Variable((d ** (2 * i + 1), d ** (2 * i + 1)), symmetric=True) for i in range(t + 1)]
    cons = [Zs[t] - O >> 0 for O in Om]
    for i in range(t, 0, -1):
        dl = d ** (2 * i)
        Ztr = cp.partial_trace(Zs[i], [dl, d], axis=1)
        cons.append(cp.kron(Zs[i - 1], np.eye(d)) - Ztr >> 0)
    prob = cp.Problem(cp.Minimize(cp.trace(Zs[0])), cons)
    s = os.environ.get("SOLVER", "CLARABEL"); prob.solve(solver=s, **({"eps_abs": 1e-8, "eps_rel": 1e-8, "max_iters": 200000} if s == "SCS" else {}))
    return prob.value, [Z.value for Z in Zs]


def solve_dual_par(Om, d, t):
    """Parallel tester (P -> I_1..I_t at once, O_1..O_t into the measurement). Dual: Z >= Omega_b,
    Tr_{O_1..O_t} Z <= Z_0 (x) 1_{I_1..I_t}; value <= Tr Z_0. Order P, I1, O1, ... as in solve_dual."""
    import cvxpy as cp
    ns = 2 * t + 1
    Z = cp.Variable((d ** ns, d ** ns), symmetric=True)
    Z0 = cp.Variable((d, d), symmetric=True)
    cons = [Z - O >> 0 for O in Om]
    T, dims = Z, [d] * ns
    for i in range(t, 0, -1):                      # trace O_t, ..., O_1 (position 2i)
        T = cp.partial_trace(T, dims, axis=2 * i); dims = dims[:2 * i] + dims[2 * i + 1:]
    cons.append(cp.kron(Z0, np.eye(d ** t)) - T >> 0)
    prob = cp.Problem(cp.Minimize(cp.trace(Z0)), cons)
    prob.solve(solver=os.environ.get("SOLVER", "SCS"))
    return prob.value


def is_pd_int(M):
    """Exact proof that the integer symmetric matrix M (object array) is positive definite:
    float Cholesky L of M, integer rounding Li = round(2^s L / sqrt(scale)), then R = c*M - Li Li^T
    must have positive diagonal and be strictly diagonally dominant (Gershgorin), so c*M >= Li Li^T + R > 0."""
    Mf = M.astype(float)
    sc = float(np.max(np.abs(Mf)))
    try:
        lam = float(np.linalg.eigvalsh(Mf / sc)[0])
        if lam <= 0:
            return False
        L = np.linalg.cholesky(Mf / sc - 0.5 * lam * np.eye(len(Mf)))   # leave margin lam/2 in R
    except np.linalg.LinAlgError:
        return False
    s = 64
    Li = np.round(L * 2.0 ** (s / 2)).astype(object)
    Li = np.array([[int(x) for x in row] for row in Li], dtype=object)
    c = Fraction(2 ** s) / Fraction(sc).limit_denominator(1)   # c*M ~ 2^s M/sc; use exact rational c
    cn, cd = c.numerator, c.denominator
    R = M * cn - (Li @ Li.T) * cd                              # = cd*(c*M - Li Li^T)
    n = R.shape[0]
    for i in range(n):
        off = sum(abs(R[i, j]) for j in range(n) if j != i)
        if R[i, i] <= off:
            return False
    return True


def to_int(M, q):
    R = np.round(np.asarray(M) * q).astype(np.int64)
    R = (R + R.T) // 2
    return np.array([[int(x) for x in row] for row in R], dtype=object)


def certify(Zs, Om_int, den, d, t, q=2 ** 24, eps=1e-5):
    """Round the dual to denominator q, add identity shifts, prove every constraint exactly.
    Returns the certified bound Tr Z_0 as a Fraction."""
    Z = to_int(Zs[t], q)
    Z = Z + np.eye(len(Z), dtype=np.int64).astype(object) * int(eps * q)
    for N in Om_int:
        assert is_pd_int(Z * den - N * q), "Z_t - Omega_b not PD"
    for i in range(t, 0, -1):
        Tr = ptrace_last(Z, d ** (2 * i), d)
        Zp = to_int(Zs[i - 1], q)
        Idp = np.eye(len(Zp), dtype=np.int64).astype(object)
        Idd = np.eye(d, dtype=np.int64).astype(object)
        lo = float(np.min(np.linalg.eigvalsh((np.kron(Zp, Idd) - Tr).astype(float) / q)))
        shift = max(0.0, -lo) + eps
        while True:
            Zc = Zp + Idp * int(shift * q)
            if is_pd_int(np.kron(Zc, Idd) - Tr):
                break
            shift *= 2
        Z = Zc
    return Fraction(int(sum(Z[r, r] for r in range(len(Z)))), q)


if __name__ == "__main__":
    d, t, k = map(int, sys.argv[1:4])
    exact = len(sys.argv) > 4
    Om_int, den = omega_exact(d, t, k)
    Om = [N.astype(float) / den for N in Om_int]
    # sanity: trivial tester (measure P_k on the input, no queries used) has value < 1 unless trivial
    if os.environ.get("PAR"):
        print(f"parallel d={d} t={t} k={k} dual optimum {solve_dual_par(Om, d, t):.9f}")
        sys.exit()
    val, Zs = solve_dual(Om, d, t)
    print(f"d={d} t={t} k={k} dual optimum {val:.9f}", flush=True)
    if exact:
        b = certify(Zs, Om_int, den, d, t)
        print(f"exact certified bound {b} = {float(b):.9f}")
        assert b < 1
