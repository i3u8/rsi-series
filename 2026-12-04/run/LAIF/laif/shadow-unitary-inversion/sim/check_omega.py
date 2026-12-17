"""Independent checks of Omega: (a) sdp vs sym Omega agree and are symmetric, (b) Haar Monte Carlo,
(c) symmetric parallel test value 1-1/(2(t+1)), (d) int64 overflow margin of N*q in sdp.certify."""
import os, sys
for v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "RAYON_NUM_THREADS"):
    os.environ[v] = "1"
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import itertools, numpy as np
import sdp, sym

def ab_order(d, t):  # permutation from (P,I1,O1,..) to (A|B) = (P,O1..Ot | I1..It)
    return [0] + [2 * i + 2 for i in range(t)] + [2 * i + 1 for i in range(t)]

def reorder(M, d, perm):
    n = len(perm)
    return M.reshape((d,) * (2 * n)).transpose(perm + [n + a for a in perm]).reshape(d ** n, d ** n)

def haar(d, rng):
    Z = (rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))) / np.sqrt(2)
    Q, R = np.linalg.qr(Z)
    return Q * (np.diag(R) / abs(np.diag(R)))

for d, t in ((2, 1), (2, 2), (3, 2), (2, 3)):
    N, den = sdp.omega_exact(d, t, 1)
    Om = [x.astype(float) / den for x in N]
    print(f"d={d} t={t}: max|N|={max(abs(x).max() for x in N)}, max|N|*2^24 < 2^62: {max(abs(x).max() for x in N) * 2**24 < 2**62}")
    for x in N:
        assert (x == x.T).all()
    # (a) sym's Omega in (A|B) order, dense
    terms, den2 = sym.omega_AB(d, t)
    perm = ab_order(d, t)
    for b in range(2):
        Mab = sum(np.kron(P.toarray(), B) for P, B in terms[b])
        assert (Mab == Mab.T).all(), "sym Omega not symmetric"
        diff = np.abs(Mab / den2 - reorder(Om[b], d, perm)).max()
        print(f"   class {b}: |Om_sym - Om_sdp| = {diff:.2e}, Tr Om = {np.trace(Om[b]):.6f}")
        assert diff < 1e-12
    # (b) Haar Monte Carlo of the unreordered Omega (P,I1,O1,...)
    rng = np.random.default_rng(1)
    phi = np.zeros(d * d); phi[[i * d + i for i in range(d)]] = 1
    acc = [np.zeros((d ** (2 * t + 1),) * 2, complex) for _ in range(2)]
    S = 4000
    for _ in range(S):
        U = haar(d, rng)
        v = phi.reshape(d, d) @ U.T  # vec of (1 (x) U)|Phi>: entries [i,o] = U[o,i]
        Jv = v.reshape(-1)
        for j in range(d):
            x = U[:, j]
            for _ in range(t):
                x = np.kron(x, Jv)
            acc[0 if j == 0 else 1] += np.outer(x, x.conj()) * (0.5 if j == 0 else 0.5 / (d - 1)) / S
    for b in range(2):
        print(f"   MC class {b}: max dev {np.abs(acc[b].T - Om[b]).max():.3f} (expect ~{1/np.sqrt(S):.3f} scale)")
    # (c) symmetric parallel test: I_i <- |0>, project (P,O1..Ot) onto Sym^{t+1}
    n = t + 1
    Pi = sum(sdp.perm_op(s, d) for s in itertools.permutations(range(n))) / np.math.factorial(n) if hasattr(np, 'math') else None
    import math
    Pi = sum(sdp.perm_op(s, d) for s in itertools.permutations(range(n))) / math.factorial(n)
    e0 = np.zeros((d ** t, d ** t)); e0[0, 0] = 1
    Tp = np.kron(Pi, e0); Tm = np.kron(np.eye(d ** n) - Pi, e0)
    val = sum(np.trace(T @ reorder(O, d, perm)) for T, O in zip((Tp, Tm), Om))
    print(f"   parallel symmetric test value {val:.9f} vs 1-1/(2(t+1)) = {1 - 1/(2*(t+1)):.9f}")
    assert abs(val - (1 - 1 / (2 * (t + 1)))) < 1e-12
print("all check_omega asserts passed")
