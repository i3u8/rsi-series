"""Construction of Theorem 9 for G = Z_N (complex characters): A = sum_a C^{q_a}, O = sum_b C^{r_b}, E_nu = char -nu with
multiplicity f_nu = mult of nu in O (x) A*; environment E (x) C^2; V0 = tilted maximally entangled in copy 0
(beta_nu = f_nu^2/D); T_a = Haar isometry Q_a -> S_a^perp (copy 0) + K_a (copy 1), K_a = Hom(a, O (x) E).
Asserts covariance, isometries, V0^dag T = 0, span dim m = sum q_a (2 k_a - q_a), and
||(E_U - E_U')(psi)||_1 >= eps sqrt(1-eps^2)||H||_1 - 2 eps^2, H = Z + Z^dag; prints ||H||_1 and D''/D.
Run: python nosplit_doubled.py N seed [qmax rmax] (keep N <= 6 with the defaults; the rank check grows fast)"""
import sys, numpy as np
N, seed = int(sys.argv[1]), int(sys.argv[2]); rng = np.random.default_rng(seed)
q = rng.integers(0, int(sys.argv[3]) if len(sys.argv) > 3 else 4, N); r = rng.integers(0, int(sys.argv[4]) if len(sys.argv) > 4 else 4, N); q[0] = max(q[0], 1); r[0] = max(r[0], 1)
w = np.exp(2j*np.pi/N)
A = [(a, i) for a in range(N) for i in range(q[a])]; iA = {x: n for n, x in enumerate(A)}
O = [(b, j) for b in range(N) for j in range(r[b])]; iO = {x: n for n, x in enumerate(O)}
f = np.array([sum(r[(a+nu) % N]*q[a] for a in range(N)) for nu in range(N)])   # mult of nu in O (x) A*: b - a = nu
El = [(nu, s) for nu in range(N) for s in range(f[nu])]; iE = {x: n for n, x in enumerate(El)}
D = int((f**2).sum()); beta = f**2/D
dA, dO, dE = len(A), len(O), len(El)
k = np.array([sum(r[(a+nu) % N]*f[nu] for nu in range(N)) for a in range(N)])  # mult of a in O (x) E: b - nu = a
Dpp = int(sum(q[a]*(k[a]-q[a]) for a in range(N))); m = int(sum(q[a]*(2*k[a]-q[a]) for a in range(N)))
assert int(sum(q[a]*k[a] for a in range(N))) == D
Hfail = any(q[a] > 0 and k[a] < 2*q[a] for a in range(N))
L = {nu: [(b, j, a, i) for (b, j) in O for (a, i) in A if (b - a) % N == nu] for nu in range(N)}
VS = np.zeros((dO*dE, dA), complex)
for nu in range(N):
    for s, (b, j, a, i) in enumerate(L[nu]):
        VS[iO[(b, j)]*dE + iE[(nu, s)], iA[(a, i)]] += np.sqrt(beta[nu]/f[nu])
sig = np.array([np.linalg.norm(VS[:, n])**2 for n in range(dA)]); V0 = VS/np.sqrt(sig)
V0 = np.concatenate([V0.reshape(dO, dE, dA), np.zeros((dO, dE, dA))], 1).reshape(dO*2*dE, dA); dE1 = dE; dE = 2*dE
assert np.allclose(V0.conj().T @ V0, np.eye(dA))
Kidx = {a: [iO[(b, j)]*dE + c*dE1 + iE[(nu, s)] for c in (0, 1) for (b, j) in O for (nu, s) in El if (b - nu) % N == a] for a in range(N)}
assert all(len(Kidx[a]) == 2*k[a] for a in range(N))
def family():
    T = np.zeros((dO*dE, dA), complex)
    for a in range(N):
        if q[a] == 0: continue
        cols = [iA[(a, i)] for i in range(q[a])]; S = V0[np.ix_(Kidx[a], cols)]          # k_a x q_a, image of V0 in K_a
        P = np.eye(2*k[a]) - S @ S.conj().T
        z = rng.normal(size=(2*k[a], q[a])) + 1j*rng.normal(size=(2*k[a], q[a])); Qm, _ = np.linalg.qr(P @ z)
        Qm = Qm @ np.linalg.qr(rng.normal(size=(q[a], q[a])) + 1j*rng.normal(size=(q[a], q[a])))[0]
        T[np.ix_(Kidx[a], cols)] = Qm
    return T
UA = np.diag([w**a for (a, i) in A]); UO = np.diag([w**b for (b, j) in O]); UE = np.kron(np.eye(2), np.diag([w**(-nu) for (nu, s) in El])); UOE = np.kron(UO, UE)
assert np.allclose(V0 @ UA, UOE @ V0)
T1, T2 = family(), family()
for T in (T1, T2):
    assert np.allclose(T.conj().T @ T, np.eye(dA)) and np.allclose(T @ UA, UOE @ T) and np.allclose(V0.conj().T @ T, 0)
Sm = np.array([(family() - family()).ravel() for _ in range(m + 5)]); assert np.linalg.matrix_rank(Sm, tol=1e-8) == m
psi = np.diag(np.sqrt(sig)).astype(complex)
def tr_E(X, Y):
    X = (X @ psi).reshape(dO, dE, dA); Y = (Y @ psi).reshape(dO, dE, dA); return np.einsum('xey,uev->xyuv', X, Y.conj()).reshape(dO*dA, dO*dA)
Z = tr_E(V0, T1) - tr_E(V0, T2); H = Z + Z.conj().T
tn = lambda M: np.linalg.svd(M, compute_uv=False).sum()
fZ, fH = tn(Z), tn(H)
eps = 0.05; Va = np.sqrt(1-eps**2)*V0 + eps*T1; Vb = np.sqrt(1-eps**2)*V0 + eps*T2
out = tn(tr_E(Va, Va) - tr_E(Vb, Vb)); assert out >= eps*np.sqrt(1-eps**2)*fH - 2*eps**2 - 1e-9
hs = [tn((lambda Z_: Z_ + Z_.conj().T)(tr_E(V0, family()) - tr_E(V0, family()))) for _ in range(20)]
print(f"M >= 2m: {not Hfail} D''/D={Dpp/D:.3f} ||H||_1 min {min(hs):.3f} mean {np.mean(hs):.3f} | N={N} seed={seed} q={q.tolist()} r={r.tolist()} D={D} D''={Dpp} ||Z||_1={fZ:.3f} ||H||_1={fH:.3f} out/eps={out/eps:.3f} ok")
