"""Check of the covariant hard family for G = Z_N with complex characters (dual bookkeeping): input
A = sum_a C^{q_a}, output B = sum_b C^{r_b}, W_i halves of each C^{r_b}, nu runs over characters of W1 (x) A*,
E_nu = character -nu with multiplicity p_nu. Asserts: V0, T covariant isometries, V0^dag T = 0, span dim = sum p^2,
the separation formula ||X_T - X_T'||_1 = f and ||(E_U - E_U')(psi)||_1 >= 2 eps sqrt(1-eps^2) f.
Run: python family_check_cyclic.py N seed"""
import sys, numpy as np
N, seed = int(sys.argv[1]), int(sys.argv[2]); rng = np.random.default_rng(seed)
q = rng.integers(0, 4, N); r = rng.integers(1, 5, N); h = r // 2
assert h.sum() > 0 and q.sum() > 0
w = np.exp(2j*np.pi/N)
A = [(a, i) for a in range(N) for i in range(q[a])]; iA = {x: n for n, x in enumerate(A)}
Bl = [(b, j, s) for b in range(N) for s, cnt in ((0, h[b]), (1, h[b]), (2, r[b]-2*h[b])) for j in range(cnt)]
iB = {x: n for n, x in enumerate(Bl)}
p = np.array([sum(q[a]*h[(a+nu) % N] for a in range(N)) for nu in range(N)])
El = [(nu, s) for nu in range(N) for s in range(p[nu])]; iE = {x: n for n, x in enumerate(El)}
m = int((p**2).sum()); assert m == sum(q[a]*h[(a+nu) % N]*p[nu] for a in range(N) for nu in range(N))
dA, dB, dE = len(A), len(Bl), len(El)
beta = p**2/m
pi = np.array([[q[a]*h[(a+nu) % N]*p[nu]/m for nu in range(N)] for a in range(N)])
wl = pi.sum(1); assert all(wl[a] > 0 for a in range(N) if q[a] > 0)
bw = pi/np.where(wl[:, None] > 0, wl[:, None], 1)
# L_nu: pairs (w0_{b,j}, abar_i) with b - a = nu, enumerated as s
Lidx = {nu: [] for nu in range(N)}
for b in range(N):
    for j in range(h[b]):
        for (a, i) in A:
            Lidx[(b-a) % N].append((b, j, a, i))
assert all(len(Lidx[nu]) == p[nu] for nu in range(N))
VS = np.zeros((dB*dE, dA), complex)          # V0 sqrt(sigma)
for nu in range(N):
    for s, (b, j, a, i) in enumerate(Lidx[nu]):
        VS[iB[(b, j, 0)]*dE + iE[(nu, s)], iA[(a, i)]] += np.sqrt(beta[nu]/p[nu])
sig = np.array([wl[a]/q[a] for (a, i) in A]); V0 = VS/np.sqrt(sig)
assert np.allclose(V0.conj().T @ V0, np.eye(dA))
def haar_iso(n, k):
    z = rng.normal(size=(n, k)) + 1j*rng.normal(size=(n, k)); Q, R = np.linalg.qr(z); return Q*(np.diag(R)/abs(np.diag(R)))
def family():
    T = np.zeros((dB*dE, dA), complex); ts = {}
    for a in range(N):
        for nu in range(N):
            hb = h[(a+nu) % N]
            if q[a] == 0 or hb*p[nu] == 0: continue
            t = haar_iso(hb*p[nu], q[a]); ts[(a, nu)] = t     # rows (j, s)
            for i in range(q[a]):
                for j in range(hb):
                    for s in range(p[nu]):
                        T[iB[((a+nu) % N, j, 1)]*dE + iE[(nu, s)], iA[(a, i)]] += np.sqrt(bw[a, nu])*t[j*p[nu]+s, i]
    return T, ts
UA = np.diag([w**a for (a, i) in A]); UB = np.diag([w**b for (b, j, s) in Bl]); UE = np.diag([w**(-nu) for (nu, s) in El])
UBE = np.kron(UB, UE)
assert np.allclose(V0 @ UA, UBE @ V0)
T1, t1 = family(); T2, t2 = family()
for T in (T1, T2):
    assert np.allclose(T.conj().T @ T, np.eye(dA)) and np.allclose(T @ UA, UBE @ T) and np.allclose(V0.conj().T @ T, 0)
# span dimension
S = np.array([family()[0].ravel() for _ in range(m + 5)]); assert np.linalg.matrix_rank(S, tol=1e-8) == m
# separation formula
psi = np.zeros((dA, dA), complex)
for n_, (a, i) in enumerate(A): psi[n_, n_] = np.sqrt(sig[n_])          # (sqrt(sigma) (x) I)|Omega> as matrix A x A*
def out(V):   # Choi-type output on B (x) A*, E traced
    X = (V @ psi).reshape(dB, dE, dA); return np.einsum('xey,uev->xyuv', X, X.conj()).reshape(dB*dA, dB*dA)
def cross(V, Tm):
    X = (V @ psi).reshape(dB, dE, dA); Y = (Tm @ psi).reshape(dB, dE, dA); return np.einsum('xey,uev->xyuv', X, Y.conj()).reshape(dB*dA, dB*dA)
Xd = cross(V0, T1) - cross(V0, T2); lhs = np.linalg.svd(Xd, compute_uv=False).sum()
f = 0.0
for nu in range(N):
    if p[nu] == 0: continue
    rows = []
    for a in range(N):
        if (a, nu) not in t1: continue
        D = (t1[(a, nu)] - t2[(a, nu)]).reshape(h[(a+nu) % N], p[nu], q[a])     # [j, s, i]
        rows.append(np.sqrt(pi[a, nu]/q[a])*D.transpose(0, 2, 1).reshape(-1, p[nu]))  # rows (j, i), cols s
    Y = np.vstack(rows); assert Y.shape == (p[nu], p[nu]); f += np.sqrt(beta[nu]/p[nu])*np.linalg.svd(Y, compute_uv=False).sum()
assert abs(lhs - f) < 1e-8, (lhs, f)
eps = 0.3; Va = np.sqrt(1-eps**2)*V0 + eps*T1; Vb = np.sqrt(1-eps**2)*V0 + eps*T2
tn = np.linalg.svd(out(Va) - out(Vb), compute_uv=False).sum(); assert tn >= 2*eps*np.sqrt(1-eps**2)*f - 1e-9
print(f"N={N} seed={seed} q={q.tolist()} r={r.tolist()} m={m} f={f:.4f} tn/(2eps)={tn/(2*eps):.4f} all checks passed")
