"""Checks for Theorem 2: (1) tr(Delta Delta') identity, (2) spectrum of Oc*Oc = c_a c_b with multiplicity d_out^2 per ordered
pair, (3) Selberg tail bound P(s >= u) <= exp(-g u) Z_{beta-g}/Z_beta for s = tr(P_W P_W') against sampled subspace pairs."""
import numpy as np, math
rng = np.random.default_rng(11)

def haar_iso(d, r):
    z = rng.normal(size=(d, r)) + 1j * rng.normal(size=(d, r)); q, rr = np.linalg.qr(z)
    return q * (np.diag(rr) / abs(np.diag(rr)))

def herm(n):
    a = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)); return (a + a.conj().T) / 2

def ptrace_out(Y, r, do):
    return np.einsum('aibi->ab', Y.reshape(r, do, r, do))

def proj(Y, r, do):
    return Y - np.kron(ptrace_out(Y, r, do), np.eye(do)) / do

din, r, do = 7, 2, 3
W, W2 = haar_iso(din, r), haar_iso(din, r)
G, G2 = proj(herm(r * do), r, do), proj(herm(r * do), r, do)
assert np.allclose(ptrace_out(G, r, do), 0)
D1 = np.kron(W, np.eye(do)) @ G @ np.kron(W, np.eye(do)).conj().T / din
D2 = np.kron(W2, np.eye(do)) @ G2 @ np.kron(W2, np.eye(do)).conj().T / din
O = W.conj().T @ W2
lhs = np.trace(D1 @ D2).real
rhs = np.trace(G @ np.kron(O, np.eye(do)) @ G2 @ np.kron(O, np.eye(do)).conj().T).real / din ** 2
assert abs(lhs - rhs) < 1e-12, (lhs, rhs)
# (2) real-linear map Y -> (OO^dag x I) Y (OO^dag x I) on Hermitian matrices, in an orthonormal real basis
n = r * do; basis = []
for i in range(n):
    for j in range(i, n):
        E = np.zeros((n, n), complex)
        if i == j: E[i, i] = 1; basis.append(E)
        else:
            E[i, j] = E[j, i] = 1 / math.sqrt(2); basis.append(E.copy())
            E = np.zeros((n, n), complex); E[i, j] = 1j / math.sqrt(2); E[j, i] = -1j / math.sqrt(2); basis.append(E)
B = np.kron(O @ O.conj().T, np.eye(do))
Mt = np.array([[np.trace(Bi @ B @ Bj @ B).real for Bj in basis] for Bi in basis])
ev = np.sort(np.linalg.eigvalsh((Mt + Mt.T) / 2))
c = np.linalg.eigvalsh(O @ O.conj().T)
pred = np.sort(np.concatenate([[c[a] * c[b]] * do * do for a in range(r) for b in range(r)]))
assert np.allclose(ev, pred, atol=1e-10)
# (3) Selberg tail
def log_ratio(beta, g, r):
    return sum(math.lgamma(beta - g + j + 1) + math.lgamma(beta + r + j + 1) - math.lgamma(beta + j + 1) - math.lgamma(beta - g + r + j + 1) for j in range(r))
for din, r in [(12, 2), (20, 3), (30, 4)]:
    beta = din - 2 * r; g = 0.75 * beta
    s = np.array([np.linalg.norm(haar_iso(din, r).conj().T @ haar_iso(din, r)) ** 2 for _ in range(20000)])
    for u in [0.5, 1.0, 1.5, 2.0]:
        if u > r: continue
        emp = np.mean(s >= u); bnd = math.exp(-g * u + log_ratio(beta, g, r))
        assert log_ratio(beta, g, r) <= g * r * r / (beta - g + 1) + 1e-9
        print(f"din={din} r={r} u={u}: empirical {emp:.2e} <= bound {min(bnd,1):.2e}")
        assert emp <= bnd + 3 * math.sqrt(max(emp, 1e-4) / 20000)
print("ok")
