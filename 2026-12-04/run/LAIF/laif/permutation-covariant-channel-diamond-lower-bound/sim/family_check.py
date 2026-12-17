"""Check of the covariant hard family (Lemmas 3 and 4 of the README) for d = 2, k = 2, 3.

For S_k acting on (C^d)^{(x)k} (d = 2, k = 2, 3) it builds W0, W1, E = sum_nu P_nu (x) C^{p_nu}, the tilted
V0, random family members T, T', and asserts
  (1) V0, T are covariant isometries with orthogonal images,
  (2) the E-marginal of (V0 (x) I)|psi> is omega_beta,
  (3) ||X_T - X_T'||_1 = sum_nu sqrt(beta_nu / n_nu) ||Y_nu||_1  (Lemma 4; Specht dimensions cancel),
  (4) ||(E_U - E_U')(psi)||_1 >= 2 eps sqrt(1 - eps^2) ||X_T - X_T'||_1  (Lemma 4, block bound),
  (5) m = sum_nu p_nu^2.
Run: python family_check.py [k]
"""
import itertools
import sys
import numpy as np

rng = np.random.default_rng(7)
d = 2
k = int(sys.argv[1]) if len(sys.argv) > 1 else 3
G = list(itertools.permutations(range(k)))


def perm_tensor(g):
    """Permutation of the k tensor factors of (C^d)^{(x)k}."""
    dim = d ** k
    M = np.zeros((dim, dim))
    for idx in itertools.product(range(d), repeat=k):
        out = [0] * k
        for pos in range(k):
            out[g[pos]] = idx[pos]
        M[np.ravel_multi_index(out, (d,) * k), np.ravel_multi_index(idx, (d,) * k)] = 1
    return M


def sign(g):
    s = 1
    for i in range(k):
        for j in range(i + 1, k):
            if g[i] > g[j]:
                s = -s
    return s


def perm_mat(g):
    M = np.zeros((k, k))
    for i in range(k):
        M[g[i], i] = 1
    return M


# real orthogonal irreps of S_k for k = 2, 3
irreps = {"triv": [np.eye(1) for g in G], "sign": [sign(g) * np.eye(1) for g in G]}
if k == 3:
    # standard rep: complement of (1,1,1) in the permutation rep
    Q, _ = np.linalg.qr(np.column_stack([np.ones(3), [1, -1, 0], [1, 1, -2]]))
    Bs = Q[:, 1:]
    irreps["std"] = [Bs.T @ perm_mat(g) @ Bs for g in G]
names = list(irreps)
dimP = {nu: irreps[nu][0].shape[0] for nu in names}
for nu in names:  # homomorphism check on a few products
    for a in range(len(G)):
        for b in range(len(G)):
            gb = tuple(G[a][G[b][i]] for i in range(k))
            assert np.allclose(irreps[nu][a] @ irreps[nu][b], irreps[nu][G.index(gb)])


def isotypic(rep, nu):
    """Isometry J of shape (dimV, d_nu, mult) with rep(g) J[:, i, a] = sum_i' D(g)[i', i] J[:, i', a]."""
    D = irreps[nu]
    dn = dimP[nu]
    p = [sum(D[g][i, 0] * rep[g] for g in range(len(G))) * dn / len(G) for i in range(dn)]
    U, s, _ = np.linalg.svd(p[0])
    mult = int(np.sum(s > 1e-9))
    basis = U[:, :mult]
    J = np.stack([p[i] @ basis for i in range(dn)], axis=1)
    if mult:
        flat = J.reshape(J.shape[0], -1)
        assert np.allclose(flat.conj().T @ flat, np.eye(dn * mult), atol=1e-9)
    return J


repA = [perm_tensor(g) for g in G]
dA = d ** k
JA = {lam: isotypic(repA, lam) for lam in names}
q = {lam: JA[lam].shape[2] for lam in names}
h = {lam: q[lam] // 2 for lam in names}
# W0, W1: first / second h_mu multiplicity vectors of each isotypic component of B
W = []
for half in (0, 1):
    cols = [JA[mu][:, :, half * h[mu]:(half + 1) * h[mu]].reshape(dA, -1) for mu in names if h[mu]]
    W.append(np.concatenate(cols, axis=1))
W0, W1 = W
assert np.allclose(W0.T @ W1, 0)
repW = [[Wi.T @ repA[g] @ Wi for g in range(len(G))] for Wi in (W0, W1)]

# P_{lam nu} = mult of P_lam in W1 (x) P_nu, with explicit intertwiners
JT, P = {}, {}
for nu in names:
    rep = [np.kron(repW[1][g], irreps[nu][g]) for g in range(len(G))]
    for lam in names:
        JT[lam, nu] = isotypic(rep, lam)
        P[lam, nu] = JT[lam, nu].shape[2]
p = {nu: sum(q[lam] * P[lam, nu] for lam in names) for nu in names}
nus = [nu for nu in names if p[nu]]
lams = [lam for lam in names if q[lam]]
m = sum(p[nu] ** 2 for nu in nus)
beta = {nu: p[nu] ** 2 / m for nu in nus}
w = {lam: sum(p[nu] * P[lam, nu] * q[lam] for nu in nus) / m for lam in lams}
b = {(lam, nu): p[nu] * P[lam, nu] * q[lam] / (m * w[lam]) for lam in lams for nu in nus}
assert abs(sum(w.values()) - 1) < 1e-12 and all(v > 0 for v in w.values())
for nu in nus:
    assert abs(sum(w[lam] * b[lam, nu] for lam in lams) - beta[nu]) < 1e-12

# environment E = sum_nu P_nu (x) C^{p_nu}
offE, dE = {}, 0
for nu in nus:
    offE[nu] = dE
    dE += dimP[nu] * p[nu]
repE = []
for g in range(len(G)):
    M = np.zeros((dE, dE))
    for nu in nus:
        sl = slice(offE[nu], offE[nu] + dimP[nu] * p[nu])
        M[sl, sl] = np.kron(irreps[nu][g], np.eye(p[nu]))
    repE.append(M)
assert dE == W1.shape[1] * dA

sigma = sum(w[lam] / (dimP[lam] * q[lam]) * (JA[lam].reshape(dA, -1) @ JA[lam].reshape(dA, -1).T) for lam in lams)
ev, evec = np.linalg.eigh(sigma)
sqs = evec @ np.diag(np.sqrt(ev)) @ evec.T
isqs = evec @ np.diag(1 / np.sqrt(ev)) @ evec.T

# V0: Psi0 = sum_nu sqrt(beta_nu) |Omega_nu>, Omega_nu maximally entangled between E_nu and (W0 (x) A*)_nu
Psi0 = np.zeros((W0.shape[1], dE, dA))
for nu in nus:
    rep = [np.kron(repW[0][g], repA[g]) for g in range(len(G))]
    J0 = isotypic(rep, nu)
    assert J0.shape[2] == p[nu]
    for i in range(dimP[nu]):
        for a in range(p[nu]):
            e = offE[nu] + i * p[nu] + a
            Psi0[:, e, :] += np.sqrt(beta[nu] / (dimP[nu] * p[nu])) * J0[:, i, a].reshape(W0.shape[1], dA)
K0 = np.einsum("xw,wea->xea", W0, Psi0)            # (B, E, A) = V0 sqrt(sigma)
V0 = np.einsum("xea,ac->xec", K0, isqs)
V0m = V0.reshape(dA * dE, dA)
assert np.allclose(V0m.T @ V0m, np.eye(dA), atol=1e-9)
for g in range(len(G)):
    assert np.allclose(np.kron(repA[g], repE[g]) @ V0m, V0m @ repA[g], atol=1e-9)
rhoE = np.einsum("xea,xfa->ef", K0, K0)
omega = np.zeros((dE, dE))
for nu in nus:
    sl = slice(offE[nu], offE[nu] + dimP[nu] * p[nu])
    omega[sl, sl] = beta[nu] / (dimP[nu] * p[nu]) * np.eye(dimP[nu] * p[nu])
assert np.allclose(rhoE, omega, atol=1e-10)


def haar_isometry(N, r):
    Z = rng.normal(size=(N, r)) + 1j * rng.normal(size=(N, r))
    Qm, R = np.linalg.qr(Z)
    return Qm * (np.diag(R) / abs(np.diag(R)))


def sample():
    """Family member: blocks t[lam, nu] : Q_lam -> C^{P} (x) C^{n_nu} (Haar isometries) and the operator T."""
    t = {}
    T = np.zeros((dA, dE, dA), dtype=complex)
    for lam in lams:
        for nu in nus:
            if P[lam, nu] == 0:
                continue
            t[lam, nu] = haar_isometry(P[lam, nu] * p[nu], q[lam]).reshape(P[lam, nu], p[nu], q[lam])
            J = JT[lam, nu].reshape(W1.shape[1], dimP[nu], dimP[lam], P[lam, nu])   # (W1, P_nu, i, c)
            blk = np.einsum("wnic,cja,xia->wnjx", J, t[lam, nu], JA[lam])          # (W1, P_nu, C^n, A)
            blk = np.einsum("xw,wnja->xnja", W1, blk).reshape(dA, dimP[nu] * p[nu], dA)
            T[:, offE[nu]:offE[nu] + dimP[nu] * p[nu], :] += np.sqrt(b[lam, nu]) * blk
    Tm = T.reshape(dA * dE, dA)
    assert np.allclose(Tm.conj().T @ Tm, np.eye(dA), atol=1e-9)
    assert np.allclose(V0m.T @ Tm, 0, atol=1e-9)
    for g in range(len(G)):
        assert np.allclose(np.kron(repA[g], repE[g]) @ Tm, Tm @ repA[g], atol=1e-9)
    return t, T


def tnorm(M):
    return np.linalg.svd(M, compute_uv=False).sum()


def f_pred(t1, t2):
    tot = 0.0
    for nu in nus:
        rows = []
        for lam in lams:
            if P[lam, nu] == 0:
                continue
            Dl = t1[lam, nu] - t2[lam, nu]                       # (c, j, a)
            rows.append(np.sqrt(w[lam] * b[lam, nu] / q[lam]) * Dl.transpose(0, 2, 1).reshape(-1, p[nu]))
        tot += np.sqrt(beta[nu] / p[nu]) * tnorm(np.concatenate(rows, axis=0))
    return tot


def out_state(V):
    Kp = np.einsum("xea,ac->xec", V, sqs)                        # (B, E, R)
    return np.einsum("xea,yec->xayc", Kp, Kp.conj()).reshape(dA * dA, dA * dA)


eps = 0.05
vals = []
for trial in range(6):
    t1, T1 = sample()
    t2, T2 = sample()
    KT = np.einsum("xea,ac->xec", T1 - T2, sqs)
    X = np.einsum("xea,yec->xayc", K0, KT.conj()).reshape(dA * dA, dA * dA)
    fx, fp = tnorm(X), f_pred(t1, t2)
    assert abs(fx - fp) < 1e-8, (fx, fp)
    diff = out_state(np.sqrt(1 - eps ** 2) * V0 + eps * T1) - out_state(np.sqrt(1 - eps ** 2) * V0 + eps * T2)
    lhs = tnorm(diff)
    assert lhs >= 2 * eps * np.sqrt(1 - eps ** 2) * fx - 1e-9
    vals.append((fx, lhs / (2 * eps)))
print("k =", k, "q =", q, "p =", p, "m =", m, "dim E =", dE)
print("f = ||X - X'||_1 (formula verified):", np.round([v[0] for v in vals], 4))
print("||(E_U - E_U')(psi)||_1 / (2 eps):  ", np.round([v[1] for v in vals], 4))
print("all checks passed")
