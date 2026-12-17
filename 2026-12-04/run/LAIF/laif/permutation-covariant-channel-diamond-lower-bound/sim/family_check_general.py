"""Extension of family_check.py to general d, k (generic real irreps of S_k from the regular
representation, random choice of the subspaces Q^0_mu, Q^1_mu). Asserts Lemma 3, Lemma 4, m = sum p_nu^2,
D = sum f_nu^2 = C(k + d^4 - 1, d^4 - 1), the Lemma 7 inequalities, and f <= 2 with f > 0.
Run: python family_check_general.py d k [seed]
"""
import itertools
import math
import sys
import numpy as np

d, k = int(sys.argv[1]), int(sys.argv[2])
rng = np.random.default_rng(int(sys.argv[3]) if len(sys.argv) > 3 else 7)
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


def compose(a, b):
    return tuple(a[b[i]] for i in range(k))


def cycles(g):
    seen, c = set(), 0
    for i in range(k):
        if i not in seen:
            c += 1
            while i not in seen:
                seen.add(i)
                i = g[i]
    return c


# real orthogonal irreps of S_k: eigenspaces of a random symmetric element of the commutant of the regular rep
nG = len(G)
gi = {g: i for i, g in enumerate(G)}
reg = np.zeros((nG, nG, nG))
for a in range(nG):
    for b in range(nG):
        reg[a, gi[compose(G[a], G[b])], b] = 1
R0 = rng.normal(size=(nG, nG))
R0 = R0 + R0.T
C0 = sum(reg[a] @ R0 @ reg[a].T for a in range(nG)) / nG
ev0, evec0 = np.linalg.eigh(C0)
irreps, chars = {}, []
i0 = 0
while i0 < nG:
    j0 = i0
    while j0 < nG and abs(ev0[j0] - ev0[i0]) < 1e-8:
        j0 += 1
    Bs = evec0[:, i0:j0]
    D = [Bs.T @ reg[a] @ Bs for a in range(nG)]
    ch = np.array([np.trace(x) for x in D])
    assert abs(ch @ ch / nG - 1) < 1e-8, "eigenspace not irreducible"
    if not any(np.allclose(ch, c2, atol=1e-6) for c2 in chars):
        chars.append(ch)
        irreps["r%d_%d" % (len(chars), j0 - i0)] = D
    i0 = j0
names = list(irreps)
assert sum(irreps[nu][0].shape[0] ** 2 for nu in names) == nG
dimP = {nu: irreps[nu][0].shape[0] for nu in names}
for nu in names:
    for a in range(nG):
        for b in range(0, nG, 7):
            assert np.allclose(irreps[nu][a] @ irreps[nu][b], irreps[nu][gi[compose(G[a], G[b])]])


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


def covariant(V):
    for g in range(0, len(G), max(1, len(G) // 12)):
        L = np.einsum("xy,ef,yfa->xea", repA[g], repE[g], V)
        if not np.allclose(L, np.einsum("xea,ac->xec", V, repA[g]), atol=1e-9):
            return False
    return True


repA = [perm_tensor(g) for g in G]
dA = d ** k
JA = {lam: isotypic(repA, lam) for lam in names}
for lam in names:  # random orthonormal multiplicity basis, so Q^0, Q^1 are random
    if JA[lam].shape[2]:
        JA[lam] = JA[lam] @ np.linalg.qr(rng.normal(size=(JA[lam].shape[2],) * 2))[0]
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

# Lemma 7 counts
chi = {nu: np.array([np.trace(x) for x in irreps[nu]]) for nu in names}
cyc = np.array([cycles(g) for g in G])
fmul = {nu: int(round(chi[nu] @ (float(d) ** (2 * cyc)) / nG)) for nu in names}
Dpar = sum(v ** 2 for v in fmul.values())
assert Dpar == math.comb(k + d ** 4 - 1, d ** 4 - 1)
rect = [mu for mu in names if q[mu] == 1]
assert len(rect) == (1 if k % d == 0 else 0)
chiA = float(d) ** cyc
emul = {nu: sum(int(round((chi[nu] * chi[mu] * chiA).sum() / nG)) for mu in rect) for nu in names}
for nu in names:
    assert 3 * p[nu] >= fmul[nu] - emul[nu] and 2 * p[nu] <= fmul[nu]
srect = sum(emul[nu] * fmul[nu] for nu in names)
if rect:
    assert srect <= math.comb(k // d + d ** 3 - 1, d ** 3 - 1) ** d
assert 9 * m >= Dpar - 2 * srect and 4 * m <= Dpar
for lam in lams:
    for nu in nus:
        if P[lam, nu]:
            assert P[lam, nu] * p[nu] >= q[lam]

sigma = sum(w[lam] / (dimP[lam] * q[lam]) * (JA[lam].reshape(dA, -1) @ JA[lam].reshape(dA, -1).T) for lam in lams)
ev, evec = np.linalg.eigh(sigma)
sqs = evec @ np.diag(np.sqrt(ev)) @ evec.T
isqs = evec @ np.diag(1 / np.sqrt(ev)) @ evec.T

# V0: Psi0 = sum_nu sqrt(beta_nu) |Omega_nu>, Omega_nu maximally entangled between E_nu and (W0 (x) A*)_nu
Psi0 = np.zeros((W0.shape[1], dE, dA))
rep0 = [np.kron(repW[0][g], repA[g]) for g in range(len(G))]
for nu in nus:
    J0 = isotypic(rep0, nu)
    assert J0.shape[2] == p[nu]
    for i in range(dimP[nu]):
        for a in range(p[nu]):
            e = offE[nu] + i * p[nu] + a
            Psi0[:, e, :] += np.sqrt(beta[nu] / (dimP[nu] * p[nu])) * J0[:, i, a].reshape(W0.shape[1], dA)
K0 = np.einsum("xw,wea->xea", W0, Psi0)            # (B, E, A) = V0 sqrt(sigma)
V0 = np.einsum("xea,ac->xec", K0, isqs)
V0m = V0.reshape(dA * dE, dA)
assert np.allclose(V0m.T @ V0m, np.eye(dA), atol=1e-9)
assert covariant(V0)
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
    assert covariant(T)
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
for trial in range(3):
    t1, T1 = sample()
    t2, T2 = sample()
    KT = np.einsum("xea,ac->xec", T1 - T2, sqs)
    X = np.einsum("xea,yec->xayc", K0, KT.conj()).reshape(dA * dA, dA * dA)
    fx, fp = tnorm(X), f_pred(t1, t2)
    assert abs(fx - fp) < 1e-7, (fx, fp)
    assert 1 / 216 < fx <= 2 + 1e-9
    diff = out_state(np.sqrt(1 - eps ** 2) * V0 + eps * T1) - out_state(np.sqrt(1 - eps ** 2) * V0 + eps * T2)
    lhs = tnorm(diff)
    assert lhs >= 2 * eps * np.sqrt(1 - eps ** 2) * fx - 1e-9
    vals.append((fx, lhs / (2 * eps)))
print("d =", d, "k =", k, "D =", Dpar, "s_rect =", srect, "maxP =", max(P.values()), "q =", q, "p =", p, "m =", m, "dim E =", dE)
print("f = ||X - X'||_1 (formula verified):", np.round([v[0] for v in vals], 4))
print("||(E_U - E_U')(psi)||_1 / (2 eps):  ", np.round([v[1] for v in vals], 4))
print("all checks passed")
