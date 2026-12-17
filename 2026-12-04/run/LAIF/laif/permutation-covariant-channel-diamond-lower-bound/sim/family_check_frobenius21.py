"""Check of the covariant hard family (Theorem 8 construction) for the non-abelian Frobenius group
G = Z_7 x| Z_3 (order 21), which has complex (non-self-dual) irreps 1', 1'' and 3, 3bar, and tensor
multiplicities P_{lambda nu} = 2. All intertwiners are computed numerically by group averaging, so no
Clebsch-Gordan tables enter. Asserts: irreps valid; P_{lambda nu} symmetric bookkeeping p_nu = sum q P;
realignment phi -> psi gives sqrt(d_lambda/d_nu) times orthonormal isometric intertwiners; V0 and the
family members are G-covariant isometries with orthogonal images; span dim = m = sum p_nu^2; the
separation identity ||X_T - X_T'||_1 = f and the diamond-type bound on the test input.
Run: python family_check_frobenius21.py seed"""
import sys, numpy as np
seed = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(seed)
z, om = np.exp(2j*np.pi/7), np.exp(2j*np.pi/3)
gens = [(np.eye(1), om**j*np.eye(1)) for j in range(3)]
for s in (1, -1):
    a3 = np.diag([z**s, z**(2*s), z**(4*s)])
    b3 = next(Pm for Pm in (np.roll(np.eye(3), 1, 0), np.roll(np.eye(3), -1, 0))
              if np.allclose(Pm @ a3 @ Pm.T, a3 @ a3))          # b a b^-1 = a^2
    gens.append((a3, b3.astype(complex)))
R = [[np.linalg.matrix_power(ga, x) @ np.linalg.matrix_power(gb, y) for x in range(7) for y in range(3)]
     for ga, gb in gens]
nG, nI = 21, len(R); dims = [r[0].shape[0] for r in R]
chi = np.array([[np.trace(M) for M in r] for r in R])
assert np.allclose(chi @ chi.conj().T / nG, np.eye(nI)) and sum(d*d for d in dims) == nG
dual = [int(np.argmin([abs(chi[j] - chi[i].conj()).sum() for j in range(nI)])) for i in range(nI)]
assert dual != list(range(nI))                                # complex irreps present

def bd(blocks):
    n = sum(b.shape[0] for b in blocks); M = np.zeros((n, n), complex); o = 0
    for b in blocks: M[o:o+b.shape[0], o:o+b.shape[0]] = b; o += b.shape[0]
    return M
def rep(mult):  # sum_lambda P_lambda (x) C^{mult}
    return [bd([np.kron(R[l][g], np.eye(mult[l])) for l in range(nI) if mult[l]]) if sum(mult) else np.zeros((0, 0))
            for g in range(nG)]
def homs(X, nu):  # orthonormal isometric intertwiners P_nu -> X
    P = sum(np.kron(X[g], R[nu][g].conj()) for g in range(nG))/nG
    ev, U = np.linalg.eigh((P + P.conj().T)/2); vs = U[:, ev > 0.5]
    Fs = [np.sqrt(dims[nu])*v.reshape(X[0].shape[0], dims[nu]) for v in vs.T]
    for F in Fs:
        assert np.allclose(F.conj().T @ F, np.eye(dims[nu])) and all(np.allclose(X[g] @ F, F @ R[nu][g]) for g in range(nG))
    return Fs
kr = lambda X, Y: [np.kron(x, y) for x, y in zip(X, Y)]
cj = lambda X: [x.conj() for x in X]

q = rng.integers(0, 3, nI); r = rng.integers(1, 4, nI); h = r // 2
if h.sum() == 0: r[rng.integers(nI)] = 2; h = r // 2
if q.sum() == 0: q[rng.integers(nI)] = 1
RA, RW = rep(q), rep(h); rest = rep(r - 2*h)
RB = [bd([RW[g], RW[g]] + ([rest[g]] if rest[g].size else [])) for g in range(nG)]
dA, dW, dB = RA[0].shape[0], RW[0].shape[0], RB[0].shape[0]
XWA = kr(RW, cj(RA))
iot = [homs(XWA, nu) for nu in range(nI)]; p = np.array([len(x) for x in iot])
Pl = {(l, nu): homs(kr(RW, cj(R[nu])), l) for l in range(nI) for nu in range(nI)}
PP = np.array([[len(Pl[(l, nu)]) for nu in range(nI)] for l in range(nI)])
assert all(p[nu] == sum(q[l]*PP[l, nu] for l in range(nI)) for nu in range(nI))
m = int((p**2).sum()); beta = p**2/m
pi = np.array([[q[l]*PP[l, nu]*p[nu]/m for nu in range(nI)] for l in range(nI)])
wl = pi.sum(1); assert all(wl[l] > 0 for l in range(nI) if q[l] > 0)
bw = pi/np.where(wl[:, None] > 0, wl[:, None], 1)
# realignment: phi: P_l -> W1 (x) P_nu^*  gives psi: P_nu -> W1 (x) P_l^*, psi[(w,i),a] = phi[(w,a),i]
for (l, nu), phs in Pl.items():
    if not phs: continue
    psis = [ph.reshape(dW, dims[nu], dims[l]).transpose(0, 2, 1).reshape(dW*dims[l], dims[nu]) for ph in phs]
    X = kr(RW, cj(R[l]))
    for i, ps in enumerate(psis):
        assert all(np.allclose(X[g] @ ps, ps @ R[nu][g]) for g in range(nG))
        for j, pt in enumerate(psis):
            assert np.allclose(ps.conj().T @ pt, (i == j)*dims[l]/dims[nu]*np.eye(dims[nu]))
# environment E = sum_nu P_nu^* (x) C^{p_nu}, index (nu, a, k)
Eoff = np.concatenate([[0], np.cumsum([dims[nu]*p[nu] for nu in range(nI)])]); dE = int(Eoff[-1])
RE = [bd([np.kron(R[nu][g].conj(), np.eye(p[nu])) for nu in range(nI) if p[nu]]) for g in range(nG)]
eidx = lambda nu, a, k: Eoff[nu] + a*p[nu] + k
Aoff = np.concatenate([[0], np.cumsum([dims[l]*q[l] for l in range(nI)])])
sig = np.concatenate([[wl[l]/(dims[l]*q[l])]*(dims[l]*q[l]) for l in range(nI) if q[l]])
Psi = np.zeros((dW, dA, dE), complex)          # sum_nu sqrt(beta) Omega_nu in W0 (x) A^* (x) E
for nu in range(nI):
    for k, F in enumerate(iot[nu]):
        Fr = F.reshape(dW, dA, dims[nu])
        for a in range(dims[nu]): Psi[:, :, eidx(nu, a, k)] += np.sqrt(beta[nu]/(dims[nu]*p[nu]))*Fr[:, :, a]
V0 = np.zeros((dB, dE, dA), complex); V0[:dW] = Psi.transpose(0, 2, 1)/np.sqrt(sig)
V0 = V0.reshape(dB*dE, dA); RBE = kr(RB, RE)
assert np.allclose(V0.conj().T @ V0, np.eye(dA)) and all(np.allclose(V0 @ RA[g], RBE[g] @ V0) for g in range(nG))
def haar_iso(n, k):
    x = rng.normal(size=(n, k)) + 1j*rng.normal(size=(n, k)); Q, Rr = np.linalg.qr(x); return Q*(np.diag(Rr)/abs(np.diag(Rr)))
def family():
    T = np.zeros((dB, dE, dA), complex); ts = {}
    for l in range(nI):
        for nu in range(nI):
            if q[l] == 0 or PP[l, nu] == 0: continue
            t = haar_iso(PP[l, nu]*p[nu], q[l]); ts[(l, nu)] = t     # rows c = s*p + k
            for s, ph in enumerate(Pl[(l, nu)]):
                phr = ph.reshape(dW, dims[nu], dims[l])               # [w, a, i]
                for k in range(p[nu]):
                    for j in range(q[l]):
                        cols = Aoff[l] + np.arange(dims[l])*q[l] + j
                        for a in range(dims[nu]):
                            T[dW:2*dW, eidx(nu, a, k), cols] += np.sqrt(bw[l, nu])*t[s*p[nu]+k, j]*phr[:, a, :]
    return T.reshape(dB*dE, dA), ts
T1, t1 = family(); T2, t2 = family()
for T in (T1, T2):
    assert np.allclose(T.conj().T @ T, np.eye(dA)) and np.allclose(V0.conj().T @ T, 0)
    assert all(np.allclose(T @ RA[g], RBE[g] @ T) for g in range(nG))
if m <= 700:
    S = np.array([family()[0].ravel() for _ in range(m + 5)]); assert np.linalg.matrix_rank(S, tol=1e-8) == m
psi = np.diag(np.sqrt(sig)).astype(complex)
def cross(V, W):
    X = (V @ psi).reshape(dB, dE, dA); Y = (W @ psi).reshape(dB, dE, dA)
    return np.einsum('xey,uev->xyuv', X, Y.conj()).reshape(dB*dA, dB*dA)
lhs = np.linalg.svd(cross(V0, T1) - cross(V0, T2), compute_uv=False).sum()
f = 0.0
for nu in range(nI):
    if p[nu] == 0: continue
    cols = []
    for l in range(nI):
        if (l, nu) not in t1: continue
        D = (t1[(l, nu)] - t2[(l, nu)]).reshape(PP[l, nu], p[nu], q[l])         # [s, k, j]
        cols.append(np.sqrt(pi[l, nu]/q[l])*D.transpose(1, 0, 2).reshape(p[nu], -1))
    Y = np.hstack(cols); assert Y.shape == (p[nu], p[nu])
    f += np.sqrt(beta[nu]/p[nu])*np.linalg.svd(Y, compute_uv=False).sum()
assert abs(lhs - f) < 1e-7, (lhs, f)
eps = 0.3; Va = np.sqrt(1-eps**2)*V0 + eps*T1; Vb = np.sqrt(1-eps**2)*V0 + eps*T2
def out(V):
    X = (V @ psi).reshape(dB, dE, dA); return np.einsum('xey,uev->xyuv', X, X.conj()).reshape(dB*dA, dB*dA)
tn = np.linalg.svd(out(Va) - out(Vb), compute_uv=False).sum(); assert tn >= 2*eps*np.sqrt(1-eps**2)*f - 1e-9
# dimension bookkeeping (characters): f, e, D_G = sum f^2 = sum_lambda m_lambda M_lambda, p >= (f - e)/3
mult = lambda ch: np.real(chi.conj() @ ch)/nG
chA, chO = q @ chi, r @ chi; chO1 = (r*(r == 1)) @ chi
fv, ev = mult(chO*chA.conj()), mult(chO1*chA.conj()); Mv = mult(chA*chO.conj()*chO)
D, D1 = (fv**2).sum(), (ev*fv).sum()
assert np.isclose(D, (q*Mv).sum()) and all(p >= (fv - ev)/3 - 1e-9)
assert m >= ((fv - ev)**2).sum()/9 - 1e-9 >= (D - 2*D1)/9 - 2e-9
# non-vacuity instance I = O = C[G] (x) C^18: m_G and D_G from characters
reg = np.array(dims); ch = (18*reg) @ chi; chW = (9*reg) @ chi
mG = (mult(chW*ch.conj())**2).sum(); DG = (mult(ch*ch.conj())**2).sum()
assert mG >= 1.8e8 and np.isclose(mG, DG/4)
print(f"seed={seed} dims={dims} dual={dual} q={q.tolist()} r={r.tolist()} p={p.tolist()} maxP={PP.max()} "
      f"m={m} D={D:.0f} D1={D1:.0f} m_G(reg x 18)={mG:.3e} f={f:.4f} tn/(2eps)={tn/(2*eps):.4f} all checks passed")
