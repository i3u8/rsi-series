"""Theorem 9 (no output split) for the non-abelian Frobenius group G = Z_7 x| Z_3 (irreps 1, 1', 1'', 3, 3bar).
A = sum_l P_l (x) C^{q_l}, O = sum_mu P_mu (x) C^{r_mu} (O may be irreducible), E = sum_nu P_nu^* (x) C^{f_nu},
f_nu = mult of nu in O (x) A^*. Intertwiners by group averaging (no Clebsch-Gordan tables).
Asserts: k_l (from intertwiners) = M_l (characters) and sum q k = D = sum f^2; A^*-marginal of the tilted Choi vector
is w_l/(d_l q_l) per sector with w_l = q_l k_l/D; V0 covariant isometry; (H) <=> isometries t_l into S_l^perp exist;
T covariant isometry, V0^dag T = 0, span rank = D'' = sum q (k - q); separation inequality on psi; H = sum_nu Pi_nu H Pi_nu;
EXACT E||Pi_nu H Pi_nu||_2^2 = 4 beta_nu^2/(f_nu d_nu) (Haar second moments), i.e. E||Y_nu||_2^2 = 2 beta_nu and
E Tr((W Y^dag)^2) = 0 together with the block formula; prints ||H||_1 over seeds and moment ratios.
Run: python nosplit_nonabelian.py [samples]"""
import sys, numpy as np
S = int(sys.argv[1]) if len(sys.argv) > 1 else 60
z, om = np.exp(2j*np.pi/7), np.exp(2j*np.pi/3)
gens = [(np.eye(1), om**j*np.eye(1)) for j in range(3)]
for s in (1, -1):
    a3 = np.diag([z**s, z**(2*s), z**(4*s)])
    b3 = next(Pm for Pm in (np.roll(np.eye(3), 1, 0), np.roll(np.eye(3), -1, 0)) if np.allclose(Pm @ a3 @ Pm.T, a3 @ a3))
    gens.append((a3, b3.astype(complex)))
R = [[np.linalg.matrix_power(ga, x) @ np.linalg.matrix_power(gb, y) for x in range(7) for y in range(3)] for ga, gb in gens]
nG, nI = 21, 5; dims = [r[0].shape[0] for r in R]
chi = np.array([[np.trace(M) for M in r] for r in R])
assert np.allclose(chi @ chi.conj().T / nG, np.eye(nI))
mult = lambda ch: np.rint(np.real(chi.conj() @ ch)/nG).astype(int)
NAMES = ["1", "1'", "1''", "3", "3b"]

def bd(blocks):
    n = sum(b.shape[0] for b in blocks); M = np.zeros((n, n), complex); o = 0
    for b in blocks: M[o:o+b.shape[0], o:o+b.shape[0]] = b; o += b.shape[0]
    return M
def rep(m): return [bd([np.kron(R[l][g], np.eye(m[l])) for l in range(nI) if m[l]]) for g in range(nG)]
def homs(X, nu):  # orthonormal isometric intertwiners P_nu -> X
    P = sum(np.kron(X[g], R[nu][g].conj()) for g in range(nG))/nG
    ev, U = np.linalg.eigh((P + P.conj().T)/2); vs = U[:, ev > 0.5]
    Fs = [np.sqrt(dims[nu])*v.reshape(X[0].shape[0], dims[nu]) for v in vs.T]
    for F in Fs:
        assert np.allclose(F.conj().T @ F, np.eye(dims[nu])) and all(np.allclose(X[g] @ F, F @ R[nu][g]) for g in range(nG))
    return Fs
kr = lambda X, Y: [np.kron(x, y) for x, y in zip(X, Y)]
cj = lambda X: [x.conj() for x in X]
tn = lambda M: np.linalg.svd(M, compute_uv=False).sum()

def run(q, r, rng, label):
    q, r = np.array(q), np.array(r)
    chA, chO = q @ chi, r @ chi
    f = mult(chO*chA.conj()); M = mult(chA*chO.conj()*chO); D = int((f**2).sum())
    assert D == int((q*M).sum())                                     # D_G = sum m M = sum f^2
    Dpp = int((q*(M - q)).sum()); H_ok = all(M[l] >= 2*q[l] for l in range(nI) if q[l])
    head = f"[{label}] q={q.tolist()} r={r.tolist()} f={f.tolist()} M={M.tolist()} D={D} D''={Dpp}"
    if not H_ok:
        bad = [NAMES[l] for l in range(nI) if q[l] and M[l] < 2*q[l]]
        print(head + f"  (H) FAILS at {bad}: n_l = M_l - q_l < q_l, no isometry Q_l -> S_l^perp; skipped"); return None
    RA, RO = rep(q), rep(r); dA, dO = RA[0].shape[0], RO[0].shape[0]
    iot = [homs(kr(RO, cj(RA)), nu) for nu in range(nI)]; assert [len(x) for x in iot] == f.tolist()
    Eoff = np.concatenate([[0], np.cumsum([dims[nu]*f[nu] for nu in range(nI)])]); dE = int(Eoff[-1])
    RE = [bd([np.kron(R[nu][g].conj(), np.eye(f[nu])) for nu in range(nI) if f[nu]]) for g in range(nG)]
    eidx = lambda nu, a, k: Eoff[nu] + a*f[nu] + k
    beta = f**2/D
    Psi = np.zeros((dO, dA, dE), complex)                                # O (x) A^* (x) E
    for nu in range(nI):
        for k, F in enumerate(iot[nu]):
            Fr = F.reshape(dO, dA, dims[nu])
            for a in range(dims[nu]): Psi[:, :, eidx(nu, a, k)] += np.sqrt(beta[nu]/(dims[nu]*f[nu]))*Fr[:, :, a]
    assert np.isclose(np.linalg.norm(Psi), 1)
    sigA = np.einsum('xae,xbe->ab', Psi, Psi.conj())
    Aoff = np.concatenate([[0], np.cumsum([dims[l]*q[l] for l in range(nI)])])
    w = q*M/D; sig = np.concatenate([[w[l]/(dims[l]*q[l])]*(dims[l]*q[l]) for l in range(nI) if q[l]])
    assert np.allclose(sigA, np.diag(sig))                               # scalar per sector, w_l = q_l k_l / D
    V0 = (Psi.transpose(0, 2, 1)/np.sqrt(sig)).reshape(dO*dE, dA); ROE = kr(RO, RE)
    assert np.allclose(V0.conj().T @ V0, np.eye(dA)) and all(np.allclose(V0 @ RA[g], ROE[g] @ V0) for g in range(nG))
    # K_l = Hom_G(P_l, O (x) E) = sum_nu Hom_G(P_l, O (x) P_nu^*) (x) C^{f_nu}
    J = {}
    for l in range(nI):
        if not q[l]: continue
        Js = []
        for nu in range(nI):
            for ph in homs(kr(RO, cj(R[nu])), l):                       # O (x) P_nu^* , index (o, a)
                phr = ph.reshape(dO, dims[nu], dims[l])
                for k in range(f[nu]):
                    Jm = np.zeros((dO, dE, dims[l]), complex)
                    for a in range(dims[nu]): Jm[:, eidx(nu, a, k), :] = phr[:, a, :]
                    Js.append((nu, Jm.reshape(dO*dE, dims[l])))
        assert len(Js) == M[l]                                          # k_l = M_l ([1] Eq. 94)
        Jmat = np.array([x[1] for x in Js])
        G_ = np.einsum('sxi,txi->st', Jmat.conj(), Jmat)/dims[l]; assert np.allclose(G_, np.eye(M[l]))
        cols = [Aoff[l] + np.arange(dims[l])*q[l] + j for j in range(q[l])]
        v = np.array([[np.vdot(Jmat[s][:, 0], V0[:, cols[j][0]]) for j in range(q[l])] for s in range(M[l])])
        for j in range(q[l]): assert np.allclose(sum(v[s, j]*Jmat[s] for s in range(M[l])), V0[:, cols[j]])
        assert np.allclose(v.conj().T @ v, np.eye(q[l]))
        nus = np.array([x[0] for x in Js])
        for nu in range(nI):   # tr(P_nu P_S) = q F f / k
            F_ln = len(homs(kr(RO, cj(R[nu])), l))                  # F_{l nu} = mult of l in O (x) P_nu^*
            assert np.isclose(np.linalg.norm(v[nus == nu])**2, q[l]*F_ln*f[nu]/M[l])
        J[l] = (Jmat, cols, v, nus)
    def family():
        T = np.zeros((dO*dE, dA), complex)
        for l, (Jmat, cols, v, nus) in J.items():
            P = np.eye(M[l]) - v @ v.conj().T; x = P @ (rng.normal(size=(M[l], q[l])) + 1j*rng.normal(size=(M[l], q[l])))
            U_, s_, Wh = np.linalg.svd(x, full_matrices=False); t = U_ @ Wh       # polar part: Haar isometry into S^perp
            for j in range(q[l]): T[:, cols[j]] = np.einsum('s,sxi->xi', t[:, j], Jmat)
        return T
    T1, T2 = family(), family()
    for T in (T1, T2):
        assert np.allclose(T.conj().T @ T, np.eye(dA)) and np.allclose(V0.conj().T @ T, 0)
        assert all(np.allclose(T @ RA[g], ROE[g] @ T) for g in range(nG))
    if Dpp <= 400:
        Sm = np.array([(family() - family()).ravel() for _ in range(Dpp + 5)]); assert np.linalg.matrix_rank(Sm, tol=1e-8) == Dpp
    psi = np.diag(np.sqrt(sig)).astype(complex)
    def trE(X, Y):
        X = (X @ psi).reshape(dO, dE, dA); Y = (Y @ psi).reshape(dO, dE, dA)
        return np.einsum('xey,uev->xyuv', X, Y.conj()).reshape(dO*dA, dO*dA)
    # nu-isotypic projectors of O (x) R, R carrying conj(R_A)
    ROR = kr(RO, cj(RA))
    Pi = [dims[nu]/nG*sum(np.conj(chi[nu][g])*ROR[g] for g in range(nG)) for nu in range(nI)]
    assert np.allclose(sum(Pi), np.eye(dO*dA))
    # exact second moments: E||Pi H Pi||^2 = 4 sum_l (1/n_l) sum_{b in S^perp basis, j} ||Pi Z(e_{b,j}) Pi||^2
    EH2 = np.zeros(nI)
    for l, (Jmat, cols, v, nus) in J.items():
        n_l = M[l] - q[l]; Bp = np.linalg.svd(np.eye(M[l]) - v @ v.conj().T)[0][:, :n_l]
        for b in Bp.T:
            for j in range(q[l]):
                X = np.zeros((dO*dE, dA), complex); X[:, cols[j]] = np.einsum('s,sxi->xi', b, Jmat)
                Zb = trE(V0, X)
                for nu in range(nI): EH2[nu] += 4/n_l*np.linalg.norm(Pi[nu] @ Zb @ Pi[nu])**2
    tgt = np.array([4*beta[nu]**2/(f[nu]*dims[nu]) if f[nu] else 0 for nu in range(nI)])
    assert np.allclose(EH2, tgt), (EH2, tgt)
    eps = 0.05; fH, aa, op = [], [], []
    for _ in range(S):
        T1, T2 = family(), family()
        Z = trE(V0, T1) - trE(V0, T2); H = Z + Z.conj().T
        Hs = [Pi[nu] @ H @ Pi[nu] for nu in range(nI)]; assert np.allclose(sum(Hs), H)
        fH.append(tn(H)); assert np.isclose(fH[-1], sum(tn(x) for x in Hs))
        aa.append([np.linalg.norm(x)**2 for x in Hs])
        op.append([np.linalg.norm(x, 2)**2*dims[nu]**2*f[nu]/beta[nu]*D/f[nu] if f[nu] else 0 for nu, x in enumerate(Hs)])
        Va = np.sqrt(1-eps**2)*V0 + eps*T1; Vb = np.sqrt(1-eps**2)*V0 + eps*T2
        out = tn(trE(Va, Va) - trE(Vb, Vb)); assert out >= eps*np.sqrt(1-eps**2)*fH[-1] - 2*eps**2 - 1e-9
    aa, op, fH = np.array(aa), np.array(op), np.array(fH); nz = f > 0
    C1 = (aa[:, nz]**2).mean(0)/aa[:, nz].mean(0)**2           # E a^2/(E a)^2 per block
    C2 = op[:, nz].mean(0)                                     # E||h~_nu||_op^2 D/f_nu (>= 4 E||Y||_op^2-type proxy)
    print(head + f"  (H) ok; covariance, isometries, V0^dag T=0, span, exact E||H_nu||^2 ok;\n"
          f"     ||H||_1 mean {fH.mean():.3f} sd {fH.std():.3f} min {fH.min():.3f} over {S}; C1 max {C1.max():.2f}; "
          f"E||h_nu||_op^2 D/f max {C2.max():.2f}")
    return fH.min()

rng = np.random.default_rng(1)
cases = [([0, 0, 0, 1, 0], [0, 0, 0, 1, 0], "O=3 irreducible, A=3"),
         ([0, 0, 0, 2, 0], [0, 0, 0, 1, 0], "O=3 irreducible, A=3 x C^2"),
         ([0, 0, 0, 3, 0], [0, 0, 0, 1, 0], "O=3 irreducible, A=3 x C^3"),
         ([1, 0, 0, 1, 1], [0, 0, 0, 1, 0], "O=3 irreducible, A=1+3+3b"),
         ([0, 1, 0, 0, 0], [0, 0, 0, 1, 0], "O=3 irreducible, A=1'"),
         ([2, 1, 0, 0, 0], [0, 0, 0, 1, 0], "O=3 irreducible, A=2x1+1' (expect H fails)"),
         ([0, 0, 0, 0, 0+1], [0, 1, 0, 0, 1], "O=1'+3b reducible, A=3b")]
for i in range(4):
    q = rng.integers(0, 2, nI); r = rng.integers(0, 2, nI); q[3] = max(q[3], 1); r[4] = max(r[4], 1)
    cases.append((q.tolist(), r.tolist(), f"random {i}"))
for q, r, lab in cases: run(q, r, rng, lab)
print("all asserts passed")
