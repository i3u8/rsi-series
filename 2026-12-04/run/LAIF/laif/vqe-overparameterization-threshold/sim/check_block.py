"""Checks of the block argument along gradient-flow trajectories (NOTES.md, 'Block argument').
(1) dh/dt = -eta sum_k tr(H_k A) tr(H_k B')  (finite difference)
(2) H_l(t) = R_b Y_l H_l(0) Y_l^dag R_b^dag with ||Y_l - I|| <= eps_l = int ||G_l - G_{l_b}|| dt
(3) ||G_l - G_{l_b}||_op <= c_t ||A||_F / K, report max c_t
(4) |Dev| / (||A||_F ||B'||_F) and the sufficient condition sqrt(h/(4 kappa))."""
import numpy as np, sys
from scipy.stats import unitary_group
from scipy.linalg import expm
def frames(Us, theta, h):
    p = len(theta); d = len(h); Q = [None]*p; Hs = [None]*p
    G = np.eye(d, dtype=complex)          # G = U_p e^{-i th_p H} ... U_{l+1} e^{-i th_{l+1} H}
    for l in range(p-1, -1, -1):
        Ql = G @ Us[l+1]; Q[l] = Ql; Hs[l] = (Ql*h) @ Ql.conj().T
        G = Ql @ np.diag(np.exp(-1j*theta[l]*h))
    return Q, Hs, G                        # G @ U_0 = U(theta)
def main(d, p, K, T=12., dt=0.01, seed=1):
    rng = np.random.default_rng(seed); Us = [unitary_group.rvs(d, random_state=rng) for _ in range(p+1)]
    h = np.array([1.]*(d//2)+[-1.]*(d-d//2)); Z = (h**2).sum()/(d*d-1); eta = 1/(p*Z)
    lam = np.concatenate([[0.], np.linspace(1, 2, d-1)]); M = np.diag(lam).astype(complex); kappa = (lam[-1]-lam[0])/(lam[1]-lam[0])
    Ps = np.zeros((d, d), complex); Ps[0, 0] = 1; theta = rng.uniform(0, 2*np.pi, p); phi = np.zeros(d, complex); phi[0] = 1
    Q0, H0, _ = frames(Us, theta, h); bs = p//K; R = [np.eye(d, dtype=complex) for _ in range(K)]; eps = np.zeros(p)
    worst = dict(c=0., y=0., dh=0., cond=0.); hist = []; pathA = 0.; h0 = None; mono = True; hprev = 0.
    for step in range(int(T/dt)):
        Q, Hs, G = frames(Us, theta, h); psi = G @ Us[0] @ phi; P = np.outer(psi, psi.conj())
        A = 1j*(M@P - P@M); Bp = 1j*(Ps@P - P@Ps)
        ta = np.array([np.trace(Hl@A).real for Hl in Hs]); tb = np.array([np.trace(Hl@Bp).real for Hl in Hs])
        thd = -eta*ta; hh = abs(psi[0])**2; h0 = hh if h0 is None else h0; mono &= hh >= hprev - 1e-9; hprev = hh; nA, nB = np.linalg.norm(A), np.linalg.norm(Bp)
        Gs = np.zeros((p+1, d, d), complex)          # Gs[l] = sum_{k>l} thd_k H_k (index l in 0..p-1), Gs[p] = 0
        for l in range(p-1, -1, -1): Gs[l] = Gs[l+1] + (thd[l+1]*Hs[l+1] if l+1 < p else 0)
        G0 = Gs[0] + thd[0]*Hs[0]                   # generator of psi
        pathA += np.linalg.norm(A)*dt
        dev = eta*(ta*tb).sum() - np.trace(A@Bp).real; rel = abs(dev)/(nA*nB+1e-300)
        if hh < 0.999: worst['cond'] = max(worst['cond'], rel/np.sqrt(hh/(4*kappa)))
        for b in range(K):
            lb = b*bs
            for l in range(lb, lb+bs):
                D = Gs[l]-Gs[lb]; n = np.linalg.norm(D, 2); eps[l] += n*dt
                if nA > 1e-9: worst['c'] = max(worst['c'], n*K/nA)
        # (2) check Y_l
        if step % 100 == 0:
            for b in range(K):
                for l in range(b*bs, b*bs+bs):
                    Y = R[b].conj().T @ Q[l] @ Q0[l].conj().T
                    worst['y'] = max(worst['y'], np.linalg.norm(Y-np.eye(d), 2) - eps[l])
            hist.append((step*dt, hh, rel, max(eps)))
        # (1) dh/dt check by an Euler step
        theta_new = theta + dt*thd
        if step % 100 == 0:
            _, _, Gn = frames(Us, theta + 1e-6*thd, h); psin = Gn @ Us[0] @ phi
            fd = (abs(psin[0])**2 - hh)/1e-6; pred = -eta*(ta*tb).sum()
            worst['dh'] = max(worst['dh'], abs(fd-pred)/max(abs(pred), 1e-3))
        for b in range(K): R[b] = expm(-1j*dt*Gs[b*bs]) @ R[b]
        theta = theta_new
    for t, hh, rel, e in hist: print(f"t={t:5.2f} h={hh:.4f} rel_dev={rel:.3f} max_eps={e:.3f}")
    print("max ||G_l-G_lb|| K/||A||_F =", round(worst['c'], 3), "| max(||Y-I|| - eps) =", f"{worst['y']:.2e}",
          "| dh/dt rel err =", f"{worst['dh']:.1e}", "| max rel_dev/sqrt(h/4kappa) (h<.999) =", round(worst['cond'], 3))
    print('int ||A||_F =', round(pathA, 3), '<= sqrt(2 kappa) ln(4/h0) =', round(np.sqrt(2*kappa)*np.log(4/h0), 3), '| h monotone:', mono)
    if mono: assert pathA <= np.sqrt(2*kappa)*np.log(4/h0) + 0.05
    assert worst['c'] <= 2  # Lemma 3(b) block constant
    assert worst['dh'] < 1e-3 and worst['y'] < 5*dt
if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))
