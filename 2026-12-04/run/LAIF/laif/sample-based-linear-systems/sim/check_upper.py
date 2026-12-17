"""Checks for Theorem 5, Corollaries 6 and 7 and Proposition 8 of the README: two-stage protocol (tomography + N sequential one-copy collisions).
Exact simulation of stage 2 (any d), asserts of every inequality of Theorem 5, the noise identity, the moment bounds,
the full qubit protocol against the exact SDP optimum, and the two-point lower bound.  1 core.
usage: check_upper.py [quick]"""
import os, sys
for _v in ("RAYON_NUM_THREADS", "OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"): os.environ[_v] = "1"
import numpy as np
from scipy.linalg import expm
from scipy.stats import binom
rng = np.random.default_rng(50)
dag = lambda A: A.conj().T

def swap(d):
    S = np.zeros((d * d, d * d))
    for a in range(d):
        for b in range(d): S[a * d + b, b * d + a] = 1
    return S

def target(sig, b):
    y = np.linalg.solve(sig, b); return y / np.linalg.norm(y)

def pieces(sig, sigh, b, N):
    d = len(b); xh = target(sigh, b); P = np.outer(xh, xh.conj()); Pp = np.eye(d) - P; si = np.linalg.inv(sigh)
    Z = swap(d) @ np.kron(P, Pp @ si); H = 1j / N * (dag(Z) - Z)
    beta = -Pp @ si @ sig @ xh
    return xh, P, Pp, si, Z, H, beta

def stage2(sig, sigh, b, N):
    """exact output state of N collisions, start xhat"""
    d = len(b); xh, P, Pp, si, Z, H, beta = pieces(sig, sigh, b, N)
    U = expm(-1j * H).reshape(d, d, d, d)                     # U[q',c',q,c]
    p, C = np.linalg.eigh(sig); S = np.zeros((d * d, d * d), complex)
    for i in range(d):
        for j in range(d):
            K = np.sqrt(max(p[i], 0)) * np.einsum('qcrk,k->qcr', U, C[:, i])[:, j, :]   # <e_j| U |c_i> on the copy
            S += np.kron(K, K.conj())
    rho = (np.linalg.matrix_power(S, N) @ np.outer(xh, xh.conj()).reshape(-1)).reshape(d, d)
    return rho

def infid(sig, sigh, b, N):
    x = target(sig, b); rho = stage2(sig, sigh, b, N)
    tr = np.real(np.trace(rho)); assert abs(tr - 1) < 1e-5      # rounding of the matrix power only
    return max(0.0, 1 - np.real(x.conj() @ rho @ x) / tr)

def boundA(sig, sigh, b, N, L):
    """sqrt-infidelity bound of Theorem 5 (needs omega <= 1/2, N >= 2.5/L)"""
    d = len(b); xh, P, Pp, si, Z, H, beta = pieces(sig, sigh, b, N)
    om = np.linalg.norm(sig - sigh, 2) / L; Fh = np.real(np.trace(Pp @ si))
    return (np.sqrt(Fh / N + (d - 1) * om / (L * N)) + 2.5 * om / (L * np.sqrt(N)) + 1.9765 / (L ** 1.5 * N)
            + 2.34375 / (L ** 2 * N) + 4.75 * om ** 2), om, Fh

def rand_state(d, L, pure_dir=None):
    """random state with spectrum >= L"""
    G = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d)); Q, _ = np.linalg.qr(G)
    w = rng.dirichlet(np.ones(d) * rng.choice([0.3, 1, 5])); lam = L + (1 - d * L) * w
    return Q @ np.diag(lam) @ dag(Q)

def near(sig, L, size):
    d = len(sig); G = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d)); G = G + dag(G); G -= np.trace(G) / d * np.eye(d)
    G *= size / np.linalg.norm(G, 2); t = 1.0
    while np.linalg.eigvalsh(sig + t * G)[0] < L: t *= 0.7
    return sig + t * G

def check_identities():
    for d in (2, 3, 4):
        for _ in range(40):
            L = rng.uniform(0.02, 0.9 / d); sig = rand_state(d, L); sigh = near(sig, L, rng.uniform(0, 0.3) * L)
            b = rng.normal(size=d) + 1j * rng.normal(size=d); b /= np.linalg.norm(b); N = 50
            xh, P, Pp, si, Z, H, beta = pieces(sig, sigh, b, N)
            assert np.allclose(H, dag(H)) and np.allclose(Z @ Z, 0)
            assert abs(np.linalg.norm(H, 2) - np.linalg.norm(Pp @ si, 2) / N) < 1e-10 and np.linalg.norm(H, 2) <= 1 / (L * N) + 1e-12
            # hbar = tr_C[H (1 x sigma)] = (i/N)(|beta><xh| - |xh><beta|)
            hb = np.einsum('qcrk,kc->qr', H.reshape(d, d, d, d), sig)
            assert np.allclose(hb, 1j / N * (np.outer(beta, xh.conj()) - np.outer(xh, beta.conj())))
            # N0 identity: N^2 N0 = tr(Pp si sig si Pp) - |beta|^2
            Hp = H - np.kron(hb, np.eye(d)); sq = np.linalg.cholesky(sig + 0j)       # sig = sq sq^+
            M = np.kron(Pp, np.eye(d)) @ Hp @ np.kron(xh.reshape(d, 1), sq)
            N0 = np.linalg.norm(M) ** 2
            assert abs(N * N * N0 - (np.real(np.trace(Pp @ si @ sig @ si @ Pp)) - np.linalg.norm(beta) ** 2)) < 1e-9
            # target expansion: y/nu = (1+E)^-1 xh, components
            E = si @ (sig - sigh); v = np.linalg.solve(np.eye(d) + E, xh); x = target(sig, b)
            assert abs(abs(v.conj() @ x) - np.linalg.norm(v)) < 1e-10
            if d == 2:   # qubit: F = <x|sigma|x>/det = tr sigma^-1 - <x|sigma^-1|x>
                F = np.real(np.trace(np.linalg.inv(sig)) - x.conj() @ np.linalg.inv(sig) @ x)
                assert abs(F - np.real(x.conj() @ sig @ x) / np.real(np.linalg.det(sig))) < 1e-9
                assert F <= 1 / np.linalg.eigvalsh(sig)[0] + 1e-9
    print("identities ok")

def check_theoremA(trials):
    worst = 0
    for t in range(trials):
        d = int(rng.choice([2, 2, 2, 3, 4])); L = rng.choice([0.02, 0.05, 0.1, 0.2, 0.3]) * 2 / d
        sig = rand_state(d, L) if t % 3 else np.diag(np.r_[1 - (d - 1) * L, [L] * (d - 1)]).astype(complex)
        sigh = near(sig, L, rng.choice([0, 0.01, 0.1, 0.3, 0.5]) * L)
        b = rng.normal(size=d) + 1j * rng.normal(size=d)
        if t % 4 == 0: b = np.eye(d)[rng.integers(d)] + 1e-3 * b          # b near an eigenvector / basis vector
        b = b / np.linalg.norm(b)
        N = int(np.ceil(rng.choice([2.5, 5, 20, 200, 3000]) / L))
        B, om, Fh = boundA(sig, sigh, b, N, L); assert om <= 0.5 + 1e-9
        f = infid(sig, sigh, b, N); worst = max(worst, np.sqrt(f) / B)
        assert np.sqrt(f) <= B, (d, L, N, om, f, B)
    print("Theorem 5: %d cases ok, max sqrt(infid)/bound = %.3f" % (trials, worst))

def check_constant():
    # sigmahat = sigma: N x infidelity -> F(sigma, b)
    for lam, ang in ((0.2, 0.0), (0.05, 0.0), (0.05, 0.08), (0.1, 1.0), (0.1, np.pi / 2)):
        c, s = np.cos(ang), np.sin(ang); R = np.array([[c, -s], [s, c]]); sig = (R @ np.diag([1 - lam, lam]) @ R.T).astype(complex)
        b = np.array([1.0, 0j]); x = target(sig, b); F = np.real(np.trace(np.linalg.inv(sig)) - x.conj() @ np.linalg.inv(sig) @ x)
        N = int(4000 / lam ** 2); f = infid(sig, sig, b, N)
        print("  lam=%.2f angle=%.2f: N*infid = %.4f, F = %.4f, 1/lam = %.1f" % (lam, ang, N * f, F, 1 / lam))
        assert abs(N * f / F - 1) < 0.02
    print("leading constant ok (N x infidelity = F up to 2%)")

def stage1_outcomes(s, m):
    """qubit: counts per Pauli axis, estimates 2k/m - 1; returns list of (prob, s0)"""
    pm = [binom.pmf(np.arange(m + 1), m, (1 + si) / 2) for si in s]; out = []
    for kx in range(m + 1):
        for ky in range(m + 1):
            for kz in range(m + 1):
                pr = pm[0][kx] * pm[1][ky] * pm[2][kz]
                if pr > 1e-13: out.append((pr, np.array([2 * kx / m - 1, 2 * ky / m - 1, 2 * kz / m - 1])))
    return out

PAULI = [np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.array([[1, 0], [0, -1]], complex)]
bloch = lambda s: (np.eye(2) + sum(si * P for si, P in zip(s, PAULI))) / 2
def project(s0, L):
    r = np.linalg.norm(s0); return s0 if r <= 1 - 2 * L else s0 * (1 - 2 * L) / r

def check_moments():
    for m in (1, 2, 5, 12):
        for _ in range(6):
            s = rng.normal(size=3); s *= rng.uniform(0, 1) / np.linalg.norm(s)
            o = stage1_outcomes(s, m); m2 = sum(p * np.sum((e - s) ** 2) for p, e in o); m4 = sum(p * np.sum((e - s) ** 2) ** 2 for p, e in o)
            assert m2 <= 3 / m + 1e-9 and m4 <= 15 / m ** 2 + 1e-9
    print("stage-1 moments ok")

def full_qubit(theta, lam, L, m, N):
    c, s_ = np.cos(theta), np.sin(theta); r = 1 - 2 * lam; s = np.array([r * np.sin(2 * theta), 0, r * np.cos(2 * theta)])
    sig = bloch(s); b = np.array([1.0, 0j]); tot = 0
    for pr, s0 in stage1_outcomes(s, m): tot += pr * infid(sig, bloch(project(s0, L)), b, N)
    return tot

SDP = {(0.2, 24): 0.057, (0.2, 40): 0.0405, (0.2, 56): 0.0320, (0.1, 24): 0.111, (0.1, 40): 0.079}
def check_vs_sdp():
    for (lam, n), opt in SDP.items():
        m = n // 6; N = n - 3 * m
        w = max(full_qubit(th, lam, lam, m, N) for th in np.linspace(0, np.pi, 12, endpoint=False))
        print("  lam=%.1f n=%d (m=%d, N=%d): protocol worst infidelity %.4f >= SDP optimum %.4f" % (lam, n, m, N, w, opt))
        assert w >= opt

def qubit_bound(L, n):
    """Corollary: n = 6m, n1 = N = n/2"""
    return 4 / (L * n) + 8.49 / (L ** 2 * n ** 1.5) + 7268 / (L ** 4 * n ** 2) + 125.1 / (L ** 3 * n ** 2)

def thmB(d, L, N, M2, M4, eps=1.0):
    return (16 * M4 / L ** 4 + (1 + eps) * (d - 1) / (L * N) * (1 + np.sqrt(M2) / L)
            + (1 + 1 / eps) * 4 * (6.25 * M2 / (L ** 4 * N) + 3.91 / (L ** 3 * N ** 2) + 5.5 / (L ** 4 * N ** 2) + 22.6 * M4 / L ** 4))

def check_corollaries():
    for L in (0.5, 0.3, 0.1, 0.01, 1e-3):
        for mult in (1, 3, 100):
            n = 6 * int(np.ceil(7300 / L ** 3 * mult / 6)); m = n // 6
            B = thmB(2, L, n / 2, 3 / (4 * m), 15 / (16 * m * m))
            assert B <= qubit_bound(L, n) * (1 + 1e-9) and qubit_bound(L, n) <= 5.1 / (L * n), (L, n)
    for d in (2, 3, 5, 20):
        for L in (1 / d, 0.3 / d, 0.01 / d):
            for mult in (1, 10):
                m = int(np.ceil(8000 * d ** 5 / L ** 3 * mult / (2 * (d * d - 1)))); n = 2 * (d * d - 1) * m
                B = thmB(d, L, n / 2, d / m, (d * d + 7 * d) / m ** 2)
                assert B <= 6 * (d - 1) / (L * n), (d, L, B * L * n / (d - 1))
    print("corollary constants ok (qubit 5.1/(L n) for n >= 7300/L^3; general d 6(d-1)/(L n) for n >= 8000 d^5/L^3)")

def check_large_n(samples):
    # Monte Carlo over stage 1 (not exact): protocol vs bound vs estimate-and-prepare, lam = L
    for lam, n in ((0.2, 6 * 152100), (0.05, 6 * 400000), (0.05, 6 * 9740000)):
        m = n // 6; N = n // 2; r = 1 - 2 * lam; worst = 0
        for th in (0.0, lam / 2, lam, 0.7):
            s = np.array([r * np.sin(2 * th), 0, r * np.cos(2 * th)]); sig = bloch(s); b = np.array([1.0, 0j]); acc = 0; ep = 0
            for _ in range(samples):
                s0 = 2 * rng.binomial(m, (1 + s) / 2) / m - 1; sh = bloch(project(s0, lam))
                acc += infid(sig, sh, b, N); ep += 1 - abs(target(sig, b).conj() @ target(sh, b)) ** 2
            worst = max(worst, acc / samples)
            print("  lam=%.2f n=%d theta=%.3f: n*infid protocol %.2f, estimate-and-prepare with the same stage 1 (n/2 copies) %.2f"
                  % (lam, n, th, n * acc / samples, n * ep / samples))
        ok = n >= 7300 / lam ** 3
        print("  -> worst n*infid %.2f; 2/lam = %.1f; proved bound n*qubit_bound = %.1f (%s)" % (n * worst, 2 / lam, n * qubit_bound(lam, n), "in range" if ok else "n below 7300/L^3"))
        assert worst <= 1.15 * qubit_bound(lam, n)      # MC noise allowance

def two_point(lam, n):
    """delta >= sin^2((Theta - arccos F^n)/2), maximized over the Bloch angle phi"""
    r = 1 - 2 * lam; best = 0
    for phi in np.linspace(1e-3, np.pi, 4000):
        Th = np.arctan2(r * np.sin(phi), 1 - r * np.cos(phi)); Fn = (1 - r * r * np.sin(phi / 2) ** 2) ** (n / 2)
        best = max(best, np.sin(max(0, Th - np.arccos(Fn)) / 2) ** 2)
    return best

def check_two_point():
    data = {0.2: {4: .161, 8: .115, 16: .075, 24: .057, 32: .047, 40: .0405, 56: .0320}, 0.1: {4: .290, 8: .217, 16: .148, 24: .111, 32: .092, 40: .079}}
    for lam, row in data.items():
        for n, opt in row.items():
            lb = two_point(lam, n); assert lb <= opt + 1e-3, (lam, n, lb, opt)
        print("  lam=%.1f two-point bound " % lam + " ".join("%d:%.4f" % (n, two_point(lam, n)) for n in row) + " (all below the SDP optimum)")
    for lam in np.concatenate([np.linspace(1e-4, 0.1, 2000), [1e-5, 1e-6]]):   # Proposition 8: n <= 0.2/lam^2 forces delta >= 0.0083
        n = int(0.2 / lam ** 2); r = 1 - 2 * lam; phi = 2 * lam
        Th = np.arctan2(r * np.sin(phi), 1 - r * np.cos(phi)); F = np.sqrt(1 - r * r * np.sin(phi / 2) ** 2)
        omF = r * r * np.sin(phi / 2) ** 2 / (1 + F)      # 1 - F, stable form
        assert omF <= lam ** 2 / 2 and Th >= 0.6343, (lam, Th)
        assert 1 - n * omF >= 0.9 and np.sin((0.6343 - np.arccos(0.9)) / 2) ** 2 >= 0.0083
    print("two-point lower bound ok")

if __name__ == "__main__":
    quick = len(sys.argv) > 1
    check_identities(); check_moments(); check_corollaries(); check_two_point()
    check_theoremA(60 if quick else 400); check_constant(); check_vs_sdp()
    check_large_n(20 if quick else 150)
    print("ALL OK")
