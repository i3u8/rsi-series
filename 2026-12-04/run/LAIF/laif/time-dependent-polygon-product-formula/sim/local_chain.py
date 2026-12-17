"""Polygon circuit on a time-dependent XY-type chain (m = 2 layers of disjoint 2-site terms, k = 2).

H(t) = sum_i [wx_i(t) X_i X_{i+1} + wy_i(t) Y_i Y_{i+1} + wz_i(t) Z_i] with bonds split into even and odd layers;
the coefficients depend on the site and on t, so no layer commutes with itself at different times.
The chain maps to free fermions: for U = exp(-i theta H), H = (i/4) sum_jk A_jk c_j c_k (Majorana operators c),
U^dag c U = R c with R = exp(theta A). For two such unitaries, ||V U^-1 - I|| = 2 sin(sum_k |theta_k| / 4), where
e^{+-i theta_k} is the spectrum of R_V R_U^T. This gives operator-norm errors for chains of up to 64 qubits.

Asserts:
1. the free-fermion error agrees with the dense 2^N x 2^N computation at N = 4 and 6;
2. error / N saturates for N = 8, 16, 32, 64 (the error grows at most linearly in N);
3. the error decays with order about 2q in delta (q = 2 and q = 3);
4. the reference evolution is accurate far below the measured errors.
Runs on one core in about a minute.
"""
import numpy as np
from functools import reduce
from scipy.linalg import expm

f = lambda s: 1 - np.exp(1 - np.exp(s))
g = lambda s: np.exp(1 + s - np.exp(s))
ETA = 1e-15                                   # cutoff: physical time left after the last stage


def coef(i, t):                               # XX, YY, Z_i coefficients of bond i
    return 0.5 * np.cos(1.3 * t + i), 0.3 * np.sin(0.9 * t + 2 * i), 0.2 * np.cos(2 * t + 0.7 * i)


def Amat(N, par, t):                          # single-particle generator of layer par (bonds i = par, par + 2, ...)
    A = np.zeros((2 * N, 2 * N))
    for i in range(par, N - 1, 2):
        wx, wy, wz = coef(i, t)
        A[2 * i + 1, 2 * i + 2] += -2 * wx; A[2 * i, 2 * i + 3] += 2 * wy; A[2 * i, 2 * i + 1] += -2 * wz
    return A - A.T


def sp_layer(N, par, t, th):
    return expm(th * Amat(N, par, t))


def sp_exact(N, n):                           # fourth-order commutator-free Magnus integrator, n steps
    R = np.eye(2 * N); h = 1 / n; a1, a2 = (3 - 2 * 3**.5) / 12, (3 + 2 * 3**.5) / 12
    A = lambda t: Amat(N, 0, t) + Amat(N, 1, t)
    for k in range(n):
        A1, A2 = A((k + .5 - 3**.5 / 6) * h), A((k + .5 + 3**.5 / 6) * h)
        R = expm(h * (a1 * A1 + a2 * A2)) @ expm(h * (a2 * A1 + a1 * A2)) @ R
    return R


def Q(layer, dim, d):                         # r frozen Strang stages at auxiliary midpoints, no tail stage
    U = np.eye(dim, dtype=layer(0, 0.3, 0.1).dtype); r = int(np.ceil(np.log(1 + np.log(1 / ETA)) / d))
    for k in range(r):
        mu = (k + .5) * d; t, w = f(mu), d * g(mu)
        half = layer(0, t, w / 2); U = half @ layer(1, t, w) @ half @ U
    return U


def polygon(layer, dim, d, q):                # Q(d_1) Q(d_2)^-1 Q(d_3) ..., d_j = d sin(pi j / 2q)
    V = np.eye(dim, dtype=layer(0, 0.3, 0.1).dtype)
    for j in range(1, 2 * q):
        Qj = Q(layer, dim, d * np.sin(np.pi * j / (2 * q))); V = V @ (Qj if j % 2 else np.linalg.inv(Qj))
    return V


def sp_err(RV, RU):
    th = np.abs(np.angle(np.linalg.eigvals(RV @ RU.T)))
    return 2 * np.sin(th.sum() / 2 / 4)       # each theta_k appears twice in the spectrum


# dense check
X = np.array([[0, 1], [1, 0]], complex); Z = np.diag([1., -1]).astype(complex); Y = np.array([[0, -1j], [1j, 0]]); I2 = np.eye(2)


def dense_H(N, par, t):
    op = lambda P, i, Qm=None: reduce(np.kron, [P if k == i else (Qm if (Qm is not None and k == i + 1) else I2) for k in range(N)])
    H = 0
    for i in range(par, N - 1, 2):
        wx, wy, wz = coef(i, t); H = H + wx * op(X, i, X) + wy * op(Y, i, Y) + wz * op(Z, i)
    return H


def dU(H, th):
    w, v = np.linalg.eigh(H); return (v * np.exp(-1j * th * w)) @ v.conj().T


def dense_exact(N, n):
    U = np.eye(2**N, dtype=complex); h = 1 / n; a1, a2 = (3 - 2 * 3**.5) / 12, (3 + 2 * 3**.5) / 12
    H = lambda t: dense_H(N, 0, t) + dense_H(N, 1, t)
    for k in range(n):
        H1, H2 = H((k + .5 - 3**.5 / 6) * h), H((k + .5 + 3**.5 / 6) * h)
        U = dU(a1 * H1 + a2 * H2, h) @ dU(a2 * H1 + a1 * H2, h) @ U
    return U


if __name__ == "__main__":
    H4 = lambda t: dense_H(4, 0, t)           # a layer does not commute with itself at different times
    assert np.linalg.norm(H4(0.1) @ H4(0.8) - H4(0.8) @ H4(0.1)) > 1e-2

    for N in (4, 6):
        Ue = dense_exact(N, 200); RU = sp_exact(N, 200)
        for q, d in ((2, .1), (3, .1)):
            e_d = np.linalg.norm(polygon(lambda p, t, th: dU(dense_H(N, p, t), th), 2**N, d, q) - Ue, 2)
            e_s = sp_err(polygon(lambda p, t, th: sp_layer(N, p, t, th), 2 * N, d, q), RU)
            print(f"dense check N={N} q={q} d={d}: dense {e_d:.4e}, free fermion {e_s:.4e}", flush=True)
            assert abs(e_d - e_s) < 0.02 * e_d + 1e-11

    cfgs = ((2, .1), (2, .05), (3, .2), (3, .1))
    Ns = (8, 16, 32, 64)
    res = {}
    for N in Ns:
        RU = sp_exact(N, 300); ref = sp_err(sp_exact(N, 150), RU)
        for c in cfgs:
            res[N, c] = sp_err(polygon(lambda p, t, th: sp_layer(N, p, t, th), 2 * N, c[1], c[0]), RU)
        print(f"N={N:2d} ref {ref:.1e} " + " ".join(f"q={q} d={d}: err/N {res[N, (q, d)] / N:.3e}" for q, d in cfgs), flush=True)
        assert ref < 0.01 * min(res[N, c] for c in cfgs), (N, ref)

    for c in cfgs:                            # err/N saturates: N = 16, 32, 64 within 25 %, last doubling within 5 %
        per = [res[N, c] / N for N in Ns]
        assert max(per[1:]) < 1.25 * min(per[1:]), (c, per)
        assert abs(per[-1] / per[-2] - 1) < 0.05, (c, per)

    for q, d1, d2 in ((2, .1, .05), (3, .2, .1)):
        for N in Ns:
            order = np.log(res[N, (q, d1)] / res[N, (q, d2)]) / np.log(d1 / d2)
            print(f"order q={q} N={N}: {order:.2f}")
            assert abs(order - 2 * q) < 0.6, (q, N, order)
    print("ALL OK")
