"""Checks for Theorems 10 and 11 of the README (collective protocol for qubits). 1 core, a few minutes. All asserts must pass."""
import numpy as np
from scipy.stats import binom
import collective_core as w


def brute(N, lam, theta, shat=None):
    """Order-0 protocol on the full 2^N space, no Schur basis. One-copy basis (b_perp, b)."""
    rho = 1 - 2 * lam
    s = (1 + rho * np.cos(theta)) / 2
    c = rho * np.sin(theta) / 2
    shat = s if shat is None else shat
    sig = np.array([[s, c], [c, 1 - s]])
    L = np.array([[0.0, 0.0], [1.0, 0.0]])            # |b><b_perp|
    I = np.eye(2)
    def op(A, i):
        M = np.array([[1.0]])
        for q in range(N):
            M = np.kron(M, A if q == i else I)
        return M
    T = -sum(op(L, i) for i in range(N)) / (N * shat)
    S = np.array([[1.0]])
    for _ in range(N):
        S = np.kron(S, sig)
    def fpow(A, e):
        ev, V = np.linalg.eigh(A)
        return (V * ev ** e) @ V.T
    C = fpow(np.eye(2 ** N) + T.T @ T, -0.5)
    W0 = np.vstack([C, C @ T])                         # rows: Q = b block, Q = b_perp block
    W = W0 @ fpow(W0.T @ W0, -0.5)
    assert np.allclose(W.T @ W, np.eye(2 ** N), atol=1e-9)
    R = W @ S @ W.T
    d = 2 ** N
    rq = np.array([[np.trace(R[:d, :d]), np.trace(R[:d, d:])], [np.trace(R[d:, :d]), np.trace(R[d:, d:])]])
    tau = -c / s
    x = np.array([1.0, tau]) / np.sqrt(1 + tau ** 2)
    return 1 - x @ rq @ x


def check_brute():
    for N, lam, th, sh in ((5, 0.2, 2.6, None), (6, 0.1, 3.0, None), (6, 0.3, 1.0, 0.5), (7, 0.15, 2.9, 0.2)):
        a = brute(N, lam, th, sh)
        b = w.infidelity(N, lam, th, 0, shat=sh)[0]
        assert abs(a - b) < 1e-9, (N, lam, th, a, b)
    print("1. Schur-basis evaluation = brute force on 2^N (N = 5, 6, 7): OK")


def check_lemma():
    worst = 0.0
    below = True
    for N in (40, 120, 300):
        for lam in (0.05, 0.1, 0.25):
            for x in (0.0, 0.05, 0.2, 0.7, 1.6, 3.0):
                th = np.pi - x
                s = (1 + (1 - 2 * lam) * np.cos(th)) / 2
                for sh in (s, max(lam, 0.8 * s), 1.3 * s):
                    for k in (0, 1, 2):
                        if k > 0 and 1 / (N * sh * sh) > 0.25:
                            continue
                        inf, D, tau = w.infidelity(N, lam, th, k, shat=sh)
                        a, e, _ = w.sup_consts(N, sh, k)
                        bound = a * np.sqrt(D) + e * abs(tau) / np.sqrt(1 + tau ** 2)
                        assert inf >= -1e-12 and np.sqrt(max(inf, 0)) <= bound + 1e-9, (N, lam, x, sh, k, inf, bound)
                        if 1 / (N * sh * sh) <= 1: below &= inf <= D + 1e-12   # observed only
                        worst = max(worst, np.sqrt(max(inf, 0)) / bound)
    print(f"2. Lemma A (sqrt infid <= a sqrt D + eps |tau|/sqrt(1+tau^2)): OK, max ratio {worst:.3f}; infid <= D whenever g <= 1: {below}")


def check_thm1_consts():
    for N in (4, 16, 50, 200, 1000, 4000):
        for sh in (0.02, 0.05, 0.1, 0.3, 0.6, 1.0):
            g = 1 / (N * sh * sh)
            if g > 0.9:
                continue
            a, e, em = w.sup_consts(N, sh, 0)
            assert em <= g + 1e-12
            assert a <= (1 - g) ** -0.5 + 1e-12
            assert e <= (g * g + g / N) * (1 - g) ** -1.5 + 1e-12, (N, sh, e)
    print("3. Lemma C, explicit order-0 constants (|n-1| <= g, a <= (1-g)^-1/2, eps <= (g^2+g/N)(1-g)^-3/2): OK")


def check_orders():
    print("4. Order k: sup|n-1| / g^(k+1) and eps / g^(k+2)   (g = 1/(N shat^2))")
    for k in (0, 1, 2, 3):
        rows = []
        for N, sh in ((400, 0.1), (1600, 0.1), (6400, 0.05), (1600, 0.05), (6400, 0.025), (2000, 0.5)):
            g = 1 / (N * sh * sh)
            if g > 0.3:
                continue
            a, e, em = w.sup_consts(N, sh, k, jstep=max(1, N // 400))
            rows.append((g, em / g ** (k + 1), e / g ** (k + 2)))
            assert a <= 1 + 2 * g
        print("   k=%d: " % k + "; ".join("g=%.4f: %.2f, %.2f" % r for r in rows))
        assert max(r[1] for r in rows) <= 3 * 6 ** k and max(r[2] for r in rows) <= 4 * 8 ** k


def check_stage1():
    worst = 0.0
    for lam in (0.01, 0.05, 0.2):
        for n1 in (int(16 / lam) + 1, int(50 / lam), int(400 / lam)):
            kk = np.arange(n1 + 1)
            for s in (lam, 1.5 * lam, 3 * lam, 10 * lam, 0.5, 1 - lam):
                if s > 1 - lam:
                    continue
                sh = np.maximum(kk / n1, lam)
                v = np.sum(binom.pmf(kk, n1, s) * (s / sh - 1) ** 2)
                assert v <= 7 / (lam * n1), (lam, n1, s, v)
                worst = max(worst, v * lam * n1)
    print(f"5. Stage 1: E (s/shat - 1)^2 <= 7/(lam n1) for n1 >= 16/lam: OK (max {worst:.2f}/(lam n1))")


def check_end_to_end():
    lam, N, n1 = 0.1, 400, 400
    kk = np.arange(n1 + 1)
    res = []
    for x in (0.0, 0.15, 0.4):
        th = np.pi - x
        s = (1 + (1 - 2 * lam) * np.cos(th)) / 2
        pm = binom.pmf(kk, n1, s)
        tot = 0.0
        for kq in kk[pm > 1e-9]:
            sh = max(kq / n1, lam)
            tot += pm[kq] * w.infidelity(N, lam, th, 0, shat=sh)[0]
        tot += pm[pm <= 1e-9].sum()
        n = N + n1
        g = 1 / (N * lam * lam)
        gp = g * (1 + 2 / N)
        ED = (1 + np.sqrt(7 / (lam * n1))) ** 2 / (lam * N) + 7 / (lam * n1)
        bound = 2 * ED / (1 - gp) + 2 * ((gp * gp + g / N) * (1 - gp) ** -1.5) ** 2
        assert tot <= bound
        res.append((x, tot, tot * lam * n, bound))
    print("6. End to end (lam 0.1, n1 = N = 400, exact sum over stage 1): " +
          "; ".join("x=%.2f: delta %.4f = %.2f/(lam n), Thm 1 bound %.3f" % r for r in res))


def check_high_orders():
    print("7. eps_k for growing k (printed, no claim): the series is asymptotic")
    for N, sh in ((1600, 0.1), (5000, 0.1)):
        g = 1 / (N * sh * sh)
        out = []
        for k in range(0, 11):
            try:
                a, e, em = w.sup_consts(N, sh, k, jstep=max(1, N // 150))
            except AssertionError:
                out.append("neg")
                break
            out.append("%.1e" % e)
        print("   g=%.4f: " % g + " ".join(out))


if __name__ == "__main__":
    import sys
    if len(sys.argv) > 1:
        check_thm1_consts(); check_high_orders(); sys.exit()
    check_brute()
    check_thm1_consts()
    check_stage1()
    check_orders()
    check_lemma()
    check_end_to_end()
    check_high_orders()
    print("ALL OK")
