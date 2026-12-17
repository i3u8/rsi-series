"""Checks for Theorem 12 of the README.  1 core.  Parts: A complex-strip induction, B real constants of the proof of Theorem 12,
C empirical decay of eps_P in the order, D exact infidelity on sigma^{(x)N} (Schur basis)."""
import math, sys, time
import numpy as np
import log_consts as L
from collective_core import sup_consts, infidelity

rng = np.random.default_rng(50)


def strip_check(N, shat, j, ntry=40):
    """|h_i| <= H0C g Q^i at random complex points of Omega_{r_i} (induction in the proof of Theorem 12)."""
    g = 1 / (N * shat ** 2); M2 = (N * shat) ** 2
    k = L.korder(g); R = L.RHO / g
    u = lambda t: (j + t) * (j - t + 1) / M2
    worst = 0.0
    for _ in range(ntry):
        # point of Omega_{r_k}; r_k >= 0. Mix real-axis ends, interior, complex offsets.
        rk = R - 1 - k * L.STEP
        x0 = rng.choice([-j, j, rng.uniform(-j, j)])
        ang = rng.uniform(0, 2 * np.pi); rad = rk * rng.choice([0, 1, rng.uniform()])
        t0 = x0 + rad * np.exp(1j * ang)
        t = t0 - np.arange(0, k + 2)                       # t0 - l
        assert np.all((1 + u(t)).real >= L.MU)
        p = 1 / (1 + u(t))
        h = (1 - p[:-1]) * (u(t[:-1]) - u(t[1:])) / (1 + u(t[1:]))   # h_0 at t0 - l, l <= k
        for i in range(0, k + 1):
            lmax = int(math.floor((k - i) * L.STEP))       # t0 - l in Omega_{r_i} for l <= lmax
            lmax = min(lmax, len(h) - 1)
            if L.H0C * g * L.Q ** i < 1e-9:                # below double-precision resolution of the differences
                break
            ratio = np.max(np.abs(h[:lmax + 1])) / (L.H0C * g * L.Q ** i)
            worst = max(worst, ratio)
            assert ratio <= 1, (N, shat, j, i, ratio)
            if i == k:
                break
            p = p[:len(h)] / (1 + h)                       # p^(i+1) at t0 - l
            h = (1 - p[:-1]) * (h[:-1] - h[1:]) / (1 + h[1:])
    return worst


print("A. complex-strip induction |h_i| <= H0 Q^i")
wA = 0.0
for N, shat in [(50, 1.0), (200, 0.6), (400, 1.0), (2000, 0.2), (5000, 0.1), (20000, 0.05), (4000, 1.0)]:
    g = 1 / (N * shat ** 2)
    if g > L.GMAX:
        continue
    for j in [0, 0.5, 3, N / 8, N / 4, N / 2 - 1, N / 2]:
        wA = max(wA, strip_check(N, shat, j))
print(f"   max |h_i|/(H0 Q^i) = {wA:.3f}  OK")

print("B. Constants of the proof of Theorem 12 on the real ladder: N, shat, g, k, sup|n-1| / bound, eps_P / bound, a_P^2")
for N, shat, js in [(50, 1.0, 1), (100, 1.0, 1), (400, 0.5, 1), (400, 1.0, 1), (1000, 0.3, 1), 
                    (5000, 0.1, 7), (5000, 0.2, 7), (20000, 0.05, 31)]:
    g = 1 / (N * shat ** 2)
    if g > L.GMAX:
        continue
    k = L.korder(g)
    a, e, emax = sup_consts(N, shat, k, jstep=js)
    bn, be, ba = L.bounds(g)
    print(f"   {N:6d} {shat:5.2f} {g:8.5f} {k:3d}  {emax:9.2e}/{bn:8.2e}  {e:9.2e}/{be:8.2e}  {a*a:7.4f}")
    fl = 1e-15                                         # double-precision rounding of n - 1
    assert emax <= bn + fl and e <= be + fl and a * a <= ba
    assert e <= L.CEPS_PUB * g * math.exp(-L.C_PUB / g) + fl and a * a <= L.A2_PUB



def mp_consts(N, shat, k, j, dps=130):
    """sup|n-1| and eps on one spin-j ladder in high precision.  Doubles are not enough for large k:
    the iteration amplifies alternating rounding noise by 2(1-p) per order where u > 1."""
    import mpmath as mp
    mp.mp.dps = dps
    M2 = (mp.mpf(N) * mp.mpf(shat)) ** 2
    me = [mp.mpf(-j - k + i) for i in range(int(2 * j) + k + 1)]
    ue = [(j + t) * (j - t + 1) / M2 for t in me]
    p = [1 / (1 + x) for x in ue]
    for _ in range(k):
        p = [1 / (1 + ue[i] * p[max(i - 1, 0)] / p[i]) for i in range(len(p))]
    n = [p[i] + ue[i] * p[i - 1] for i in range(k, len(p))]
    emax = max(abs(x - 1) for x in n)
    eps = max(mp.sqrt(p[k + i]) * abs(n[i + 1] ** -0.5 - n[i] ** -0.5) for i in range(len(n) - 1))
    assert min(p[k:]) > 0
    return float(emax), float(eps), float(max(p[k:]))


print("B2. high precision (130 digits), N = 20000, shat = 0.3 (u up to 2.8), single ladders")
N, shat = 20000, 0.3
g = 1 / (N * shat ** 2); k = L.korder(g); bn, be, ba = L.bounds(g)
for j in [N // 2, N // 5, 40]:
    emax, eps, pmax = mp_consts(N, shat, k, j)
    print(f"   j={j:6d} g={g:.5f} k={k}  sup|n-1|={emax:.2e} (bound {bn:.2e})  eps={eps:.2e} (bound {be:.2e})  max p={pmax:.4f}")
    assert emax <= bn and eps <= be and pmax <= L.PMAX

print("C. empirical: best order and eps_P (double precision floor about 1e-16), N = 1500")
rows = []
for g in [0.5, 0.35, 0.25, 0.18, 0.13, 0.1, 0.08, 0.06]:
    N = 1500; shat = (1 / (N * g)) ** 0.5
    best = (1e9, -1)
    for k in range(0, 40):
        try:
            a, e, emax = sup_consts(N, shat, k, jstep=3)
        except AssertionError:
            break
        if e < best[0]:
            best = (e, k)
        if e > 30 * best[0]:
            break
    rows.append((1 / g, math.log(best[0])))
    print(f"   g={g:6.3f} 1/g={1/g:6.1f} best k={best[1]:2d} eps_P={best[0]:.3e}  theorem k={L.korder(g) if g<=L.GMAX else 0}")
xs, ys = np.array(rows).T
sel = ys > math.log(1e-13)
slope = np.polyfit(xs[sel], ys[sel], 1)[0]
print(f"   fitted eps_P ~ exp({slope:.3f}/g)   (the proof of Theorem 12 gives exp(-{L.CRATE:.4f}/g))")
assert slope < -L.CRATE

if "--fast" in sys.argv:
    print("ALL OK (fast)"); sys.exit()

print("D. exact infidelity, shat = s: lam, N, N lam^2, theta, k | infid(k) infid(0) D | Lemma-1 bound order k, order 0")
for lam, Ns in [(0.1, [50, 200, 800, 2000, 5000]), (0.05, [200, 800, 3200, 8000])]:   # N = 12000 (lam 0.1) also passes, 11 more minutes
    for N in Ns:
        for theta in [math.pi, math.pi - 0.35, math.pi - 0.8]:
            rho = 1 - 2 * lam
            s = (1 + rho * math.cos(theta)) / 2
            g = 1 / (N * s * s)
            k = min(L.korder(g), 16) if g <= L.GMAX else 0   # cap: doubles (see mp_consts); any k <= korder obeys H0 Q^k
            t0 = time.time()
            f0, D, tau = infidelity(N, lam, theta, 0)
            fk = infidelity(N, lam, theta, k)[0] if k else f0
            js = max(1, N // 400)
            bnd = []
            for kk in sorted({k, 0}, reverse=True):
                a, e, _ = sup_consts(N, s, kk, jstep=js)
                bnd.append((a * math.sqrt(D) + abs(tau) / math.sqrt(1 + tau * tau) * e) ** 2)
            print(f"   {lam:5.2f} {N:6d} {N*lam*lam:7.1f} {theta:5.2f} {k:3d} | {fk:.4e} {f0:.4e} {D:.4e} | "
                  f"{bnd[0]:.4e} {bnd[-1]:.4e}  ({time.time()-t0:.0f}s)", flush=True)
            assert fk <= bnd[0] * (1 + 1e-9) and f0 <= bnd[-1] * (1 + 1e-9)
            assert fk <= D * (1 + 1e-6)                     # observed, not proved
            if g <= L.GMAX:
                assert fk <= 2 * L.A2 * D + 2 * (L.CEPS * g * L.Q ** k / L.Q ** (-(1 + 1 / L.STEP))) ** 2 * 100
print("ALL OK")
