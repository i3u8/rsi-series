"""Checks for the subfield tower of Q(zeta_p)^+ used for prime conductors p (README, Theorem 15 onward).

For a divisor N_F of N = (p - 1)/2 let F be the subfield of Q(zeta_p) of degree N_F, H the subgroup of index N_F of
(Z/p)^*, f = (p - 1)/N_F = |H|, g a primitive root, and eta_i = sum_{h in H} zeta^(g^i h) (0 <= i < N_F) the Gaussian
periods.  The place s of F sends eta_i to the value of eta_(i+s); it lies above the place s mod N_F' of F' in F.

  P1  Tr_(F/Q)(eta_i eta_j) = p [i = j] - f, determinant p^(N_F - 1) = |Delta_F|; p times the trace-dual basis is
      I + fJ (integral); the periods are closed under multiplication (integral structure constants)
  P2  |eta_i| <= f at every place; c_F^2 = p^(1 - 1/N_F)/N_F <= p/N_F and (c_F'/c_F)^2 <= [F : F'] on each step
  P3  the ideal (p, eta_0 - f) has index p in O_F (the prime above p, residue field F_p)
  P4  form descent with a Z-basis and its trace-dual basis, d = p, for every step F/F' of a chain of prime degrees:
      T(x, y) = d^2 sum_(j,l) T'(eta_j x, eta_l y) eta*_j eta*_l is O-valued, O-bilinear, T_v = d^2 T'_v'|M_v,
      for O'-bilinear O'-valued T' with cross terms between the places above v'
  P5  rank one, F' = Q: mu_Z(Res L) = deg L - ln c_F; every LLL prefix of Res L has slope <= deg L + (1/2) ln N_F,
      every LLL prefix of the dual has slope <= -deg L + 2 ln c_F + (1/2) ln N_F, so mu_min(Res L) >= deg L - ln p
  P6  Gaussian sums over cosets w0 + O_F (N_F <= 5): box sum <= e^(pi/(4 s^2)) (sqrt(2) s)^N_F / V(1/2)
  P7  the power basis of Z[zeta_p]: tau_p^2 = p/(p - 1), nu_p^2 = p^((p-2)/(p-1))/(p - 1), max (G^-1)_jj = 2(p - 1)/p
Primes: p = 31, 61, 101 (p - 1 smooth), and the chain degrees of p = 701 (N = 350 = 2 * 5^2 * 7).
Run: python -I prime_tower_check.py   (one core, about a minute; numpy, sympy)
"""
import itertools, math
import numpy as np
from sympy import primitive_root, primefactors, Matrix
from sympy.matrices.normalforms import smith_normal_form

rng = np.random.default_rng(3)

def periods(p, NF):
    g, f = primitive_root(p), (p - 1) // NF
    H = [pow(g, NF * t, p) for t in range(f)]
    val = lambda a: sum(math.cos(2 * math.pi * a * h / p) for h in H)
    return np.array([[val(pow(g, i + s, p)) for i in range(NF)] for s in range(NF)]), f   # Emb[s, i]

def coords(Emb, vals):
    x = np.linalg.solve(Emb, vals)
    assert np.max(np.abs(x - np.round(x))) < 1e-6 + 1e-9 * np.max(np.abs(x)), np.max(np.abs(x - np.round(x)))
    return np.round(x).astype(np.int64)

def chain(N):                    # degrees 1 = N_0 | ... | N_t = N with prime ratios (largest prime last)
    ps = [q for q in primefactors(N) for _ in range(next(e for e in range(40) if N % q ** (e + 1)))]
    out = [1]
    for q in sorted(ps):
        out.append(out[-1] * q)
    assert out[-1] == N
    return out

def lll(B, delta=0.99):
    B = B.astype(float).copy(); n = len(B); k = 1
    def gso(B):
        Bs = np.zeros_like(B); mu = np.zeros((n, n))
        for i in range(n):
            Bs[i] = B[i]
            for j in range(i):
                mu[i, j] = B[i] @ Bs[j] / (Bs[j] @ Bs[j]); Bs[i] -= mu[i, j] * Bs[j]
        return Bs, mu
    Bs, mu = gso(B)
    while k < n:
        for j in range(k - 1, -1, -1):
            q = round(mu[k, j])
            if q:
                B[k] -= q * B[j]; Bs, mu = gso(B)
        if Bs[k] @ Bs[k] >= (delta - mu[k, k - 1] ** 2) * (Bs[k - 1] @ Bs[k - 1]):
            k += 1
        else:
            B[[k, k - 1]] = B[[k - 1, k]]; Bs, mu = gso(B); k = max(k - 1, 1)
    return B

slope = lambda Y: -math.log(abs(np.linalg.det(Y @ Y.T))) / (2 * len(Y))

def check_field(p, NF):
    Emb, f = periods(p, NF)
    G = Emb.T @ Emb                                                        # Tr-Gram
    with np.errstate(all='ignore'):                                        # the BLAS det can raise spurious FP flags
        detG = np.linalg.det(G)
    assert np.isfinite(detG) and detG > 0
    assert np.allclose(G, p * np.eye(NF) - f * np.ones((NF, NF))), (p, NF)                     # P1
    assert abs(math.log(detG) - (NF - 1) * math.log(p)) < 1e-6
    assert np.allclose(p * np.linalg.inv(G), np.eye(NF) + f * np.ones((NF, NF)))
    for i, j in itertools.product(range(NF), repeat=2):
        coords(Emb, Emb[:, i] * Emb[:, j])
    assert np.max(np.abs(Emb)) <= f + 1e-9                                                       # P2
    cF2 = p ** (1 - 1 / NF) / NF
    assert abs(math.log(cF2) - (math.log(detG) / NF - math.log(NF))) < 1e-9 and cF2 <= p / NF
    if NF > 1:                                                                                    # P3
        e0 = coords(Emb, Emb[:, 0] - f)
        gens = [p * np.eye(NF, dtype=np.int64)[i] for i in range(NF)] + \
               [coords(Emb, (Emb[:, 0] - f) * Emb[:, i]) for i in range(NF)]
        D = smith_normal_form(Matrix(np.array(gens).tolist()))
        assert math.prod(abs(D[i, i]) for i in range(NF)) == p, (p, NF)
    return Emb, f, cF2

def check_descent(p, NF, NFp):
    Emb, f, _ = check_field(p, NF)
    Embp, fp, _ = check_field(p, NFp)
    r = NF // NFp
    below = [s % NFp for s in range(NF)]
    dual = np.linalg.inv(Emb.T @ Emb) @ Emb.T                     # dual[j, v] = eta*_j at place v
    d = p
    assert np.allclose(d * dual, (np.eye(NF) + f) @ Emb.T)        # p * dual basis = (I + fJ) * basis
    s_ = 2                                                        # M = O^2; x given at places: X[v] in R^2
    alpha = [rng.integers(-2, 3, (s_, NF)) for _ in range(2)]     # alpha_a in O^2 (coordinates)
    al = [np.array([[Emb[v] @ a[c] for c in range(s_)] for v in range(NF)]) for a in alpha]   # al[a][v] in R^2
    C = rng.integers(-2, 3, (2, 2)); C = C.T @ C + np.eye(2, dtype=np.int64)
    beta = np.array([3 * f + Emb[v, 0] for v in range(NF)])       # 3f * 1 + eta_0, totally positive
    def Tp(X, Y):                                                 # T'(x, y) at the places v' of F'
        out = np.zeros(NFp)
        for vp in range(NFp):
            ws = [w for w in range(NF) if below[w] == vp]
            A = [sum(al[a][w] @ X[w] for w in ws) for a in range(2)]
            B = [sum(al[a][w] @ Y[w] for w in ws) for a in range(2)]
            out[vp] = sum(C[a, b] * A[a] * B[b] for a in range(2) for b in range(2)) + sum(beta[w] * X[w] @ Y[w] for w in ws)
        return out
    def T(X, Y):                                                  # T(x, y) at the places v of F
        out = np.zeros(NF)
        for j in range(NF):
            for l in range(NF):
                t = Tp(Emb[:, j, None] * X, Emb[:, l, None] * Y)
                out += d * d * np.array([t[below[v]] for v in range(NF)]) * dual[j] * dual[l]
        return out
    basis = [np.array([[Emb[v, i] * (c == 0), Emb[v, i] * (c == 1)] for v in range(NF)]) for c in range(s_) for i in range(NF)]
    for X, Y in itertools.combinations_with_replacement(basis[:4] + basis[-2:], 2):
        coords(Embp, Tp(X, Y))                                    # T' is O'-valued
        t = T(X, Y)
        coords(Emb, t)                                            # T is O-valued
        assert np.allclose(t, T(Y, X))
        for v in range(NF):                                       # T_v = d^2 T'_v'|M_v
            Xv, Yv = np.zeros_like(X), np.zeros_like(Y); Xv[v], Yv[v] = X[v], Y[v]
            assert abs(t[v] - d * d * Tp(Xv, Yv)[below[v]]) < 1e-6 * (1 + abs(t[v]))
        assert np.allclose(T(Emb[:, 1, None] * X, Y), Emb[:, 1] * t, rtol=1e-8, atol=1e-6)   # O-linear
    return r

def check_rank_one(p, NF, cF2):
    Emb, f = periods(p, NF)
    for _ in range(4):
        w = np.exp(rng.uniform(-6, 6, NF))
        degL = -0.5 * np.mean(np.log(w))
        Bz = (np.sqrt(w / NF)[:, None] * Emb).T                   # rows: basis eta_i in R^N with the mean metric
        assert abs(slope(Bz) - (degL - 0.5 * math.log(cF2))) < 1e-8
        R = lll(Bz)
        top = max(slope(R[:j]) for j in range(1, NF + 1))
        assert top <= degL + 0.5 * math.log(NF) + 1e-9, (p, NF, top - degL)
        Rd = lll(np.linalg.inv(Bz).T)                              # dual basis
        topd = max(slope(Rd[:j]) for j in range(1, NF + 1))
        assert topd <= -degL + math.log(cF2) + 0.5 * math.log(NF) + 1e-9
        assert -topd >= degL - math.log(p)                         # mu_min(Res L) >= deg L - ln p
    return top - degL, -topd - degL

def check_gauss(p, NF, Rbox=6):
    Emb, f = periods(p, NF)
    pts = np.array(list(itertools.product(range(-Rbox, Rbox + 1), repeat=NF)), dtype=float)
    for s in (1.0, 1.5):
        for _ in range(3):
            w0 = Emb @ rng.uniform(0, 1, NF)
            vals = pts @ Emb.T + w0
            tot = np.exp(-math.pi * np.mean(vals ** 2, axis=1) / s ** 2).sum()
            V = math.pi ** (NF / 2) / math.gamma(NF / 2 + 1) * 0.5 ** NF * NF ** (NF / 2)   # ball of radius 1/2 for tr
            bound = math.exp(math.pi / (4 * s * s)) * (math.sqrt(2) * s * math.sqrt(NF)) ** NF / V
            assert tot <= bound, (p, NF, s, tot, bound)

for p in (31, 61, 101):
    N = (p - 1) // 2
    ch = chain(N)
    for NF in sorted({d for d in range(1, N + 1) if N % d == 0}):
        _, _, cF2 = check_field(p, NF)
        if NF <= 5 and NF > 1:
            check_gauss(p, NF)
        if 1 < NF <= 30:
            a, b = check_rank_one(p, NF, cF2)
    rs = []
    for NFp, NF in zip(ch, ch[1:]):
        cp2, c2 = p ** (1 - 1 / NFp) / NFp, p ** (1 - 1 / NF) / NF
        assert cp2 / c2 <= NF // NFp + 1e-12                                                    # P2
        if NF <= 30:
            rs.append(check_descent(p, NF, NFp))
    print(f"  p={p}: N={N}, chain {ch}: P1-P3 on all subfields, P5 for N_F <= 30, P6 for N_F <= 5, "
          f"P4 on the steps of degree {rs} (fields of degree <= 30)")
# p = 701: chain degrees and the constants of P2 only (the fields are large)
N = 350; ch = chain(N); assert ch == [1, 2, 10, 50, 350] and max(b // a for a, b in zip(ch, ch[1:])) == 7
for NFp, NF in zip(ch, ch[1:]):
    assert (701 ** (1 - 1 / NFp) / NFp) / (701 ** (1 - 1 / NF) / NF) <= NF // NFp
print(f"  p=701: chain {ch}, largest step 7; c_F'^2 / c_F^2 <= [F:F'] on each step")
# P7: power-basis constants of Z[zeta_p]: tau_p^2 = p/(p-1), nu_p^2 = p^((p-2)/(p-1))/(p-1), mu_p^2 = 2(p-1)/p
for p in (31, 61, 101, 701):
    n = p - 1
    G = (1 + 1 / n) * np.eye(n) - np.ones((n, n)) / n        # ((1/n) Tr(zeta^(i-j))): Tr(zeta^t) = -1 for p not | t
    tr = lambda t: sum(math.cos(2 * math.pi * a * t / p) for a in range(1, p))
    assert all(abs(tr(t) / n - G[0, t]) < 1e-9 for t in range(1, 4))
    assert abs(np.linalg.eigvalsh(G).max() - p / (p - 1)) < 1e-9
    assert abs(np.linalg.inv(G).diagonal().max() - 2 * (p - 1) / p) < 1e-9
    nu2 = p ** ((p - 2) / (p - 1)) / (p - 1)
    assert abs(math.sqrt(p / (p - 1) / nu2) - p ** (1 / (2 * (p - 1)))) < 1e-12
print(f"  P7: tau_p/nu_p = p^(1/(2(p-1))) = {701 ** (1 / 1400):.5f} and mu_p^2 = {2 * 700 / 701:.4f} for p = 701; "
      f"nu_701 sqrt(8192) = {math.sqrt(701 ** (699 / 700) / 700 * 8192):.2f}")
print("all asserts passed")
