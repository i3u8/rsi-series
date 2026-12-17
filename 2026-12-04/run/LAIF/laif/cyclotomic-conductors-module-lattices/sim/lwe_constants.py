"""Checks for the constants and ring lemmas of Theorems 10 and 11 (README) on R = Z[zeta_c].

Norm: ||x||^2 = (1/n) sum_sigma |sigma(x)|^2, n = phi(c); nu_c = (rd_K / n)^(1/2); tau_c^2 = largest eigenvalue of the
Gram matrix ((1/n) Tr(zeta^(i-j)))_(i,j < n) of the power basis.  c~ = lcm(2, c), w = number of primes dividing gcd(q, c~).

  T1  tau_c^2 <= 3^(omega(c)+1), nu_c^(-2) <= 1.25^omega(c), so tau_c / nu_c <= sqrt(3) 2^omega(c)   (Lemma 12)
  T2  sum over the ideals a | qR of Nm(a)^(-1) <= 3 e^(2w) ln(2q)                                      (Lemma 13(a))
  T3  Pr[A1 in (R/qR)^(d x d) invertible] >= e^(-4w) / (2 ln^(1/2)(2q)), and >= 1/2 for primes q not dividing c~ (Lemma 13(b))
  T4  q prime: the number of ideals dividing qR is at most 2^n                                         (theta_q <= 2)
  T5  q prime, a ideal of R/qR of dimension kappa >= n/2: the coordinates j < n/2, and those j >= n - n/2,
      of its elements are surjective onto F_q^(n/2)                                                     (Lemma 13(c))
  T6  the Gram determinant of zeta^i z, z = (f, g), i < n, is Nm(f fbar + g gbar) nu_c^(2n)              (Theorem 11(b))
Run: python -I lwe_constants.py   (one core, under a minute; numpy, sympy)
"""
import itertools, math
import numpy as np
from sympy import totient, primefactors, factorint, cyclotomic_poly, Poly, symbols, GF, Matrix, n_order, isprime
from sympy.polys.matrices import DomainMatrix

x = symbols("x")
rng = np.random.default_rng(2)

def nu2(c):                       # rd_K / n = prod over p^e || c of p^(1 - 1/(p-1)) / (p - 1)
    return math.prod(p ** (1 - 1 / (p - 1)) / (p - 1) for p in primefactors(c))

def gram(c):
    n = int(totient(c))
    tr = lambda t: sum(np.cos(2 * np.pi * g * t / c) for g in range(1, c + 1) if math.gcd(g, c) == 1)
    T = {t: tr(t) / n for t in range(-n + 1, n)}
    return np.array([[T[i - j] for j in range(n)] for i in range(n)])

# T1
for c in [3, 5, 7, 9, 12, 15, 21, 27, 30, 35, 45, 60, 63, 77, 81, 90, 105, 125, 135, 165, 175, 195, 210, 231]:
    n, om = int(totient(c)), len(primefactors(c))
    G = gram(c)
    t2 = np.linalg.eigvalsh(G).max()
    assert t2 <= 3 ** (om + 1) + 1e-9 and 1 / nu2(c) <= 1.25 ** om + 1e-12, c
    assert math.sqrt(t2 / nu2(c)) <= math.sqrt(3) * 2 ** om, c
    lmin = np.linalg.eigvalsh(G).min()
    print(f"  T1 c={c:3d} n={n:3d} tau_c={math.sqrt(t2):.3f} nu_c={math.sqrt(nu2(c)):.3f} tau/nu={math.sqrt(t2 / nu2(c)):.3f}"
          f" <= {math.sqrt(3) * 2 ** om:.2f};  max_j (G^-1)_jj={np.linalg.inv(G).diagonal().max():.2f}")
for p in itertools.takewhile(lambda p: p < 10 ** 5, (p for p in range(3, 10 ** 5) if isprime(p))):
    assert (p - 1) * p ** (1 / (p - 1)) / p <= 1.25        # factor of nu_c^(-2) per prime

def primes_above(c, p):           # (number g, norm p^f, ramification e) of the primes of R above p
    v = 0; cc = c
    while cc % p == 0: cc //= p; v += 1
    f = 1 if cc <= 2 else n_order(p, cc)
    return int(totient(cc)) // f, p ** f, int(totient(p ** v))

# T2, T3
for c in [6, 9, 12, 15, 21, 27, 30, 45, 63, 105]:
    ce = c if c % 2 == 0 else 2 * c
    n = int(totient(c))
    for q in [2, 3, 4, 5, 7, 9, 12, 15, 30, 37, 64, 97, 101, 210, 211, 3 ** 5, 7681, 2 ** 13, 12289, 30030]:
        w = len(set(primefactors(q)) & set(primefactors(ce)))
        S, inv = 1.0, {}
        for p, a in factorint(q).items():
            g, N, e = primes_above(c, p)
            S *= sum(N ** -j for j in range(a * e + 1)) ** g
        for d in (1, 2, 4):
            pr = 1.0
            for p in factorint(q):
                g, N, _ = primes_above(c, p)
                pr *= math.prod(1 - N ** -l for l in range(1, d + 1)) ** g
            assert pr >= math.exp(-4 * w) / (2 * math.sqrt(math.log(2 * q))), (c, q, d)
            if isprime(q) and ce % q:
                assert pr >= 0.5, (c, q, d)
        assert S <= 3 * math.exp(2 * w) * math.log(2 * q), (c, q, S)
    print(f"  T2/T3 c={c}: ideal sums and invertibility bounds hold for 20 moduli q")

# T4, T5
for c in [9, 12, 15, 21, 27, 7, 11]:
    n = int(totient(c))
    for q in [2, 3, 5, 7, 11, 13, 29, 43]:
        _, facs = Poly(cyclotomic_poly(c, x), x, modulus=q).factor_list()
        fl = [f for f, m in facs for _ in range(m)]
        assert len(fl) <= n
        divisors = {tuple(Poly(1, x, modulus=q).mul(math.prod(S, start=Poly(1, x, modulus=q))).all_coeffs())
                    for k in range(len(fl) + 1) for S in itertools.combinations(fl, k)}
        assert len(divisors) <= 2 ** n
        for gc in divisors:
            gpoly = Poly(list(gc), x, modulus=q)
            kappa = n - gpoly.degree()
            if kappa < n - n // 2:
                continue
            rows = [Poly(x ** i, x, modulus=q).mul(gpoly).all_coeffs()[::-1] for i in range(kappa)]
            rows = [[int(r[j]) % q if j < len(r) else 0 for j in range(n)] for r in rows]
            M = DomainMatrix([[GF(q)(v) for v in r] for r in rows], (kappa, n), GF(q))
            lo = M.extract(list(range(kappa)), list(range(n // 2)))
            hi = M.extract(list(range(kappa)), list(range(n - n // 2, n)))
            assert lo.rank() == n // 2 and hi.rank() == n // 2, (c, q, gc)
    print(f"  T4/T5 c={c}: theta_q <= 2 and the information-set property hold for 8 primes q")

# T6
for c in [5, 9, 12, 15, 21]:
    n = int(totient(c))
    roots = [np.exp(2j * np.pi * g / c) for g in range(1, c) if math.gcd(g, c) == 1]
    for _ in range(3):
        f, h = rng.integers(-3, 4, n), rng.integers(-3, 4, n)
        ev = lambda a, z: sum(a[i] * z ** i for i in range(n))
        u = [abs(ev(f, z)) ** 2 + abs(ev(h, z)) ** 2 for z in roots]
        V = np.array([[z ** i for z in roots] for i in range(n)])      # row i: embeddings of zeta^i
        Gz = np.array([[sum(V[i, t] * np.conj(V[j, t]) * u[t] for t in range(n)) for j in range(n)]
                       for i in range(n)]).real / n
        assert abs(np.linalg.slogdet(Gz)[1] - (sum(np.log(u)) + n * math.log(nu2(c)))) < 1e-6, c
    print(f"  T6 c={c}: det Gram(zeta^i z) = Nm(u) nu_c^(2n)")
print("all asserts passed")
