"""Checks for the list decoding along cyclotomic subrings (README, Lemma 19 and Theorem 20).

Norm on R = Z[zeta_c]: ||x||^2 = (1/n) sum_sigma |sigma(x)|^2, n = phi(c); nu_d = (rd_(Q(zeta_d)) / phi(d))^(1/2).
v_J^J = J^(1/2) (1 + 1/J)^((J+1)/2) as in [1, Lemma 11.12].

  L1  nu_d >= nu_c for every d | c (c <= 400), via nu_d^(-2) = prod_(p | d) (1 - 1/p) p^(1/(p-1)) and factors >= 1
  L2  Z[zeta_d] with the norm of R has normalized determinant nu_d (c = 12, 15, 18, 20, 21, 27, 30, 45; all d | c, d >= 3)
  L3  the steps of the chain c = d_t, d_(i-1) = d_i / p_i (largest prime first) have degree phi(d_i)/phi(d_(i-1)) <= P(c)
  L4  J(gamma, c) = least J with v_J < gamma nu_c^(1/J), computed exactly with rationals via
      (gamma^(2J) nu_c^2)^n = gamma^(2Jn) |Delta_K| / n^n, agrees with floating point, and J <= max(J1(sqrt gamma),
      ceil(2 ln(1/nu_c) / ln gamma)), J1(x) = least J with v_J < x; list size (1 + 2/v_J)^(J-1)
  L5  real subfields F of Q(zeta_p): c_F^2 = p^(1 - 1/N_F)/N_F > 1 for p = 31, 61, 101, 701 and every N_F > 1
Run: python -I listdec_constants.py   (one core, a few seconds; numpy, sympy)
"""
import math
from fractions import Fraction
import numpy as np
from sympy import totient, primefactors, divisors

def nu2(d):
    return math.prod(p ** (1 - 1 / (p - 1)) / (p - 1) for p in primefactors(d)) if d > 2 else 1.0

def absdisc(c):                   # |Delta_K| = c^n / prod_(p | c) p^(n/(p-1))
    n = int(totient(c))
    D = Fraction(c) ** n
    for p in primefactors(c):
        D /= Fraction(p) ** (n // (p - 1))
    assert D.denominator == 1
    return int(D), n

vJJ2 = lambda J: Fraction((J + 1) ** (J + 1), J ** J)          # v_J^(2J)
vJ = lambda J: float(vJJ2(J)) ** (1 / (2 * J))

# L1
for c in range(3, 401):
    for d in divisors(c):
        assert nu2(d) >= nu2(c) - 1e-15, (c, d)
for p in range(3, 10 ** 4):
    if all(p % q for q in range(2, int(p ** 0.5) + 1)):
        assert (1 - 1 / p) * p ** (1 / (p - 1)) >= 1
print("  L1 nu_d >= nu_c for all d | c <= 400")

# L2
for c in (12, 15, 18, 20, 21, 27, 30, 45):
    n = int(totient(c))
    roots = [np.exp(2j * np.pi * g / c) for g in range(1, c) if math.gcd(g, c) == 1]
    for d in divisors(c):
        if d < 3:
            continue
        m = int(totient(d))
        V = np.array([[z ** (i * (c // d)) for z in roots] for i in range(m)])     # zeta_d^i, i < phi(d)
        G = (V @ V.conj().T).real / n
        nd = np.linalg.det(G) ** (1 / (2 * m))
        assert abs(nd - math.sqrt(nu2(d))) < 1e-9, (c, d, nd)
print("  L2 nd(Z[zeta_d]) = nu_d in the norm of Z[zeta_c]")

# L3
def chain(c):
    out, d = [c], c
    while d > 2:
        p = max(primefactors(d)); d //= p; out.append(d)
    return out[::-1]
for c in list(range(3, 401)) + [3 ** 9, 9 * 2 ** 12, 15 * 2 ** 12, 701]:
    ch = chain(c)
    steps = [int(totient(b)) // int(totient(a)) for a, b in zip(ch, ch[1:])]
    assert max(steps) <= max(primefactors(c)), (c, ch, steps)
print("  L3 relative degrees of the chain Z[zeta_(d_i)] are at most P(c)")

# L4
def J_exact(gamma, c):
    D, n = absdisc(c)
    J = 1
    while not (gamma ** (2 * J * n) * Fraction(D, n ** n) > vJJ2(J) ** n):     # v_J < gamma nu_c^(1/J)
        J += 1
    return J
def J1(x):
    J = 1
    while not vJ(J) < x:
        J += 1
    return J
rows = []
for c in (9, 15, 21, 27, 35, 45, 105):
    nu = math.sqrt(nu2(c))
    for gamma in (Fraction(11, 10), Fraction(3, 2), Fraction(2), Fraction(21, 10), Fraction(5, 2)):
        J = J_exact(gamma, c)
        g = float(gamma)
        assert vJ(J) * nu ** (-1 / J) < g and (J == 1 or vJ(J - 1) * nu ** (-1 / (J - 1)) >= g)
        assert J <= max(J1(math.sqrt(g)), math.ceil(2 * math.log(1 / nu) / math.log(g)))
        assert (J == 1) == (g * nu > 2)
        rows.append((c, g, J, (1 + 2 / vJ(J)) ** (J - 1)))
print("  L4 J(gamma, c) and list sizes:", ", ".join(f"c={c} g={g}: J={J}, list<={L:.1f}" for c, g, J, L in rows[:10]))

# L5
for p in (31, 61, 101, 701):
    N = (p - 1) // 2
    for NF in divisors(N):
        if NF > 1:
            assert p ** (1 - 1 / NF) / NF > 1, (p, NF)
print(f"  L5 c_F > 1 for every real subfield F of degree > 1 (p = 31, 61, 101, 701); p = 701, N_F = 2: "
      f"c_F = {math.sqrt(701 ** 0.5 / 2):.2f}")
print("all asserts passed")
