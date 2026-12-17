"""Checks for the verification lower bound family (README.md, Theorem 4(b)).

mu = identity (m_i w_i), n divisible by 4, q = n/4. Man i: upper women w_{i+1..i+q}, then w_i, then the rest
by offset; woman j likewise with men. Candidates (i, j): offset d = j - i mod n in [q+1, 3q-1].
Flip (i, j): swap w_j with upper slot g(d) in m_i's list, and m_i with upper slot g(i - j) in w_j's list.
Asserts: base stable; each single flip makes (m_i, w_j) blocking; every list/rank query depends on <= 2 candidates.
"""
import itertools, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # -I drops the script dir
from lb_family import stable


def base(n):
    q = n // 4
    lst = lambda i: [(i + t) % n for t in range(1, q + 1)] + [i] + [(i + t) % n for t in range(q + 1, n)]
    return [lst(i) for i in range(n)], [lst(j) for j in range(n)]


def slot(d, n):
    q = n // 4
    return (d - q - 1) % q


def flip(n, i, j):
    men, women = base(n)
    men = [l[:] for l in men]; women = [l[:] for l in women]
    a, b = men[i].index(j), slot((j - i) % n, n)
    men[i][a], men[i][b] = men[i][b], men[i][a]
    a, b = women[j].index(i), slot((i - j) % n, n)
    women[j][a], women[j][b] = women[j][b], women[j][a]
    return men, women


def answers(men, women):
    n = len(men)
    out = {}
    for side, L in (("m", men), ("w", women)):
        for a in range(n):
            for k in range(n):
                out[(side, "L", a, k)] = L[a][k]
                out[(side, "R", a, k)] = L[a].index(k)
    return out


if __name__ == "__main__":
    for n in (8, 12, 16):
        q = n // 4
        mu = list(range(n))
        men, women = base(n)
        assert stable(men, women, mu)
        C = [(i, j) for i in range(n) for j in range(n) if q + 1 <= (j - i) % n <= 3 * q - 1]
        assert len(C) == n * (n // 2 - 1)
        A0 = answers(men, women)
        dep = {k: 0 for k in A0}
        for i, j in C:
            M, W = flip(n, i, j)
            assert not stable(M, W, mu)
            rm, rw = M[i].index(j), W[j].index(i)
            assert rm < M[i].index(i) and rw < W[j].index(j)  # (m_i, w_j) blocks
            for k, v in answers(M, W).items():
                dep[k] += v != A0[k]
        assert max(dep.values()) <= 2
        print(f"n={n}: |C|={len(C)}, max candidates per query={max(dep.values())}, ADV >= sqrt(|C|/2) = {(len(C)/2)**0.5:.2f}")
    print("verify_lb: all asserts passed")
