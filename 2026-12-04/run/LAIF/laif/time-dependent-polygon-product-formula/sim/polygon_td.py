"""Polygon product formula for a time-dependent Hamiltonian H(t) = A(t) + B(t) + C(t) on 3 qubits.

Each term is analytic in t and does not commute with itself at different times.

Stages: frozen Strang stage at the auxiliary midpoint mu = (k + 1/2) d, durations d g(mu) with g = f',
terms evaluated at physical time f(mu); r stages, no tail stage; polygon product of Q(d_j)^{+-1},
d_j = d sin(pi j / 2q), leftmost factor j = 1.
Asserts that the error of the polygon circuit decays with order about 2q in d.
"""
import numpy as np
from functools import reduce
from scipy.linalg import expm
from scipy.integrate import solve_ivp

X = np.array([[0, 1], [1, 0]], complex); Z = np.diag([1., -1]).astype(complex); I2 = np.eye(2); Y = np.array([[0, -1j], [1j, 0]])
kron = lambda *ms: reduce(np.kron, ms)
n = 3
def site(op, i): return kron(*[op if k == i else I2 for k in range(n)])
XS = [site(X, i) for i in range(n)]
ZZ = [site(Z, i) @ site(Z, (i + 1) % n) for i in range(n)]
ZS = [site(Z, i) for i in range(n)]

YS = [site(Y, i) for i in range(n)]
XX = [site(X, i) @ site(X, (i + 1) % n) for i in range(n)]
def A(t): return sum(np.cos(2.1 * t + i) * XS[i] + np.sin(2.1 * t + i) * YS[i] for i in range(n)) / n
def B(t): return sum((0.5 + 0.4 * np.sin(1.7 * t + 0.5 * i)) * ZZ[i] + 0.3 * np.cos(1.3 * t) * XX[i] for i in range(n)) / n
def C(t): return sum(0.6 * np.cos(t + i) * ZS[i] + 0.3 * np.sin(2 * t) * YS[i] for i in range(n)) / n
TERMS = [A, B, C]

def exact():
    d = 2 ** n
    rhs = lambda t, y: (-1j * sum(h(t) for h in TERMS) @ y.reshape(d, d)).ravel()
    sol = solve_ivp(rhs, (0, 1), np.eye(d, dtype=complex).ravel(), method="DOP853", rtol=1e-13, atol=1e-14)
    return sol.y[:, -1].reshape(d, d)

f = lambda s: 1 - np.exp(1 - np.exp(s))

g = lambda s: np.exp(1 + s - np.exp(s))

def stage(mu, delta):
    tm, dt = f(mu), delta * g(mu)
    half = [expm(-0.5j * dt * h(tm)) for h in TERMS[:-1]]
    mid = expm(-1j * dt * TERMS[-1](tm))
    return reduce(np.matmul, half + [mid] + half[::-1])

def Q(delta, eta):
    r = int(np.ceil(np.log(1 + np.log(1 / eta)) / delta))
    U = np.eye(2 ** n, dtype=complex)
    for k in range(r):
        U = stage((k + 0.5) * delta, delta) @ U
    return U

def polygon(delta, q, eta):
    V = np.eye(2 ** n, dtype=complex)
    for j in range(1, 2 * q):                     # leftmost factor j = 1
        Qj = Q(delta * np.sin(np.pi * j / (2 * q)), eta)
        V = V @ (Qj if j % 2 else Qj.conj().T)
    return V

if __name__ == "__main__":
    U = exact()
    assert np.allclose(U.conj().T @ U, np.eye(2 ** n), atol=1e-10)
    for h in TERMS:   # every term fails to commute with itself at different times
        assert np.linalg.norm(h(0.1) @ h(0.8) - h(0.8) @ h(0.1)) > 1e-2
    for q, ds in [(1, [0.2, 0.1, 0.05]), (2, [0.4, 0.2, 0.1]), (3, [0.6, 0.4, 0.27]), (4, [0.8, 0.6, 0.45])]:
        errs = [np.linalg.norm(polygon(d, q, eta=1e-3 * d ** (2 * q + 2)) - U, 2) for d in ds]
        slopes = [np.log(errs[i] / errs[i + 1]) / np.log(ds[i] / ds[i + 1]) for i in range(len(ds) - 1)]
        print(f"q={q} errs=" + " ".join(f"{e:.2e}" for e in errs) + " slopes=" + " ".join(f"{s:.2f}" for s in slopes))
        assert slopes[-1] > 2 * q - 0.4, (q, slopes)
    print("ALL OK")
