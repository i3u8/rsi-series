"""Collective ladder protocol for x ~ (1-sigma) b (qubits), exact evaluation on sigma^{(x)N}.

Basis of one copy: up = b_perp, down = b.  J_- = sum_i |b><b_perp|_i lowers m.
T = -J_-/(N shat),  tau = -<b_perp|sigma|b>/s,  s = <b_perp|sigma|b_perp>,  x ~ b + tau b_perp.
On the spin-j block:  W|m> = ( sqrt(p_m) |b>|m> + sqrt(p_{m-1}) t_m |b_perp>|m-1> ) / sqrt(n_m),
t_m = -sqrt((j+m)(j-m+1))/(N shat), u_m = t_m^2, n_m = p_m + u_m p_{m-1}.
W is an isometry for every positive sequence p (different m give different total J_z).
Order k: p^(0)_m = 1/(1+u_m),  p^(k)_m = 1/(1 + u_m p^(k-1)_{m-1} / p^(k-1)_m).
"""
import numpy as np
from scipy.linalg import eigh_tridiagonal
from scipy.special import gammaln


def ladder(j, N, shat):
    m = np.arange(-j, j + 1)                      # index i <-> m = -j + i
    u = (j + m) * (j - m + 1) / (N * shat) ** 2   # u_m, u_{-j} = 0
    return m, u


def pseq(u, k, j=None, N=None, shat=None):
    """p^(k)_m = 1/(1 + u_m p^(k-1)_{m-1}/p^(k-1)_m), p^(0)_m = 1/(1+u_m).
    Below m = -j the polynomial u is continued (k extra points), so the iterates stay smooth."""
    if k == 0:
        return 1.0 / (1.0 + u)
    me = np.arange(-j - k, j + 1)
    ue = (j + me) * (j - me + 1) / (N * shat) ** 2
    p = 1.0 / (1.0 + ue)
    for _ in range(k):
        pm = np.append(p[0], p[:-1])
        p = 1.0 / (1.0 + ue * pm / p)
    return p[k:]


def nseq(u, p):
    pm = np.append(p[0], p[:-1])                  # p_{m-1} (value at m=-j irrelevant, u=0)
    return p + u * pm


def sup_consts(N, shat, k, jstep=1):
    """a = sup sqrt(p_m/n_{m+1}) (n_{j+1} := n_j), eps = sup sqrt(p_m)|n_{m+1}^-1/2 - n_m^-1/2|,
    emax = sup |n_m - 1|, over all j <= N/2 and all m."""
    a = e = emax = 0.0
    j = N / 2.0
    while j >= 0:
        m, u = ladder(j, N, shat)
        p = pseq(u, k, j, N, shat)
        n = nseq(u, p)
        assert np.all(p > 0) and np.all(n > 0)
        a = max(a, np.sqrt(p[-1] / n[-1]))
        emax = max(emax, np.max(np.abs(n - 1)))
        if len(m) > 1:
            a = max(a, np.max(np.sqrt(p[:-1] / n[1:])))
            e = max(e, np.max(np.sqrt(p[:-1]) * np.abs(n[1:] ** -0.5 - n[:-1] ** -0.5)))
        j -= jstep
    return a, e, emax


def infidelity(N, lam, theta, k, shat=None, jmin_w=1e-18, ntop=80):
    """Exact infidelity of the order-k protocol on sigma^{(x)N}; sigma has eigenvalues lam, 1-lam,
    Bloch vector (1-2lam)(sin theta, 0, cos theta) in the basis (b_perp, b)."""
    rho = 1 - 2 * lam
    s = (1 + rho * np.cos(theta)) / 2
    c = rho * np.sin(theta) / 2
    tau = -c / s
    if shat is None:
        shat = s
    beta = np.log((1 - lam) / lam)
    logZ = N * np.log(lam ** -0.5 * (1 - lam) ** -0.5)   # sigma = e^{beta n.S} sqrt(lam(1-lam))
    rbb = rpp = rpb = 0.0
    tot = 0.0
    j = N / 2.0
    while j >= 0:
        kk = N / 2.0 - j
        logmult = gammaln(N + 1) - gammaln(kk + 1) - gammaln(N - kk + 1) + np.log((2 * j + 1) / (N - kk + 1))
        if logmult + beta * j - logZ < np.log(jmin_w) - 5:
            j -= 1
            continue
        m, u = ladder(j, N, shat)
        d = len(m)
        off = np.sin(theta) / 2 * np.sqrt((j - m[:-1]) * (j + m[:-1] + 1))
        top = min(d, ntop)
        if d == 1:
            ev, V = np.array([0.0]), np.ones((1, 1))
        else:
            ev, V = eigh_tridiagonal(np.cos(theta) * m, off, select='i', select_range=(d - top, d - 1))
        w = np.exp(beta * ev + logmult - logZ)             # eigenvalues of n.J are -j..j
        Rd = (V ** 2) @ w                                  # diagonal of the spin state
        Rs = (V[1:] * V[:-1]) @ w                          # first subdiagonal
        tot += Rd.sum()
        p = pseq(u, k, j, N, shat)
        n = nseq(u, p)
        t = -np.sqrt(u)
        rbb += np.sum(Rd * p / n)
        pm = np.append(p[0], p[:-1])
        rpp += np.sum(Rd * u * pm / n)
        # <b_perp|rho|b> = sum_m A_perp(m) A_b(m-1) R[m, m-1]
        rpb += np.sum(np.sqrt(pm[1:]) * t[1:] / np.sqrt(n[1:]) * np.sqrt(p[:-1] / n[:-1]) * Rs)
        j -= 1
    assert abs(tot - 1) < 1e-9, tot
    assert abs(rbb + rpp - tot) < 1e-9
    F = (rbb + tau ** 2 * rpp + 2 * tau * rpb) / (1 + tau ** 2) / tot
    D = (s - c * c) / (N * shat ** 2 * (1 + tau ** 2)) + tau ** 2 / (1 + tau ** 2) * (s / shat - 1) ** 2
    return 1 - F, D, tau
