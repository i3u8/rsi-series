"""Random tests of Theorems A, B (random seasonal systems with random, mostly reducible migration graphs,
2-4 patches, 2-4 seasons), on Lemma B1, and on the general fast-migration formula of Theorem C."""
import numpy as np
from proof_common import Lam, mu, lexpm, season_weights
rng = np.random.default_rng(7)
def system(n, K, p):
    sig = 0.1 + (1 - 0.1*K)*rng.dirichlet(np.ones(K)); rs, Ls = [], []
    for _ in range(K):
        L = rng.uniform(0.2, 2, (n, n))*(rng.random((n, n)) < p); np.fill_diagonal(L, 0)
        L -= np.diag(L.sum(0)); Ls.append(L); rs.append(rng.uniform(-2, 2, n))
    return sig, rs, Ls
worstA, worstB, worstB1, tight, nred = -np.inf, 0, 0, 0, 0
for trial in range(700):
    n, K = rng.integers(2, 5), rng.integers(2, 5); sig, rs, Ls = system(n, K, rng.choice([0.15, 0.3, 0.5]))
    m = np.exp(rng.uniform(-3, 1.5)); As = [np.diag(r) + m*L for r, L in zip(rs, Ls)]
    muA, muB = mu(As, sig, rs), mu(As, sig)
    assert muB <= muA + 1e-12
    nred += not (np.linalg.matrix_power((sum(Ls) > 0) + np.eye(n), n) > 0).all()
    for T in np.exp(rng.uniform(-4, 6, 3)):                         # Theorem A: all m, T
        g = Lam(As, sig, T) - muA; worstA = max(worstA, g); assert g <= 1e-9, (trial, T, g)
    e4, e6 = abs(Lam(As, sig, 1e4) - muB), abs(Lam(As, sig, 1e6) - muB)   # Theorem B
    assert e4 < 2e-2 and e6 < 3e-4, (trial, e4, e6)
    worstB = max(worstB, e6); tight += abs(muA - muB) < 1e-9
    s = 1e5; X = lexpm(As[0], s)/s; W = season_weights(As[0])       # Lemma B1
    assert ((X == -np.inf) == (W == -np.inf)).all()
    f = np.isfinite(W); e = abs(X[f] - W[f]).max(); worstB1 = max(worstB1, e); assert e < 3e-3
print(f"A  max Lambda(m, T) - mu_A = {worstA:.3e} over 2100 (system, T) pairs")
print(f"B  max |Lambda(m, 1e6) - mu_B| = {worstB:.3e}; mu_A = mu_B in {tight} of 700; averaged graph reducible in {nred}")
print(f"B1 max |(1/s) log exp(sA)_ji - w_ji| at s = 1e5: {worstB1:.3e}")

# Theorem C, general form: emigrating patches D_k send only to non-emigrating patches
worstC = 0
for trial in range(150):
    n, K = rng.integers(2, 5), rng.integers(2, 5); sig = 0.1 + (1 - 0.1*K)*rng.dirichlet(np.ones(K))
    T = np.exp(rng.uniform(-2, 3)); Ls, rs, P = [], [], np.eye(n); b = rng.uniform(-2, 2); common = trial % 2
    for k in range(K):
        D = rng.random(n) < 0.5; D[rng.integers(n)] = False        # at least one non-emigrating patch
        L = np.zeros((n, n))
        for i in np.where(D)[0]:
            for j in np.where(~D)[0]: L[j, i] = rng.uniform(0.2, 2)*(rng.random() < 0.6)
            if L[:, i].sum() == 0: L[np.where(~D)[0][0], i] = 1.0
        Q = np.where(D, 0.0, 1.0)*np.eye(n) + L/np.where(D, L.sum(0), 1.0)
        assert np.allclose(Q.sum(0), 1)
        L -= np.diag(L.sum(0)); r = rng.uniform(-2, 2, n)
        if common: r[~D] = b                                        # all sinks grow at b
        Ls.append(L); rs.append(r); P = np.diag(np.exp(sig[k]*T*r)) @ Q @ P
    lim = np.log(max(abs(np.linalg.eigvals(P))))/T
    if common: assert abs(lim - b) < 1e-9
    e = abs(Lam([np.diag(r) + 1e8*L for r, L in zip(rs, Ls)], sig, T) - lim)
    worstC = max(worstC, e); assert e < 1e-4, (trial, e)
print(f"C  max |Lambda(1e8, T) - formula| = {worstC:.3e} over 150 one-way systems")
print("all asserts passed")
