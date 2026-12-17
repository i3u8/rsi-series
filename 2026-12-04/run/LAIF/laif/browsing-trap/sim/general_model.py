"""General stage-graph browsing model: shared helpers for the general_*.py checks."""
import numpy as np


def rand_species(rng, k, H, back=True):
    """Random browse-free stage graph: forward chain plus random skips, backward moves, several entry stages."""
    Q = np.zeros((k, k))
    for c in range(k - 1):
        Q[c, c + 1] = rng.uniform(0.5, 3.0)                      # growth
    for c in range(k):
        for d in range(k):
            if c != d and rng.random() < 0.3 and (back or d > c):
                Q[c, d] += rng.uniform(0.1, 1.5)                 # skipping / browse-free regress
    Q -= np.diag(Q.sum(1))
    m = rng.uniform(0.0, 0.6, k) * (rng.random(k) < 0.8)
    r = rng.uniform(0.2, 2.0, k) * (rng.random(k) < 0.3)
    r[-1] = rng.uniform(0.5, 3.0)
    pi = rng.uniform(0.0, 2.0, (k, H)) * (rng.random((k, H)) < 0.7)
    pi[0] += 0.1
    al = rng.random(k) * (rng.random(k) < 0.6)
    al[0] += 0.2
    al /= al.sum()
    return dict(k=k, G0=Q - np.diag(m) - np.diag(r), r=r, pi=pi, al=al)


def Nmat(sp, Psi):
    return np.linalg.inv(-(sp["G0"] - np.diag(sp["pi"] @ Psi)))


def P(sp, Psi):
    return sp["al"] @ Nmat(sp, Psi) @ sp["r"]


def Lbar(sp, Psi):
    N = Nmat(sp, Psi)
    return np.array([sp["al"] @ N @ np.diag(sp["pi"][:, h]) @ N @ sp["r"] for h in range(len(Psi))]) / (sp["al"] @ N @ sp["r"])


def L2(sp, Psi):
    """Tilted second moments E~[L_h L_k]."""
    N = Nmat(sp, Psi)
    H = len(Psi)
    D = [np.diag(sp["pi"][:, h]) for h in range(H)]
    a, r = sp["al"], sp["r"]
    return np.array([[a @ N @ (D[h] @ N @ D[k] + D[k] @ N @ D[h]) @ N @ r for k in range(H)] for h in range(H)]) / (a @ N @ r)


def bvec(sp, Psi):
    """b_h = expected exposure per seed (all saplings, not only the escaping ones)."""
    return sp["al"] @ Nmat(sp, Psi) @ sp["pi"]
