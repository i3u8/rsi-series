"""Checks of the deterministic inequalities behind Theorem 1 (closeness testing with learned buckets).

For a state s, an estimate sh (a state with ||sh - s||_F = e), dyadic buckets B_a of sh (eigenvalues in
(2^-(a+1), 2^-a] for a < J, the rest in B_J, J = ceil(log2(d^2/eps^2))), m = J + 1, delta0 = eps/m^2 and the set R of
buckets with true mass w_a = tr(P_a s) >= 3 delta0/32:
 (1) sum_{a in R} D_a w_a <= 6 ||s*||_{1/2} + d eps^2/3 + 7 d^{3/2} e + d^2 2^-J,
     where s* drops the smallest eigenvalues of s of total mass <= eps^2/20 and ||x||_{1/2} = (tr sqrt x)^2;
 (2) min(D_a, D_b) (w_a + w_b) <= 2 D_c w_c, c the bucket of the pair with the larger mass;
 (3) sum_{i in S} sqrt(mu_i) <= sum_{i in S} sqrt(lam_i) + |S|^{3/4} (sum_i (mu_i - lam_i)^2)^{1/4} (sorted spectra).
Run: python3 -I learned_buckets.py   (one core, under a minute)
"""
import numpy as np

rng = np.random.default_rng(20261201)


def haar(d):
    z = (rng.standard_normal((d, d)) + 1j * rng.standard_normal((d, d))) / np.sqrt(2)
    q, r = np.linalg.qr(z)
    return q * (np.diag(r) / np.abs(np.diag(r)))


def spectrum(d, kind):
    if kind == "flat":
        p = np.ones(d)
    elif kind == "heavy+light":  # K heavy directions and a light flat part of mass mu: the hard family
        k = int(rng.integers(1, max(2, d // 4)))
        mu = 10.0 ** rng.uniform(-4, -0.5)
        p = np.r_[np.full(k, (1 - mu) / k), np.full(d - k, mu / (d - k))]
        return p
    elif kind == "power":
        p = np.arange(1, d + 1, dtype=float) ** -rng.uniform(0.5, 3)
    elif kind == "pure+noise":
        p = np.r_[1.0, np.full(d - 1, 10.0 ** rng.uniform(-8, -2))]
    else:  # low rank
        p = np.r_[rng.random(int(rng.integers(1, 4))), np.zeros(d)][:d]
    return p / p.sum()


def project_to_states(h):
    w, v = np.linalg.eigh((h + h.conj().T) / 2)
    # Euclidean projection of the eigenvalues onto the simplex
    u = np.sort(w)[::-1]
    css = np.cumsum(u) - 1
    k = np.nonzero(u - css / np.arange(1, len(u) + 1) > 0)[0][-1]
    x = np.maximum(w - css[k] / (k + 1), 0)
    return (v * x) @ v.conj().T


def half_norm_star(lam, eps):
    lam = np.sort(lam)
    cut = np.searchsorted(np.cumsum(lam), eps ** 2 / 20, side="right")
    return np.sqrt(np.maximum(lam[cut:], 0)).sum() ** 2


worst1 = worst2 = worst3 = 0.0
for trial in range(600):
    d = int(rng.choice([8, 16, 32, 64]))
    eps = 10.0 ** rng.uniform(-3, -0.3)
    kind = rng.choice(["flat", "heavy+light", "power", "pure+noise", "low"])
    lam = spectrum(d, kind)
    u = haar(d)
    s = (u * lam) @ u.conj().T
    # estimate: random Hermitian error of Frobenius size e, or a rotation of the eigenbasis (leakage of heavy directions)
    e_target = 10.0 ** rng.uniform(-4, 0)
    if trial % 2 == 0:
        g = rng.standard_normal((d, d)) + 1j * rng.standard_normal((d, d))
        g = (g + g.conj().T) / 2
        sh = project_to_states(s + e_target * g / np.linalg.norm(g))
    else:
        w = haar(d)
        th = rng.uniform(0, 1) * e_target
        rot = w @ np.diag(np.exp(1j * th * rng.standard_normal(d))) @ w.conj().T
        sh = rot @ s @ rot.conj().T
    e = np.linalg.norm(sh - s)
    J = int(np.ceil(np.log2(d * d / eps ** 2)))
    m = J + 1
    delta0 = eps / m ** 2
    mu_, v = np.linalg.eigh(sh)
    lab = np.where(mu_ <= 2.0 ** -J, J, np.clip(np.floor(-np.log2(np.maximum(mu_, 1e-300))), 0, J - 1)).astype(int)
    D = np.array([np.sum(lab == a) for a in range(J + 1)])
    w = np.array([np.trace(v[:, lab == a].conj().T @ s @ v[:, lab == a]).real if D[a] else 0.0 for a in range(J + 1)])
    R = [a for a in range(J + 1) if D[a] and w[a] >= 3 * delta0 / 32]
    lhs = sum(D[a] * w[a] for a in R)
    rhs = 6 * half_norm_star(lam, eps) + d * eps ** 2 / 3 + 7 * d ** 1.5 * e + d * d * 2.0 ** -J
    assert lhs <= rhs * (1 + 1e-9), (trial, kind, lhs, rhs)
    worst1 = max(worst1, lhs / rhs)
    for a in range(J + 1):
        for b in range(J + 1):
            if D[a] and D[b]:
                c = a if w[a] >= w[b] else b
                l2, r2 = min(D[a], D[b]) * (w[a] + w[b]), 2 * D[c] * w[c]
                assert l2 <= r2 + 1e-12
                worst2 = max(worst2, l2 / r2 if r2 > 0 else 0)
    # (3) on the sorted spectra, S = indices of the buckets in R below level J
    mus, lams = np.sort(mu_)[::-1], np.sort(lam)[::-1]
    S = np.nonzero(np.isin(np.sort(lab), [a for a in R if a < J]))[0]
    if len(S):
        l3 = np.sqrt(np.maximum(mus[S], 0)).sum()
        r3 = np.sqrt(lams[S]).sum() + len(S) ** 0.75 * np.sum((mus - lams) ** 2) ** 0.25
        assert l3 <= r3 + 1e-12
        worst3 = max(worst3, l3 / r3)
print(f"(1) max lhs/rhs = {worst1:.3f}  (2) max = {worst2:.3f}  (3) max = {worst3:.3f}")
print("all asserts passed")
