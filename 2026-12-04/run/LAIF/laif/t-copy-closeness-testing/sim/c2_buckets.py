"""C2 checks: closeness testing with buckets learned from a Frobenius-accurate estimate.

(1) Pair bound. sh = a state with ||sh - s||_F = e, buckets B_a = eigenvectors of sh with eigenvalue in
    (2^-(a+1), 2^-a] for a < J and eigenvalue <= 2^-J for a = J.  For every pair (a, b), U = B_a + B_b,
    r = min(dim B_a, dim B_b) (r = dim B_a if a = b):
        sqrt(dim U) * r * ||P_U s P_U||_F <= 2 sqrt(2) d + d^2 2^-J + d^{3/2} e.
(2) tr(r s) <= ||s||_F (||s||_F + ||r - s||_F).
Run: python3 -I c2_buckets.py   (one core, a few seconds)
"""
import numpy as np

rng = np.random.default_rng(20261201)


def haar(d):
    z = (rng.standard_normal((d, d)) + 1j * rng.standard_normal((d, d))) / np.sqrt(2)
    q, r = np.linalg.qr(z)
    return q * (np.diag(r) / np.abs(np.diag(r)))


def state(spec):
    u = haar(len(spec))
    return (u * spec) @ u.conj().T


def spectrum(d, kind):
    if kind == "flat":
        p = np.ones(d)
    elif kind == "heavy+bulk":  # k heavy directions over a flat bulk, the hard case of the purity term
        k = int(rng.integers(1, d // 2))
        p = np.r_[np.full(k, rng.uniform(1, 10) * d / k), np.ones(d - k)]
    elif kind == "power":
        p = np.arange(1, d + 1, dtype=float) ** -rng.uniform(0.5, 3)
    else:  # low rank
        p = np.r_[rng.random(int(rng.integers(1, 4))), np.zeros(d)][:d]
    return p / p.sum()


def fro(x):
    return np.linalg.norm(x, "fro")


def tr1(x):
    return np.abs(np.linalg.eigvalsh((x + x.conj().T) / 2)).sum() if np.allclose(x, x.conj().T) \
        else np.linalg.svd(x, compute_uv=False).sum()


def buckets(sh, J):
    mu, v = np.linalg.eigh(sh)
    lab = np.where(mu <= 2.0 ** -J, J, np.clip(np.floor(-np.log2(np.maximum(mu, 1e-300))), 0, J - 1)).astype(int)
    return [v[:, lab == a] for a in range(J + 1)]


worst1 = worst3 = 0.0
for trial in range(400):
    d = int(rng.choice([8, 16, 32, 64]))
    t = int(d ** rng.uniform(1.0, 2.0))
    s = state(spectrum(d, rng.choice(["flat", "heavy+bulk", "power", "low"])))
    # estimate: a state at Frobenius distance about sqrt(d/t) (mixture with a random state, then a small rotation)
    sh = (1 - 0.3) * s + 0.3 * state(spectrum(d, "power"))
    w = haar(d)
    th = rng.uniform(0, 0.3)
    rot = np.real_if_close(w @ np.diag(np.exp(1j * th * rng.standard_normal(d))) @ w.conj().T)
    sh = rot @ sh @ rot.conj().T
    e = fro(sh - s)
    J = int(np.ceil(np.log2(np.sqrt(t))))
    B = buckets(sh, J)
    bound = 2 * np.sqrt(2) * d + d * d * 2.0 ** -J + d ** 1.5 * e
    for a in range(J + 1):
        for b in range(a, J + 1):
            if B[a].shape[1] == 0 or B[b].shape[1] == 0:
                continue
            V = np.hstack([B[a], B[b]]) if a != b else B[a]
            r = min(B[a].shape[1], B[b].shape[1])
            lhs = np.sqrt(V.shape[1]) * r * fro(V.conj().T @ s @ V)
            assert lhs <= bound * (1 + 1e-9), (trial, a, b, lhs, bound)
            worst1 = max(worst1, lhs / bound)
    # (2)
    rho = state(spectrum(d, rng.choice(["flat", "heavy+bulk", "power", "low"])))
    lhs3, rhs3 = np.trace(rho @ s).real, fro(s) * (fro(s) + fro(rho - s))
    assert lhs3 <= rhs3 + 1e-12
    worst3 = max(worst3, lhs3 / rhs3)

# (1b) estimates that move eigenvalues across bucket edges, e about sqrt(d/t), and a planted case that needs the e term:
# a heavy direction of weight lam that a flat estimate puts into the bulk bucket gives lhs about d^{3/2} e.
worst1b, planted = 0.0, 0.0
for trial in range(200):
    d = int(rng.choice([16, 32, 64]))
    t = int(d ** rng.uniform(1.0, 2.0)) if trial % 2 == 0 else d * d
    if trial % 2 == 1:
        d = 48  # 1/d lies strictly inside a bucket
        t = d * d
    J = int(np.ceil(np.log2(np.sqrt(t))))
    u = haar(d)
    if trial % 2 == 0:  # edges: eigenvalues 2^-a, estimate halves some of them (crosses one bucket edge)
        p = 2.0 ** -rng.integers(1, J + 2, size=d).astype(float)
        p /= p.sum()
        q = p * np.where(rng.random(d) < 0.5, 0.5, 1.0)
        q /= q.sum()
        e_target = np.sqrt(d / t)
        q = p + (q - p) * min(1.0, e_target / np.linalg.norm(q - p))
    else:  # planted: the estimate is flat, so the heavy direction sits in the bulk bucket
        lam = rng.uniform(0.6, 0.9)
        p = np.r_[lam, np.full(d - 1, (1 - lam) / (d - 1))]
        q = np.full(d, 1.0 / d)
    s_, sh_ = (u * p) @ u.conj().T, (u * q) @ u.conj().T
    e = fro(sh_ - s_)
    B = buckets(sh_, J)
    full = 2 * np.sqrt(2) * d + d * d * 2.0 ** -J + d ** 1.5 * e
    no_e = 2 * np.sqrt(2) * d + d * d * 2.0 ** -J
    for a_ in range(J + 1):
        for b_ in range(a_, J + 1):
            if B[a_].shape[1] == 0 or B[b_].shape[1] == 0:
                continue
            V = np.hstack([B[a_], B[b_]]) if a_ != b_ else B[a_]
            r = min(B[a_].shape[1], B[b_].shape[1])
            lhs = np.sqrt(V.shape[1]) * r * fro(V.conj().T @ s_ @ V)
            assert lhs <= full * (1 + 1e-9), (trial, lhs, full)
            worst1b = max(worst1b, lhs / full)
            if trial % 2 == 1:
                planted = max(planted, lhs / no_e)
assert planted > 1, planted  # without the d^{3/2} e term the inequality fails on the planted case
print(f"(1b) max lhs/bound = {worst1b:.3f}; planted case: lhs / bound without e term = {planted:.2f} > 1")
print(f"(1) max lhs/bound = {worst1:.3f}  (2) max ratio = {worst3:.3f}")
print("all asserts passed")
