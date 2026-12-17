# Check of the quantum DS lower bound on small pseudo-cubes: for random POVMs on t copies of the quantum examples
# psi_h = sqrt(1-w) |0,0> + sqrt(w/m) sum_i |i, h_i>, the success of guessing coordinate i, averaged over each i-class,
# is at most 1/|class| + tau with tau = sqrt(1 - ov^2), ov = (1 - w/m)^t (pairwise overlap of i-neighbours).
import itertools, numpy as np
rng = np.random.default_rng(0)
def is_pseudocube(H, m):
    S = set(H)
    return all(any(g != h and all(g[j] == h[j] for j in range(m) if j != i) for g in S) for h in S for i in range(m))
hexagon = [(0,0),(0,1),(1,1),(1,2),(2,2),(2,0)]          # 2-dim pseudo-cube over 3 labels, not a binary cube
assert is_pseudocube(hexagon, 2)
def states(H, m, k, w, t):
    out = []
    for h in H:
        v = np.zeros((m+1)*k); v[0] = np.sqrt(1-w)
        for i in range(m): v[(i+1)*k + h[i]] = np.sqrt(w/m)
        s = v
        for _ in range(t-1): s = np.kron(s, v)
        out.append(s)
    return out
def random_povm(D, K):
    A = rng.normal(size=(K, D, D)) + 1j*rng.normal(size=(K, D, D)); P = np.einsum('kab,kcb->kac', A, A.conj())
    w, U = np.linalg.eigh(P.sum(0)); R = U @ np.diag(w**-0.5) @ U.conj().T
    return [R @ p @ R for p in P]
H, m, k = hexagon, 2, 3
for w, t in [(0.1, 1), (0.1, 2), (0.3, 2)]:
    psi = states(H, m, k, w, t); ov = (1 - w/m)**t; tau = np.sqrt(1 - ov**2)
    for h, g in itertools.combinations(range(len(H)), 2):
        if sum(a != b for a, b in zip(H[h], H[g])) == 1: assert abs(abs(psi[h] @ psi[g]) - ov) < 1e-12
    for _ in range(20):
        for i in range(m):
            E = random_povm(len(psi[0]), k)              # outcome = guess of coordinate i
            for key in set(tuple(x for j, x in enumerate(h) if j != i) for h in H):
                cls = [n for n, h in enumerate(H) if tuple(x for j, x in enumerate(h) if j != i) == key]
                succ = np.mean([np.real(psi[n] @ E[H[n][i]] @ psi[n]) for n in cls])
                assert succ <= 1/len(cls) + tau + 1e-12, (succ, len(cls), tau)
print("pseudo-cube check passed: overlaps exact, class success <= 1/s + tau for random POVMs")
