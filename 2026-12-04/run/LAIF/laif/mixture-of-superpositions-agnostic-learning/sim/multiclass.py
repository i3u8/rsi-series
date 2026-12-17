# Check: for labels in [k], a distribution D' supported on two labels g0(x) != g1(x) per point has MOS example
# rho_{D'} = V rho_D V^dag, where D is the binary distribution (label b <-> g_b(x)) and V = sum_x |x><x| (x) (|g0(x)><0| + |g1(x)><1|).
import itertools, numpy as np
rng = np.random.default_rng(1)
def mos(DX, cond, k):  # cond[x] = probability vector over [k]; MOS = E_f |psi_f><psi_f|, labels independent
    n = len(DX); rho = np.zeros((n*k, n*k))
    for f in itertools.product(range(k), repeat=n):
        w = np.prod([cond[x][f[x]] for x in range(n)])
        if w == 0: continue
        psi = np.zeros(n*k); psi[[x*k + f[x] for x in range(n)]] = np.sqrt(DX); rho += w*np.outer(psi, psi)
    return rho
for k in (3, 4):
    for n in (2, 3):
        for _ in range(5):
            DX = rng.dirichlet(np.ones(n)); p1 = rng.random(n)
            g = [rng.choice(k, 2, replace=False) for _ in range(n)]
            condb = [np.array([1-p1[x], p1[x]]) for x in range(n)]
            condk = [np.zeros(k) for _ in range(n)]
            for x in range(n): condk[x][g[x][0]] = 1-p1[x]; condk[x][g[x][1]] = p1[x]
            V = np.zeros((n*k, n*2))
            for x in range(n): V[x*k + g[x][0], x*2] = 1; V[x*k + g[x][1], x*2 + 1] = 1
            assert np.allclose(mos(DX, condk, k), V @ mos(DX, condb, 2) @ V.T, atol=1e-12)
print("multiclass MOS = isometric image of binary MOS verified, k = 3, 4, n = 2, 3")
