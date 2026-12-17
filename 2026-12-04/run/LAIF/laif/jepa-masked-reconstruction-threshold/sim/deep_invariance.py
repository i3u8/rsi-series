"""Exact nu-invariance for deep encoders (with asserts). With T_v = I + (sigma/sqrt(nu + sigma^2) - 1) B_v B_v^T the data
(T1 x1, T2 x2) have the law of the model at nu = 0. Sample whitening turns T into an orthogonal map O_v of the whitened
samples, a linear first layer absorbs O_v, and gradient descent commutes with it. So an MLP trained by full-batch gradient
descent on whitened inputs, with a loss that sees the data only through the embeddings (latent prediction with SIGReg or
with batch whitening) or with a whitened reconstruction target, gives the same embeddings on the original data as the MLP
trained on the transformed data from the rotated initialization. Controls: a raw reconstruction target, and Adam.
The SIGReg run amplifies round-off over the steps; its difference is compared with that of an initialization changed
by 1e-14."""
import numpy as np, torch

torch.set_default_dtype(torch.float64); torch.set_num_threads(1)
rng = np.random.default_rng(11)
d, r, q, sig, nu, n, h = 12, 2, 3, 0.5, 50.0, 400, 32
a = np.array([1.0, 0.7])
Q, _ = np.linalg.qr(rng.standard_normal((d, r + 2 * q)))
A = Q[:, :r] * a; B1 = Q[:, r:r + q]; B2 = Q[:, r + q:]
T = [np.eye(d) + (sig / np.sqrt(nu + sig**2) - 1) * B @ B.T for B in (B1, B2)]
s = rng.standard_normal((n + 1000, r))
X = [s @ A.T + np.sqrt(nu) * rng.standard_normal((n + 1000, q)) @ B.T + sig * rng.standard_normal((n + 1000, d)) for B in (B1, B2)]
Y = [x @ t.T for x, t in zip(X, T)]                      # the same samples, mapped to the law at nu = 0


def zca(x):
    m = x[:n].mean(0); c = x[:n] - m; w, V = np.linalg.eigh(c.T @ c / n)
    return m, V @ np.diag(w**-0.5) @ V.T


ZX = [zca(x) for x in X]; ZY = [zca(y) for y in Y]
O = [zy[1] @ t @ np.linalg.inv(zx[1]) for zx, zy, t in zip(ZX, ZY, T)]
for o in O:
    assert np.allclose(o @ o.T, np.eye(d), atol=1e-9)
U = [torch.tensor((x - z[0]) @ z[1]) for x, z in zip(X, ZX)]     # whitened samples (train and test), original data
V = [torch.tensor((y - z[0]) @ z[1]) for y, z in zip(Y, ZY)]     # whitened samples of the transformed data
for u, v, o in zip(U, V, O):
    assert torch.allclose(v, u @ torch.tensor(o).T, atol=1e-9)  # v = O u for every sample


def net(seed, Oin, din, dout, Oout=None, eps=0.0):
    g = torch.Generator().manual_seed(seed)
    W1 = torch.randn(h, din, generator=g) / din**0.5; b1 = torch.zeros(h)
    W1 = W1 * (1 + eps)
    W2 = torch.randn(h, h, generator=g) / h**0.5; b2 = torch.zeros(h)
    W3 = torch.randn(dout, h, generator=g) / h**0.5; b3 = torch.zeros(dout)
    if Oin is not None:
        W1 = W1 @ torch.tensor(Oin).T
    if Oout is not None:
        W3, b3 = torch.tensor(Oout) @ W3, torch.tensor(Oout) @ b3
    ps = [p.requires_grad_() for p in (W1, b1, W2, b2, W3, b3)]
    return ps, lambda u: torch.relu(torch.relu(u @ ps[0].T + ps[1]) @ ps[2].T + ps[3]) @ ps[4].T + ps[5]


def white(z):
    z = z - z.mean(0); L = torch.linalg.cholesky(z.T @ z / len(z))
    return torch.linalg.solve_triangular(L, z.T, upper=False).T


def sigreg(z, step):
    g = torch.Generator().manual_seed(step); Am = torch.randn(z.shape[1], 32, generator=g); Am = Am / Am.norm(dim=0)
    t = torch.linspace(0, 3, 9); xt = (z @ Am).unsqueeze(-1) * t
    return ((xt.cos().mean(0) - torch.exp(-t**2 / 2)).square() + xt.sin().mean(0).square()).sum(-1).mean() * len(z)


def run(method, u1, u2, O1, O2, raw2, opt_name, steps=300, eps=0.0):
    if method.startswith("mae"):
        p1, f1 = net(1, O1, d, r); pg, g = net(2, None, r, d, O2 if method == "mae_white" else None); ps = p1 + pg
        tgt = u2[:n] if method == "mae_white" else raw2[:n]
        loss = lambda k: (g(f1(u1[:n])) - tgt).square().sum(1).mean()
    else:
        p1, f1 = net(1, O1, d, r, eps=eps); p2, f2 = net(3, O2, d, r); ps = p1 + p2
        if method == "jepa_white":
            loss = lambda k: (white(f1(u1[:n])) - white(f2(u2[:n]))).square().sum(1).mean()
        else:
            loss = lambda k: (f1(u1[:n]) - f2(u2[:n])).square().sum(1).mean() + 0.1 * (sigreg(f1(u1[:n]), k) + sigreg(f2(u2[:n]), k))
    opt = torch.optim.SGD(ps, lr=0.02) if opt_name == "gd" else torch.optim.Adam(ps, lr=1e-3)
    for k in range(steps):
        opt.zero_grad(); loss(k).backward(); opt.step()
    with torch.no_grad():
        return f1(u1[n:])                                   # embeddings of the 1000 test points


res = {}
for method, opt_name in [("jepa_sigreg", "gd"), ("jepa_white", "gd"), ("mae_white", "gd"), ("mae_raw", "gd"), ("jepa_sigreg", "adam")]:
    raw = [torch.tensor(X[1] - ZX[1][0]), torch.tensor(Y[1] - ZY[1][0])]  # centred raw targets
    zx = run(method, U[0], U[1], None, None, raw[0], opt_name)
    zy = run(method, V[0], V[1], O[0], O[1], raw[1], opt_name)
    res[(method, opt_name)] = float((zx - zy).abs().max() / zx.abs().max())
    print(f"{method:12s} {opt_name:4s}: largest relative difference of the test embeddings {res[(method, opt_name)]:.1e}")
# SIGReg training amplifies round-off: compare with the same run started from an initialization changed by 1e-14
zp = run("jepa_sigreg", U[0], U[1], None, None, None, "gd", eps=1e-14); zx = run("jepa_sigreg", U[0], U[1], None, None, None, "gd")
sens = float((zx - zp).abs().max() / zx.abs().max())
print(f"jepa_sigreg  gd  : the same run with the initialization changed by 1e-14 differs by {sens:.1e}")
assert res[("jepa_sigreg", "gd")] < 100 * sens + 1e-12
for k in [("jepa_white", "gd"), ("mae_white", "gd")]:
    assert res[k] < 1e-8, k
assert res[("mae_raw", "gd")] > 1e-3 and res[("jepa_sigreg", "adam")] > 1e-3
print("all asserts passed")
