"""Two-layer MLP encoders trained on n samples of the two-view model, as the nuisance variance nu grows with n.
Methods: masked reconstruction (MLP decoder, target x2), the same with the target whitened by the sample covariance,
latent prediction with exact batch whitening of both embeddings (full batch, two encoders), and latent prediction
with SIGReg (weight 0.1). Each method trains on 80 % of the n samples and keeps the weights with the lowest
loss of its own objective on the other 20 % (checked every 50 steps). Metric: excess risk of the best linear probe of s from z = f1(x1), on 50000 fresh samples.
For reference, the closed-form linear encoders (reduced-rank regression and sample canonical correlation analysis)
on all n samples. With NL_ZCA=1 the inputs of the MLP encoders are whitened with the sample covariance of the training split (the target of
masked reconstruction stays raw), which removes the view-1 nuisance from the input as in the reduction of the text.
All settings fixed before the grid was run. usage: nonlinear.py OUT.jsonl [n ...]"""
import json, sys
import numpy as np
import torch

torch.set_num_threads(1)
import os
ZCA = os.environ.get("NL_ZCA") == "1"
d, r, q, sig, h, steps, lr, lam = 12, 2, 3, 0.5, 64, 2000, 1e-3, 0.1
a = np.array([1.0, 0.7])
Q, _ = np.linalg.qr(np.random.default_rng(5).standard_normal((d, r + 2 * q)))
U = Q[:, :r]; A = U * a; B1 = Q[:, r:r + q]; B2 = Q[:, r + q:r + 2 * q]
R0 = r - np.sum(a**2 / (a**2 + sig**2))  # best risk of any function of x1 (E[s | x1] is linear)


def data(n, nu, rng):
    s = rng.standard_normal((n, r))
    x1 = s @ A.T + np.sqrt(nu) * rng.standard_normal((n, q)) @ B1.T + sig * rng.standard_normal((n, d))
    x2 = s @ A.T + np.sqrt(nu) * rng.standard_normal((n, q)) @ B2.T + sig * rng.standard_normal((n, d))
    return [torch.tensor(v, dtype=torch.float32) for v in (s, x1, x2)]


def mlp(i, o):
    return torch.nn.Sequential(torch.nn.Linear(i, h), torch.nn.ReLU(), torch.nn.Linear(h, h), torch.nn.ReLU(), torch.nn.Linear(h, o))


def whiten(z):
    z = z - z.mean(0)
    L = torch.linalg.cholesky(z.T @ z / len(z) + 1e-4 * torch.eye(z.shape[1]))
    return torch.linalg.solve_triangular(L, z.T, upper=False).T


KN = torch.linspace(0, 3, 17); W = torch.full((17,), 2 * 3 / 16); W[[0, -1]] = 3 / 16
PHI = torch.exp(-KN.square() / 2); W = W * PHI


def sigreg(z):
    Am = torch.randn(z.shape[-1], 64); Am = Am / Am.norm(dim=0)
    xt = (z @ Am).unsqueeze(-1) * KN
    err = (xt.cos().mean(0) - PHI).square() + xt.sin().mean(0).square()
    return ((err @ W) * len(z)).mean()


def nz(x, m, s):
    return (x - m) @ torch.linalg.inv(s) if s.dim() == 2 else (x - m) / s


def train(method, X1, X2, seed):
    torch.manual_seed(seed)
    k = int(0.8 * len(X1)); x1, x2, v1, v2 = X1[:k], X2[:k], X1[k:], X2[k:]
    m1, s1 = x1.mean(0), x1.std(0); m2, s2 = x2.mean(0), x2.std(0)
    if ZCA:  # (x - m) / s with s a matrix: x -> (x - m) @ C^{-1/2}
        zc = lambda c: (lambda w, V: V @ torch.diag(w.rsqrt()) @ V.T)(*torch.linalg.eigh(c.T @ c / len(c)))
        W1, W2 = zc(x1 - m1), zc(x2 - m2); s1, s2 = torch.linalg.inv(W1), torch.linalg.inv(W2)
    f1 = mlp(d, r)
    if method.startswith("mae"):
        if method == "mae":
            tgt = (x2 - m2) / x2.std()  # one scalar scale: the argmin is that of the raw target
        else:
            c = x2 - m2; w, V = torch.linalg.eigh(c.T @ c / len(c)); tgt = c @ V @ torch.diag(w.rsqrt()) @ V.T
            vt = (v2 - m2) @ V @ torch.diag(w.rsqrt()) @ V.T
        if method == "mae":
            vt = (v2 - m2) / x2.std()
        g = mlp(r, d); ps = list(f1.parameters()) + list(g.parameters())
        obj = lambda a1, a2: (g(f1(nz(a1, m1, s1))) - a2).square().sum(1).mean()
        tr, va = (x1, tgt), (v1, vt)
    else:
        f2 = mlp(d, r); ps = list(f1.parameters()) + list(f2.parameters()); tr, va = (x1, x2), (v1, v2)
        e1 = lambda a: f1(nz(a, m1, s1)); e2 = lambda a: f2(nz(a, m2, s2))
        if method == "jepa_white":
            obj = lambda a1, a2: (whiten(e1(a1)) - whiten(e2(a2))).square().sum(1).mean()
        else:
            obj = lambda a1, a2: (lambda z1, z2: (z1 - z2).square().sum(1).mean() + lam * (sigreg(z1) + sigreg(z2)))(e1(a1), e2(a2))
    opt = torch.optim.Adam(ps, lr=lr); best, keep = float("inf"), None
    for t in range(steps + 1):
        if t % 50 == 0:
            with torch.no_grad():
                torch.manual_seed(10**6 + t); vl = float(obj(*va))  # same SIGReg slices for the check at step t
            if vl < best:
                best, keep = vl, {k: v.clone() for k, v in f1.state_dict().items()}
        if t < steps:
            opt.zero_grad(); obj(*tr).backward(); opt.step()
    f1.load_state_dict(keep)
    return lambda x: f1(nz(x, m1, s1))


def linear(method, X1, X2):
    x1, x2 = X1.double().numpy(), X2.double().numpy(); n = len(x1)
    S11, S22, S21 = x1.T @ x1 / n, x2.T @ x2 / n, x2.T @ x1 / n
    top = lambda M: (lambda w, V: V[:, np.argsort(w)[::-1][:r]])(*np.linalg.eigh((M + M.T) / 2))
    if method == "mae_lin":
        Co = S21 @ np.linalg.inv(S11); E = top(Co @ S21.T).T @ Co
    else:
        L1i = np.linalg.inv(np.linalg.cholesky(S11)); L2i = np.linalg.inv(np.linalg.cholesky(S22))
        Kc = L2i @ S21 @ L1i.T; E = (L1i.T @ top(Kc.T @ Kc)).T
    Et = torch.tensor(E.T, dtype=torch.float32)
    return lambda x: x @ Et


def excess(enc, nu, rng):
    s, x1, _ = data(50000, nu, rng)
    with torch.no_grad():
        z = enc(x1).double()
    Z = torch.cat([z, torch.ones(len(z), 1, dtype=torch.float64)], 1); S = s.double()
    coef = torch.linalg.lstsq(Z, S).solution
    return float((S - Z @ coef).square().sum(1).mean()) - R0


if __name__ == "__main__":
    out = open(sys.argv[1], "a")
    for n in [int(a) for a in sys.argv[2:]] or [1000]:
        for tau in [0.0, 0.001, 0.003, 0.01, 0.03, 0.1, 0.3]:
            for seed in range(3):
                rng = np.random.default_rng(1000 * seed + int(tau * 1e4))
                _, x1, x2 = data(n, tau * n, rng)
                for method in ["mae", "mae_white", "jepa_white", "jepa_sigreg", "mae_lin", "cca_lin"]:
                    enc = linear(method, x1, x2) if method.endswith("_lin") else train(method, x1, x2, seed)
                    e = excess(enc, tau * n, rng)
                    row = {"input": "zca" if ZCA else "std", "n": n, "tau": tau, "seed": seed, "method": method, "excess": e}
                    out.write(json.dumps(row) + "\n"); out.flush(); print(row, flush=True)
