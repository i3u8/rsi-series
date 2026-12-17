"""Diagnostic: linear masked reconstruction trained by full-batch Adam (whitened inputs, tau = 0.01, n = 4000):
probe excess and held-out loss along training, against the closed form."""
import os, sys
os.environ["NL_ZCA"] = "1"
import numpy as np, torch
sys.argv = ["x"]
exec(open("nonlinear.py").read().split("if __name__")[0])
for opt_name in ["adam", "gd"]:
    for seed in range(2):
        rng = np.random.default_rng(1000 * seed + 100); n = 4000; nu = 0.01 * n
        _, X1, X2 = data(n, nu, rng); k = int(0.8 * n)
        x1, x2, v1, v2 = X1[:k], X2[:k], X1[k:], X2[k:]
        m1 = x1.mean(0); c = x1 - m1; w, V = torch.linalg.eigh(c.T @ c / k); W1 = V @ torch.diag(w.rsqrt()) @ V.T
        m2 = x2.mean(0); sc = x2.std()
        torch.manual_seed(seed); f = torch.nn.Linear(d, r); g = torch.nn.Linear(r, d)
        opt = torch.optim.Adam(list(f.parameters()) + list(g.parameters()), lr=1e-3) if opt_name == "adam" else \
            torch.optim.SGD(list(f.parameters()) + list(g.parameters()), lr=0.05)
        loss = lambda a, b: (g(f((a - m1) @ W1)) - (b - m2) / sc).square().sum(1).mean()
        cf = excess(linear("mae_lin", X1, X2), nu, rng); out = []
        for t in range(16001):
            if t in (250, 1000, 2000, 4000, 8000, 16000):
                with torch.no_grad():
                    out.append(f"{t}: ex {excess(lambda x: f((x - m1) @ W1), nu, rng):.3f} val {float(loss(v1, v2)):.4f}")
            opt.zero_grad(); loss(x1, x2).backward(); opt.step()
        print(opt_name, seed, f"closed form {cf:.3f} |", " | ".join(out), flush=True)
