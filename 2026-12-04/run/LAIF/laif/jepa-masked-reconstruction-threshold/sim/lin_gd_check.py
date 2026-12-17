"""Diagnostic: the MLP-test pipeline (Adam, 2000 full-batch steps, early stopping on a held-out fifth, whitened inputs)
with linear encoder and decoder, against the closed-form reduced-rank regression on the same samples."""
import os, sys
os.environ["NL_ZCA"] = "1"
import numpy as np, torch
sys.argv = ["x"]
src = open("nonlinear.py").read().split("if __name__")[0]
exec(src)
mlp = lambda i, o: torch.nn.Linear(i, o)  # linear maps in place of the MLPs
for tau in [0.0, 0.003, 0.01, 0.03]:
    for seed in range(3):
        rng = np.random.default_rng(1000 * seed + int(tau * 1e4))
        _, x1, x2 = data(4000, tau * 4000, rng)
        e_gd = excess(train("mae", x1, x2, seed), tau * 4000, rng)
        e_cf = excess(linear("mae_lin", x1, x2), tau * 4000, rng)
        print(f"tau {tau} seed {seed}: linear GD {e_gd:.4f}  closed form {e_cf:.4f}", flush=True)
