"""Fractional optimal query count T_frac(N, K) of exact partial search (zero of T -> min c_T, linear interpolation)
and the savings constant c = ((pi/4) sqrt N - T_frac)/sqrt b, against GRK c(K) (2603.01462 Eq. (21)).
usage: scan.py K N1 N2 ..."""
import sys, numpy as np, psym

def c_grk(K):
    eta = np.sqrt(K) / 2 * (np.pi / 2 if K == 2 else np.arctan(np.sqrt(3 * K - 4) / (K - 2)))
    alpha = np.arccos((K - 2) / (2 * (K - 1))) / 2
    return eta - alpha

def tfrac(N, K):
    b = N // K; T = int(np.pi / 4 * np.sqrt(N) - 0.34 * np.sqrt(b)); f = {}
    F = lambda t: f.setdefault(t, psym.solve(N, K, t, "exact"))
    while F(T) <= 0: T -= 1
    while F(T + 1) > 0: T += 1
    return T + F(T) / (F(T) - F(T + 1)), T + 1   # fractional zero, integer optimum

if __name__ == "__main__":
    K = int(sys.argv[1]); assert abs(c_grk(1e9) - (np.sqrt(3) / 2 - np.pi / 6)) < 1e-3
    for N in map(int, sys.argv[2:]):
        N -= N % K; b = N // K; tf, ti = tfrac(N, K); g = np.pi / 4 * np.sqrt(N)
        print(f"K={K} N={N} T*={ti} Tfrac={tf:.3f} c_frac={(g - tf) / np.sqrt(b):.4f} c_int={(g - ti) / np.sqrt(b):.4f} "
              f"c_GRK={c_grk(K):.4f} Grover_exact={np.ceil(np.pi / (4 * np.arcsin(1 / np.sqrt(N))) - 0.5):.0f}", flush=True)
