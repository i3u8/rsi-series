"""Lower bounds of the README (Theorems 1 and 2) against the exact optimum T* of the reduced SDP (psym.py) and GRK.
 (B1, proved)       T >= arccos(1/sqrt K) / (2 arcsin(1/sqrt N)).
 (B2, with V_K = tau_GRK, numerical)  T >= sqrt(N) H0(1/rho), rho^2 = 1 + e + e^2, e = 1/sqrt(b); H0(p0) = min time of the unit box system from (p0, 0).
 (B3, with V_K = tau_GRK, numerical)  T >= (pi/4) sqrt N - c_GRK sqrt b - (sqrt N / 2) sqrt(e + e^2)."""
import sys, numpy as np
from scipy.integrate import quad
from scipy.optimize import minimize_scalar
from scan import c_grk, tfrac

def H0(p0, K):
    def D(x1):   # diagonal move from (x1, 0) to (x1/2, x1/2)
        return quad(lambda x: 1 / (2 * np.sqrt(max(1 - x * x - (K - 1) * (x1 - x) ** 2, 1e-300))), x1 / 2, x1, limit=200)[0]
    f = lambda x1: (np.arccos(x1) - np.arccos(p0)) / 2 + D(x1)
    r = minimize_scalar(f, bounds=(1e-9, min(p0, 2 / np.sqrt(K) * (1 - 1e-12))), method="bounded", options={"xatol": 1e-12})
    return min(r.fun, f(min(p0, 2 / np.sqrt(K) * (1 - 1e-12))))

for K in (2, 3, 4, 8, 32):
    assert abs(H0(1.0, K) - (np.pi / 4 - c_grk(K) / np.sqrt(K))) < 1e-9
for K, N in [(2, 10000), (4, 10000), (4, 1000000), (8, 1000000), (32, 1000000)]:
    N -= N % K; b = N // K; e = 1 / np.sqrt(b); rho = np.sqrt(1 + e + e * e)
    B1 = np.arccos(1 / np.sqrt(K)) / (2 * np.arcsin(1 / np.sqrt(N)))
    B2 = np.sqrt(N) * H0(1 / rho, K)
    B3 = np.pi / 4 * np.sqrt(N) - c_grk(K) * np.sqrt(b) - np.sqrt(N) / 2 * np.sqrt(e + e * e)
    tf, ti = tfrac(N, K)
    print(f"K={K} N={N}: B1={B1:.1f} B2={B2:.1f} B3={B3:.1f} T*={ti} GRK~{np.pi/4*np.sqrt(N)-c_grk(K)*np.sqrt(b):.1f}", flush=True)
    assert B1 <= ti and B3 <= B2 + 1e-6 and B2 <= ti
