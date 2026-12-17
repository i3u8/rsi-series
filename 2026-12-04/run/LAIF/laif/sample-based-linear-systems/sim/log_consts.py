"""Constants of the proof of Theorem 12 of the README (analytic-strip induction), recomputed with asserts.

Domain Omega_r = {t in C: dist(t, [-j, j]) <= r}, R = RHO/g, r_k = R - 1 - k (d + 1).
h_0 = (1-p0)(u(t)-u(t-1))/(1+u(t-1)),  h_k = (1-p^(k)) (h_{k-1}(t)-h_{k-1}(t-1))/(1+h_{k-1}(t-1)),
p^(k+1) = p^(k)/(1+h_k),  n^(k) - 1 = h_k.   H_k = sup_{Omega_{r_k}} |h_k| <= H0 Q^k.
"""
import math

RHO, Q, GMAX = 0.3, 0.3, 0.02
NMIN = 1 / GMAX                                   # N = 1/(g shat^2) >= 1/g
MU = 1 - RHO * (1 + 1 / NMIN) - RHO ** 2          # Re(1+u) >= MU on Omega_R (shat <= 1)
assert MU >= 0.5                                  # then |1 - 1/(1+u)| <= 1 and |p0| <= 1/MU
H0C = (1 + 2 * RHO) / MU                          # H_0 <= H0C * g
H0 = H0C * GMAX
S = H0 / (1 - Q)                                  # sum of all H_i
PROD = math.exp(S / (1 - H0))                     # |prod (1+h_i)^-1| <= PROD, |prod - 1| <= PROD - 1
B = 1 + (PROD - 1) / MU                           # |1 - p^(k)| <= B
DLOSS = B / (Q * (1 - H0))                        # Cauchy radius d: B/(d (1-H0)) = Q
STEP = DLOSS + 1
assert H0 < 0.1 and abs(B / (DLOSS * (1 - H0)) - Q) < 1e-12


def korder(g):
    """Order used by the protocol: largest k with r_k >= 0."""
    assert 0 < g <= GMAX
    return int(math.floor((RHO / g - 1) / STEP))


CRATE = RHO * math.log(1 / Q) / STEP              # H_k <= CH g exp(-CRATE/g)
CH = H0C * Q ** (-(1 + 1 / STEP))                 # k >= (RHO/g - 1)/STEP - 1
PMAX = PROD                                       # p^(k)_m <= PROD on the real ladder
A2 = PMAX / (1 - H0)                              # a_P^2 <= A2
CEPS = math.sqrt(PMAX) * (1 - H0) ** -1.5 * CH    # eps_P <= CEPS g exp(-CRATE/g)
C_PUB, CEPS_PUB, A2_PUB = 1 / 14, 13.0, 1.15      # rounded safely for the statement
assert CRATE >= C_PUB and CEPS <= CEPS_PUB and A2 <= A2_PUB


def bounds(g):
    e = math.exp(-CRATE / g)
    return CH * g * e, CEPS * g * e, A2           # sup|n-1|, eps_P, a_P^2


def corollary(lam, n):
    """delta bound for n1 = N = n/2, eta = 1, n >= 2/(GMAX lam^2)."""
    assert n >= 2 / (GMAX * lam ** 2) - 1e-9 and 0 < lam <= 0.5
    N = n1 = n / 2
    g0 = 1 / (N * lam ** 2)
    ED = (1 + math.sqrt(7 / (lam * n1))) ** 2 / (lam * N) + 7 / (lam * n1)
    return 2 * A2_PUB * ED + 2 * (CEPS_PUB * g0) ** 2 * math.exp(-2 * C_PUB / g0)


if __name__ == "__main__":
    print(f"MU={MU:.4f} H0C={H0C:.4f} B={B:.4f} d={DLOSS:.4f} step={STEP:.4f}")
    print(f"CRATE={CRATE:.5f} (1/{1/CRATE:.2f}) CH={CH:.3f} CEPS={CEPS:.3f} A2={A2:.4f}")
    # corollary constants: delta <= K1/(lam n) + K2 exp(-n lam^2/14), n >= 100/lam^2
    K1 = K2 = 0.0
    for lam in [0.5, 0.3, 0.1, 0.03, 1e-2, 1e-3, 1e-5]:
        for f in [1, 1.5, 3, 10, 100, 1e4]:
            n = f * 2 / (GMAX * lam ** 2)
            N = n / 2; g0 = 1 / (N * lam ** 2)
            ED = (1 + math.sqrt(14 / (lam * n))) ** 2 * 2 / (lam * n) + 14 / (lam * n)
            K1 = max(K1, 2 * A2_PUB * ED * lam * n)
            K2 = max(K2, 2 * (CEPS_PUB * g0) ** 2)
            assert corollary(lam, n) <= 40 / (lam * n) + 0.14 * math.exp(-n * lam ** 2 / 14) + 1e-15
    print(f"K1={K1:.2f} K2={K2:.4f}")
    assert K1 <= 40 and K2 <= 0.14
    # sample complexity: n = max(100/lam^2, 80/(lam delta), (14/lam^2) ln(0.28/delta)) gives <= delta
    for lam in [0.5, 0.1, 1e-2, 1e-4]:
        for delta in [0.5, 0.1, 1e-2, 1e-4, 1e-8, 1e-12]:
            n = max(100 / lam ** 2, 80 / (lam * delta), 14 / lam ** 2 * math.log(0.28 / delta))
            assert corollary(lam, n) <= delta, (lam, delta)
            assert n <= 80 / (lam * delta) + 145 * math.log(1 / delta) / lam ** 2
    print("ALL OK")
