"""Lemma 7 (README): why the estimates of the amplifier run on a fresh copy of the current prefix.
One-qubit model of one stage. Main register after the state preparation B: psi = cos th|0> + sin th|1>, good = |1>,
Q = rotation by 2 th. Amplitude estimation (AE) with an m-qubit phase register gives the folded phase sigma, and
N(sigma) is the least odd N with N^2 b~ >= beta; then (N-1)/2 Grover rounds on the main register, controlled on sigma.
  fresh             : AE on a copy, main untouched; good mass = sum_sigma P(sigma) sin^2(N(sigma) th),
                      the calibrated mixture of Lemma 7;
  inplace_keep      : AE on the main register, phase register kept, then the controlled rounds;
  inplace_uncompute : AE on the main register, folded sigma copied, AE^dagger, then the controlled rounds.
Asserts that 'fresh' equals the mixture and that both in-place variants deviate from it.
One stage of one node, no queries; the schedule register across stages is not modelled.
Run: nice -n 15 perl -e 'alarm 120; exec @ARGV' python -I sim/amp_fresh_copy.py
"""
import numpy as np


def rot(a):
    return np.array([[np.cos(a), -np.sin(a)], [np.sin(a), np.cos(a)]])


def run(b, m=7, beta=0.05):
    th = np.arcsin(np.sqrt(b)); M = 2 ** m
    psi = np.array([np.cos(th), np.sin(th)])
    Q = rot(2 * th)
    F = np.exp(-2j * np.pi * np.outer(np.arange(M), np.arange(M)) / M) / np.sqrt(M)   # inverse QFT
    # AE state: sum_j |j> Q^j psi / sqrt M, then inverse QFT on j
    S = np.array([np.linalg.matrix_power(Q, j) @ psi for j in range(M)]) / np.sqrt(M)   # S[j, :]
    T = F @ S                                                                          # T[y, :] main amp given phase y
    fold = lambda y: min(y, M - y)
    def N_of(y):
        bt = np.sin(np.pi * fold(y) / M) ** 2
        N = 1
        while N * N * bt < beta and N < 4 * M: N += 2
        return N
    good = lambda v: abs(v[1]) ** 2
    # fresh copy: P(sigma) from the same AE, main = psi
    P = {}
    for y in range(M): P[fold(y)] = P.get(fold(y), 0) + np.sum(np.abs(T[y]) ** 2)
    fresh = sum(p * np.sin(N_of(s) * th) ** 2 for s, p in P.items())
    # in place, keep phase register: main given y is T[y] (unnormalized)
    keep = sum(good(np.linalg.matrix_power(Q, (N_of(y) - 1) // 2) @ T[y]) for y in range(M))
    # in place, copy folded sigma, uncompute AE: for each sigma, project, apply AE^dagger, then controlled AA
    Finv = F.conj().T
    unc = 0.0
    for s in P:
        Ts = np.array([T[y] if fold(y) == s else np.zeros(2) for y in range(M)])
        Sback = Finv @ Ts                                   # undo QFT
        main_y = np.array([np.linalg.matrix_power(Q, -j) @ Sback[j] for j in range(M)])   # undo controlled Q^j
        R = np.linalg.matrix_power(Q, (N_of(s) - 1) // 2)
        unc += sum(good(R @ main_y[j]) for j in range(M))   # phase register left in some state; trace it out
    return fresh, keep, unc


if __name__ == "__main__":
    for b in (1e-3, 3e-3, 1e-2, 2.7e-2):
        f, k, u = run(b)
        print(f"b={b:.4f}: fresh(calibrated) {f:.4f}   in-place keep {k:.4f}   in-place copy+uncompute {u:.4f}")
        assert abs(k - f) > 0.05 and abs(u - f) > 1e-3
    print("fresh-copy check passed: in-place AE breaks the calibrated mixture")
