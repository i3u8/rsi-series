# Tomography in quantum relative entropy needs the log factor

30 November 2026

## Problem

An unknown state ρ on C^d of rank at most r is given as n copies ρ^{⊗n}. The learner applies any measurement to all copies together and outputs a state σ. The loss is the quantum relative entropy S(ρ ‖ σ) = tr ρ (log ρ − log σ).

Combining the tomography algorithm of [1] with the reduction of [2] gives n = O(rd/ε) · log(d/ε) copies for S(ρ ‖ σ) ≤ ε with constant success probability [1, Section 1.8, item 3]. The best lower bound there is Ω(rd/ε), which follows from the Bures-distance lower bound of [3], and [1] notes that this suggests O(rd/ε) might be the optimal upper bound. [2, Section 5] asks the same question. For pure states, the exact Bayes and minimax expected loss under a uniformly random pure state was found in [4]; it behaves as ((d − 1)/n) log n.

## Result

**Theorem 1 (pure states).** Let d ≥ 2 and ε > 0. Suppose an algorithm receives ψ^{⊗n} for an unknown pure state ψ on C^d and, for every ψ, outputs σ with S(ψ ‖ σ) ≤ ε with probability at least 2/3. Then

n + d ≥ ((d − 1)/(4.2 ε)) · log((d − 1)/(72 ε)).

**Theorem 2 (rank r).** Let r ≥ 1, d ≥ 11 r log(e r) and 0 < ε ≤ 1/(64 e² r). Suppose an algorithm receives ρ^{⊗n} and, for every state ρ on C^d of rank at most r, outputs σ with S(ρ ‖ σ) ≤ ε with probability at least 2/3. Then

2n + rd ≥ (r(d − r)/(8 ε)) · log((d − r)/(1024 r ε)).

**Corollary 3.** In the range of Theorem 2, log(d/ε) ≤ 2 log(d/(rε)), so the copy complexity of tomography in relative entropy is Θ((rd/ε) log(d/ε)) up to constant factors in this range. In this range the upper bound O(rd/ε) · log(d/ε) of [1, 2] is optimal, and the log factor cannot be removed.

| Quantity | Previous best bound | This folder |
|---|---|---|
| Lower bound, rank r, S(ρ ‖ σ) ≤ ε, success 2/3 | Ω(rd/ε), implied by [3] | Ω((rd/ε) log(d/(rε))) for d ≥ 11 r log(e r), ε ≤ 1/(64e²r) (Theorem 2) |
| Upper bound | O(rd/ε) · log(d/ε) [1, 2] | same, tight up to constant factors in the range of Theorem 2 |

## Proof sketch

*Pure states.* Draw ψ from the Haar measure and split every POVM element into rank-one parts. For a rank-one outcome φ, the posterior law of the weights p_i = |⟨i|ψ⟩|² in the eigenbasis of σ, with eigenvalues q_i, is a mixture of Dirichlet laws (phase averaging), so p = G/T with G_i = E_i + Γ_i, independent standard exponentials E_i, Γ_i ~ Gamma(N_i) and T ~ Gamma(n + d). Let 1 − δ be the largest eigenvalue of σ and B the other indices. Jensen's inequality gives S(ψ ‖ σ) ≥ log(1/(1 − δ)) ≥ δ, so success forces δ ≤ ε. Minimizing over the eigenvalues on B with sum δ (Gibbs' inequality) gives

S(ψ ‖ σ) ≥ Σ_B p_i log(1/q_i) ≥ (A/T) (log(1/δ) + H(E_B/A)) ≥ (A/T) log(A²/(Q ε)),

with A = Σ_B E_i and Q = Σ_B E_i². Gamma tails for A and T and Markov's inequality for Q finish the proof.

*Rank r.* Take ρ = (1/r) Σ_k ψ_k with independent Haar-random pure states and tell the learner which ψ_k each copy came from. Work in the eigenbasis of σ with eigenvalues q_i. Let J be the indices of the r largest eigenvalues, C the rest, δ = σ(C) and μ = tr(ρ P_C). Write ρ = AA*, X = A* P_J A and Y = A* P_C A. Since σ is diagonal,

S(ρ ‖ σ) = −H(ρ) − tr ρ_JJ log σ_J + Σ_{i∈C} ρ_ii log(1/q_i).

Klein's inequality bounds the middle term from below by H(ρ_JJ) − μ. With h(Z) = −tr Z log Z, concavity of −x log x bounds H(ρ) = h(X + Y) from above by H(ρ_JJ) + μ (log(1/λ_min(X)) − 1). The last term is at least μ log(1/δ) plus W H(w/W) for the exponential floor w_i ≤ ρ_ii. Hence

S(ρ ‖ σ) ≥ μ log((λ − μ)/δ) + W H(w/W),

where λ is the smallest non-zero eigenvalue of ρ. Two-outcome measurements give δ ≤ ε and μ ≤ e² ε on success. A net argument for Gaussian matrices gives λ ≥ 1/(32 r) with probability at least 0.95 when d ≥ 11 r log(e r). The posterior of the labelled states is a mixture of products of Dirichlet laws, and the floor of the pure case applied to the indices with at most 2n/r copies gives W ≥ r(d − r)/(8(2n + rd)) and H(w/W) ≥ log((d − r)/16) with constant probability.

## Scripts

`sim/` (Python, NumPy and SciPy):

- `pure.py` checks the pointwise chain of Theorem 1 on 20000 random instances, computes the constants from exact Gamma tails, and runs a Monte Carlo check at the bound.
- `rank_r.py` checks S(ρ ‖ σ) ≥ δ, S ≥ kl(μ ‖ δ) and the main inequality of the rank-r proof on random instances with exact matrix logarithms, bounds the probability of a small Gram eigenvalue, and computes the constants of Theorem 2.

## Lean

`lean/` (Lean 4, Mathlib revision d875a8de) checks the pointwise chain of Theorem 1 with only the standard axioms (`lean/axioms.txt`). Here p are the weights of ψ in the eigenbasis of σ, q are the eigenvalues of σ, and S(ψ ‖ σ) = Σ p_i log(1/q_i).

- `log_jensen`: Σ w_i log x_i ≤ log(Σ w_i x_i) for probability weights w.
- `top_bound`, `neg_log_one_sub`: if every q_i is at most 1 − δ, then S(ψ ‖ σ) ≥ log(1/(1 − δ)) ≥ δ.
- `pure_floor`: if 0 < q_i ≤ 1 and Σ_B q_i ≤ δ on B, and p_i ≥ e_i > 0 on B, then Σ_B p_i log(1/q_i) ≥ A log(A²/(Qδ)) with A = Σ_B e_i and Q = Σ_B e_i². With e = E/T this is the floor (A/T) log(A²/(Qδ)) of the proof sketch.
- Non-vacuity: `pure_floor_hyps_sat` gives an instance that satisfies every hypothesis of `pure_floor` with a positive right-hand side.

Not formalized: the Dirichlet description of the posterior, the Gamma tail and Markov bounds with their constants (computed in `sim/pure.py`), and the rank-r argument of Theorem 2.

## Scope

The proofs are written out in full here; the pointwise chain of Theorem 1 is machine-checked (see Lean). Theorem 2 needs d ≥ 11 r log(e r) and ε ≤ 1/(64e²r); the constants are not optimized. Logarithms are natural.

## References

1. A. Pelecanos, J. Spilecki, J. Wright. The debiased Keyl's algorithm: a new unbiased estimator for full state tomography. 2025. arXiv:2510.07788.
2. S. T. Flammia, R. O'Donnell. Quantum chi-squared tomography and mutual information testing. Quantum 8, 1381 (2024). arXiv:2305.18519.
3. H. Yuen. An improved sample complexity lower bound for (fidelity) quantum state tomography. arXiv:2206.11185.
4. M. Hayashi, A. Dasgupta, N. A. Warsi. Haar-Bayesian pure-state prediction under relative-entropy loss: arbitrary-effect reduction and global optimality. 2026. arXiv:2609.10072.

## Use of AI

The results, proofs and scripts were developed with Claude Opus 5.5 (Anthropic).
