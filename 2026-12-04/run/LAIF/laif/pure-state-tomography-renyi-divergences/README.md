# Pure-state tomography in Rényi divergences: the ε-exponent law

30 November 2026

## Problem

An unknown pure state ψ on C^d is given as n copies ψ^{⊗n}. The learner applies any measurement to all copies together and outputs a state σ. How many copies are needed for a loss of at most ε with probability at least 2/3, when the loss is a divergence that is more stringent than relative entropy?

For the Bures χ² divergence and for relative entropy, the answer scales as 1/ε up to logarithms [1, 2]. [1, Section 5] asks whether Õ(1/ε) scaling is still possible for other generalizations of relative entropy and χ² divergence. For pure states the answer below is no for the sandwiched Rényi divergences of every order α > 1, the max-relative entropy, the Petz Rényi divergences of order α in (1, 2], and the standard and Petz χ² divergences. Each of them has a copy complexity with an ε-exponent strictly above 1, and the exponent is determined exactly.

## Result

Write p_i = ⟨i|ψ|i⟩ and q_i for the eigenvalues of σ in its eigenbasis, and for b in (0, 1] let

Z_b(ψ ‖ σ) = Σ_i p_i q_i^{−b}.

For a pure state, every divergence above is a monotone function of one Z_b:

| Divergence | Value for pure ψ | b |
|---|---|---|
| sandwiched Rényi, order α > 1 | (1/b) log Z_b | 1 − 1/α |
| max-relative entropy | log Z_1 | 1 |
| Petz Rényi, order α in (1, 2] | (1/b) log Z_b | α − 1 |
| standard χ² (sandwiched order 2) | Z_{1/2}² − 1 | 1/2 |
| Petz χ² | Z_1 − 1 | 1 |

A loss of at most ε is therefore the event Z_b ≤ 1 + η, with η = e^{bε} − 1, √(1 + ε) − 1 or ε.

**Theorem 1.** Let d ≥ 2, b in (0, 1] and η > 0, and put δ₀ = 1 − (1 + η)^{−1/b}. If a learner outputs σ with Z_b(ψ ‖ σ) ≤ 1 + η with probability at least 2/3 for every pure state ψ, then

n + d ≥ (0.5^{1+2b} 18^{−b} / 2.1) · (d − 1)^{1+b} (δ₀^{−b} − 1) / η.

**Theorem 2.** With δ₁ = 1 − (1 + η/2)^{−1/b}, the covariant measurement followed by the hedge σ = (1 − δ₁) φ + δ₁ (I − φ)/(d − 1) around its output φ reaches Z_b ≤ 1 + η with probability at least 2/3 once

n + d ≥ 6 (d − 1)^{1+b} / (η δ₁^b).

**Corollary 3.** Whenever δ₀^b ≤ 1/2, the bounds of Theorems 1 and 2 differ by at most a factor 7300, for every b and d. In terms of the loss bound ε, the copy complexity is, with n + d in place of n:

| Loss ≤ ε | n + d | Condition |
|---|---|---|
| sandwiched Rényi, order α > 1, b = 1 − 1/α | Θ(d^{1+b} / (b ε^{1+b})) | ε^b ≤ 1/2 |
| max-relative entropy, Petz χ² | Θ(d² / ε²) | ε ≤ 1/2 |
| Petz Rényi, order α in (1, 2] | Θ(d^α / ((α − 1) ε^α)) | ε^{α−1} ≤ 1/2 |
| standard χ² | Θ(d^{1.5} / ε^{1.5}) | ε ≤ 1/3 |

The constants in Θ are absolute and do not depend on the order. In comparison, the Bures χ² divergence needs Θ̃(d^{1.5}/ε) copies for pure states [1, 3], and relative entropy needs Θ((d/ε) log(d/ε)) in the range of [4]. The standard χ² divergence thus costs a factor ε^{−1/2} more than the Bures χ² divergence, although both agree with the classical χ² divergence on commuting states.

## Proof sketch

*Lower bound.* Let 1 − δ be the largest eigenvalue of σ and B the other indices. All q_i are at most 1 − δ, so Z_b ≥ (1 − δ)^{−b}, and success forces δ ≤ δ₀. Every q_i with i in B is at most δ, so q_i^{−b} − 1 ≥ (1 − δ^b) q_i^{−b}, and Hölder's inequality under Σ_B q_i = δ gives

Z_b − 1 ≥ Σ_B p_i (q_i^{−b} − 1) ≥ (δ^{−b} − 1) (Σ_B w_i^{1/(1+b)})^{1+b}

for any 0 ≤ w_i ≤ p_i. Draw ψ from the Haar measure and split each POVM element into rank-one parts. For each outcome the posterior law of p is a mixture of Dirichlet laws, so p ≥ E/T coordinatewise, with independent standard exponentials E_i and T ~ Gamma(n + d). The power-mean bound Σ x^{1/(1+b)} ≥ (Σ x)^{(1+2b)/(1+b)} / (Σ x²)^{b/(1+b)}, Gamma tails for Σ_B E_i and T, and Markov's inequality for Σ_B E_i² give the theorem with failure probability below 0.583.

*Upper bound.* The covariant measurement on the symmetric subspace has expected infidelity (d − 1)/(n + d) for every ψ [5], so the infidelity g is at most 3(d − 1)/(n + d) with probability at least 2/3 by Markov's inequality. For the hedge,

Z_b ≤ (1 − δ₁)^{−b} + g ((d − 1)/δ₁)^b,

and the choice of δ₁ makes both terms at most 1 + η/2 and η/2. The hedge is the depolarizing step of [1].

## Scripts

`sim/divergences.py` (Python, NumPy and SciPy) checks the formulas of the first table against matrix computations, the pointwise inequalities of the lower bound and the hedge bound on random instances, and the factor 7300 of Corollary 3 on a grid of b, η and d. The constants of the probability events are computed from exact Gamma tails in `sim/pure.py` of [relative-entropy-tomography-log-factor](../relative-entropy-tomography-log-factor/).

## Lean

`lean/` (Lean 4, Mathlib revision d875a8de) checks the deterministic steps of Theorems 1 and 2 with only the standard axioms (`lean/axioms.txt`). Here p are the weights of ψ in the eigenbasis of σ, q are the eigenvalues of σ, and Z_b = Σ p_i q_i^{−b}.

- `Z_top`, `delta_le`: if every q_i is at most 1 − δ, then Z_b ≥ (1 − δ)^{−b}, and (1 − δ)^{−b} ≤ 1 + η forces δ ≤ 1 − (1 + η)^{−1/b}.
- `holder_floor`: if 0 < q_i ≤ δ ≤ 1, Σ_B q_i ≤ δ and 0 ≤ w_i ≤ p_i on B, then Σ_B p_i (q_i^{−b} − 1) ≥ (δ^{−b} − 1)(Σ_B w_i^{1/(1+b)})^{1+b}.
- `hedge_bound`: (1 − g)(1 − δ₁)^{−b} + g (δ₁/(d − 1))^{−b} ≤ (1 − δ₁)^{−b} + g ((d − 1)/δ₁)^b, the value of Z_b for the hedge.
- Non-vacuity: `holder_floor_hyps_sat` gives an instance that satisfies every hypothesis of `holder_floor` with a positive left-hand side, and `Z_can_exceed` an instance with Z_1 = 2, so the success condition Z_b ≤ 1 + η is a real restriction.

Not formalized: the formulas of the first table, the power-mean bound, the Dirichlet description of the posterior with the Gamma tails, and the infidelity of the covariant measurement [5].

## Scope

The results are for pure states. The proofs are written out here; their deterministic steps are machine-checked (see Lean). The constants are not optimized.

## References

1. S. T. Flammia, R. O'Donnell. Quantum chi-squared tomography and mutual information testing. Quantum 8, 1381 (2024). arXiv:2305.18519.
2. A. Pelecanos, J. Spilecki, J. Wright. The debiased Keyl's algorithm: a new unbiased estimator for full state tomography. 2025. arXiv:2510.07788.
3. [pure-state-chi-squared-tomography-lower-bound](../pure-state-chi-squared-tomography-lower-bound/).
4. [relative-entropy-tomography-log-factor](../relative-entropy-tomography-log-factor/).
5. D. Bruß, C. Macchiavello. Optimal state estimation for d-dimensional quantum systems. Phys. Lett. A 253 (1999). arXiv:quant-ph/9812016.

## Use of AI

The results, proofs and scripts were developed with Claude Opus 5.5 (Anthropic).
