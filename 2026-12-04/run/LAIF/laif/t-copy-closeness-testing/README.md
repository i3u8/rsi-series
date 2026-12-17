# Closeness testing of quantum states with t-copy measurements

1 December 2026

**Problem.** Given copies of two unknown d-dimensional states ρ and σ, decide whether ρ = σ or ‖ρ − σ‖_1 ≥ ε. Each measurement acts on at most t copies of each state at a time, as in [1, Proposition A.1]. For certification, where σ is known, [1] proves the upper bound Õ(max(d²/(√t ε²), d/ε²)) with fixed t-copy measurements, and shows that it is optimal for mixedness testing with fixed or private t-copy measurements when ε is small. Its algorithm sorts the eigenvalues of σ into dyadic buckets, so it needs the description of σ. [1, Section 1.3] asks whether the information needed for bucketing can be obtained from copies of σ alone, which would lift the upper bound to closeness testing.

**Result.**

| | Previous best bound | This folder |
|---|---|---|
| Closeness testing, fixed measurements on at most t copies | O(max(d²/√t, d^{3/2})/ε² + d/ε) (from [1, Theorem 4.3]), O(d/ε² + d²/(t ε⁴)) (batched tester of [2], [1, Proposition A.1]), O(d/ε²) when t ≥ d/ε² [2] | Õ(max(d²/(√t ε²), d/ε²)) for all d, t, ε (Theorem 1) |

The tester applies the same fixed measurement to every batch and learns the buckets in classical post-processing. For d < t < min(d², d/ε²) the gain over the best previous bound is a factor min(√(t/d), 1/(√t ε²)) up to logarithmic factors, which tends to √d as t approaches d² when ε ≤ d^{−3/4}. Closeness testing is at least as hard as mixedness testing, so Theorem 1 matches the lower bound of [1] for fixed t-copy measurements in its range of small ε (ε ≤ c/(d² t^{3/2}) for an absolute constant c and d above an absolute constant), up to logarithmic factors, and there the gain is √(t/d).

**Status.** Claim (written proof below). The scalar and counting steps are checked in Lean (`lean/`), and the script in `sim/` checks the deterministic inequality of Step 3 on random instances.

## Theorem 1

For all d ≥ 2, t ≥ 1 and 0 < ε ≤ 2 there is a tester that applies one fixed measurement to each batch of at most t copies, the same for every batch, and decides ρ = σ against ‖ρ − σ‖_1 ≥ ε with success probability at least 2/3 from

n = O( max(d²/(√t ε²), d/ε²) · log⁴(2d) · log log(4d) )

copies of each state.

## Proof

Let C₀ d/ε² be the number of copies of each state that the tester of [2] needs. If t > C₀ d/ε², one measurement on that many copies suffices. From now on t ≤ C₀ d/ε². Every batch of t copies, of ρ or of σ, is measured with the unbiased estimator of [1, Algorithm 1], which returns a Hermitian matrix ρ̂ with E ρ̂ = ρ and

E[ρ̂ ⊗ ρ̂] = ((t − 1)/t) ρ⊗ρ + (1/t)(ρ⊗I + I⊗ρ) SWAP + (L/t²) SWAP − Lower_ρ, with L = E ℓ(λ) ≤ min(2√t, d)

and Lower_ρ a non-negative combination of operators X⊗X with X Hermitian [1, Theorem 3.11, Lemma 3.14]. All later steps are classical post-processing of these outcomes.

**Step 1 (learning the buckets).** Since tr((X⊗X) SWAP) = tr(X²) ≥ 0, E‖ρ̂ − ρ‖_2² = tr(E[ρ̂⊗ρ̂] SWAP) − tr(ρ²) ≤ 2d/t + L d²/t² ≤ 2d/t + 2d²/t^{3/2}. Average k = ⌈d/√t⌉ of the estimates of σ and project the average onto the set of states in Frobenius norm. The projection is non-expansive, so the result σ̂ is a state with E‖σ̂ − σ‖_2² ≤ 4d/t, and with probability 0.9 its error e = ‖σ̂ − σ‖_2 satisfies e² ≤ 40 d/t. This uses k t ≤ d√t + t copies, which is at most 2C₀ times the bound of Theorem 1 because t ≤ C₀ d/ε². Let J = ⌈log₂ √min(t, d²)⌉. For a < J let B_a be the span of the eigenvectors of σ̂ with eigenvalue in (2^{−a−1}, 2^{−a}], and let B_J be the span of the remaining ones. Write P_a for the projector onto B_a, D_a = dim B_a and m_a = tr(P_a σ̂), so that D_a 2^{−a} ≤ 2 m_a for a < J.

**Step 2 (projected Hilbert-Schmidt statistics).** For a projector P let X_P be the average of tr(P Δ̂_i P Δ̂_j) over pairs i < j of fresh batches, with Δ̂_i = ρ̂_i − σ̂_i. Its mean is ‖P(ρ − σ)P‖_2².

*Lemma A.* Let D = tr P, ρ' = PρP, σ' = PσP and F = ‖ρ' − σ'‖_2. Then X_P separates F = 0 from F ≥ η with constant error probability once

nt ≥ C (1/η² + D/(√t η²) + √D ‖σ'‖_2/η² + √D/η).

Proof. The estimator Pρ̂P is unbiased for ρ', and its second moment is E[Pρ̂P ⊗ Pρ̂P] = ((t − 1)/t) ρ'⊗ρ' + (1/t)(ρ'⊗P + P⊗ρ') SWAP + (L/t²)(P⊗P) SWAP − (P⊗P) Lower_ρ (P⊗P), and (P⊗P) Lower_ρ (P⊗P) is again a non-negative combination of operators X⊗X. The variance bound of [1, Lemma 4.5 and Lemma 4.8] uses only these properties together with ρ' + σ' ⪯ 2P, tr ρ' ≤ 1 and L_ρ + L_σ ≤ 4√t (with L_ρ the value of L for ρ), so it holds with d replaced by D and ρ, σ by ρ', σ'. Chebyshev's inequality then gives the condition of [1, Theorem 4.3] with tr(ρ'σ') in place of tr(ρσ), at the threshold η²/2. Under ρ = σ, tr(ρ'σ') = ‖σ'‖_2². Under the alternative the error term carries F⁴ ≥ η⁴ in the denominator, tr(ρ'σ') ≤ ‖σ'‖_2 (‖σ'‖_2 + F) by Cauchy-Schwarz, and the extra term (D ‖σ'‖_2/η³)^{1/2} is at most the larger of √D ‖σ'‖_2/η² and √D/η.

**Step 3 (pairs of buckets).** By the triangle inequality ‖ρ − σ‖_1 ≤ Σ_{a,b} ‖P_a (ρ − σ) P_b‖_1, so some pair (a, b) has δ = ‖P_a (ρ − σ) P_b‖_1 ≥ δ₀ := ε/(J + 1)². For every pair with D_a, D_b ≥ 1 (an empty block cannot carry the distance), with U = B_a ⊕ B_b, D_U = dim U and r = min(D_a, D_b) (r = D_a when a = b), test X_{P_U} with η² = δ₀²/r. For the witness pair the block P_a (ρ − σ) P_b has rank at most r, so ‖P_U (ρ − σ) P_U‖_2² ≥ ‖P_a (ρ − σ) P_b‖_2² ≥ δ²/r ≥ η². The four terms of Lemma A are r/δ₀² ≤ d/δ₀², D_U r/(√t δ₀²) ≤ d²/(√t δ₀²), √(D_U r)/δ₀ ≤ d/δ₀, and the purity term √D_U · r · ‖P_U σ P_U‖_2/δ₀². For every pair,

√D_U · r · ‖P_U σ P_U‖_2 ≤ 2√2 d + d² 2^{−J} + d^{3/2} e.

Indeed ‖P_U σ P_U‖_2 ≤ ‖P_U σ̂ P_U‖_2 + e. Since σ̂ commutes with every P_a, ‖P_U σ̂ P_U‖_2 ≤ ‖P_a σ̂ P_a‖_2 + ‖P_b σ̂ P_b‖_2. For a < J, r ‖P_a σ̂ P_a‖_2 ≤ D_a^{3/2} 2^{−a} ≤ 2 √D_a m_a, and for a = J, r ‖P_J σ̂ P_J‖_2 ≤ D_J^{3/2} 2^{−J}. With 2^{−J} ≤ 1/√min(t, d²) and e² ≤ 40 d/t, the purity term is O(d²/(√t δ₀²)) for t ≤ d² and O(d/δ₀²) for t > d². So every pair needs O(max(d²/√t, d)/δ₀²) copies. All pairs are tested on the same batches, each with O(log(J + 2)) groups and the median, so that all (J + 1)² tests are correct together with probability 0.9. The tester rejects if some test rejects. Under ρ = σ every X_{P_U} has mean 0, so all tests accept with high probability. With 1/δ₀² = (J + 1)⁴/ε² this gives Theorem 1.

## Scope

- The bound is worst case. [1] also asks for instance-optimal bounds for closeness testing, which this folder does not give.
- Logarithmic factors and constants are not optimized.

## Lean

`lean/` (Lean 4 v4.36.0-rc1, Mathlib revision d875a8de) checks the following steps with only the standard axioms (`lean/axioms.txt`), in the module `CloseTest.Basic`.

- `bucket_card`, `bucket_sq`, `bucket_frob`: a bucket of level λ with mass m has D λ ≤ 2m, and r ‖σ̂_aa‖_2 ≤ 2 √D m for r ≤ D (with the eigenvalues of σ̂ as input). `last_bucket_frob`: the last bucket gives D_J^{3/2} λ_J.
- `pair_bound`, `pair_bound_final`: the inequality of Step 3 and its final form √D_U r ‖P_U σ P_U‖_2 ≤ (3 + √C) d²/s, with s = √t, from e² t ≤ C d, λ_J ≤ 1/s and s ≤ d.
- `rank_frob`: ‖X‖_1² ≤ r ‖X‖_2² for r singular values. `inner_le_purity`: ⟨ρ, σ⟩ ≤ ‖σ‖ (‖σ‖ + ‖ρ − σ‖) in any real inner product space. `geo_mean_le_max`: the extra term of Lemma A.
- `learning_error`, `learning_cost`: averaging k ≥ d/√t estimates gives (2d/t + 2d²/t^{3/2})/k ≤ 4d/t when t ≤ d², and for t ≤ C d/ε² the cost d√t + t is at most 2C times the bound of Theorem 1.
- Non-vacuity: `pair_bound_final_sat` gives numbers that satisfy all hypotheses of `pair_bound_final` with the left side at least 1/8 of the right side, and `learning_cost_content` shows that the cost bound with C = 1 fails for t > d/ε².

The Lean lemmas cover t ≤ d² (hypothesis s ≤ d). A pair of two buckets below level J enters `pair_bound_final` with the sums of their Frobenius norms and masses in the first slot. `rank_frob` takes the singular values as input.

Not formalized: the case t > d² of Steps 1 and 3, Lemma A (the variance computation of [1, Lemma 4.8] with the projections and Chebyshev's inequality), the second moment of [1, Theorem 3.11], the operator steps and the probability bookkeeping.

## Simulations

- `sim/c2_buckets.py`: on 400 random pairs of states (flat, heavy directions over a flat bulk, power-law and low-rank spectra, d up to 64) with an estimate at Frobenius distance e, it checks the purity inequality of Step 3 for every pair of buckets and tr(ρσ) ≤ ‖σ‖_2 (‖σ‖_2 + ‖ρ − σ‖_2). It also checks estimates that move eigenvalues across bucket edges with Frobenius error √(d/t), and a flat estimate of a state with one heavy direction, on which the inequality of Step 3 fails without its last term.

## References

1. C. Wadhwa, S. Chen. Optimal quantum state testing even with limited entanglement. arXiv:2604.07460 (2026).
2. C. Bădescu, R. O'Donnell, J. Wright. Quantum state certification. STOC 2019, arXiv:1708.06002.

## Use of AI

The results, proofs and scripts in this folder were produced with Claude Opus 5.5 (Anthropic) and checked with machine and AI checks.
