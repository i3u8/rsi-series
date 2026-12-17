# Instance-dependent closeness testing of quantum states

1 December 2026

**Problem.** Given copies of two unknown d-dimensional states ρ and σ, decide whether ρ = σ or ‖ρ − σ‖_1 ≥ ε. The measurements may act jointly on all copies. In the worst case Θ(d/ε²) copies are necessary and sufficient [3]. For certification, where σ is known, the copy complexity depends on σ: for ε < 1/12 it lies between Ω̃(‖σ_low‖_{1/2}/ε²) and Õ(‖σ*‖_{1/2}/ε²) [2]. Here ‖x‖_{1/2} = (tr √x)² = d F(x, I/d), σ* is σ with its smallest eigenvalues of total mass ε²/20 removed, and σ_low is σ with suitably chosen eigenvalues of total mass at most 12ε removed. [1, Section 1.3] asks whether instance-optimal bounds also hold for closeness testing, where only copies of σ are available.

**Result.**

| | Previous best bound | This folder |
|---|---|---|
| Closeness testing, general measurements | O(min(d, r_ε(σ))/ε²), implied by [3] | Õ(min(d/ε², ‖σ*‖_{1/2}/ε² + d^{4/3}/ε^{4/3})) (Theorem 1) |

Here r_ε(σ) is the smallest r such that the eigenvalues of σ outside its r largest ones sum to at most ε/(8√r). The previous bound follows from the Hilbert-Schmidt test of [3]: if σ_r keeps the r largest eigenvalues and τ = tr(σ − σ_r), then ρ − σ_r has a negative part of rank at most r and trace norm at least (ε − 2τ)/2, so ‖ρ − σ‖_2 ≥ (ε − 2τ)/(2√r) − τ ≥ ε/(4√r) when τ ≤ ε/(8√r).

The copy complexity of closeness testing is at least that of certifying σ, so it is Ω̃(‖σ_low‖_{1/2}/ε²) by [2] for ε < 1/12. Theorem 1 therefore matches the certification bounds of [2], with the same gap between σ* and σ_low, for every σ with ‖σ*‖_{1/2} ≥ d^{4/3} ε^{2/3}. Below this threshold the second term of Theorem 1 is the price of learning the eigenspaces of σ from its copies. Theorem 1 improves on the previous bound for states with a few heavy directions and a light part spread over many dimensions. For the spectrum (1 − ε, ε/(d − 1), …, ε/(d − 1)), for example, r_ε(σ) ≥ d/2 and ‖σ*‖_{1/2} ≤ 2(1 + εd), so for d^{−2} ≤ ε ≤ d^{−1/2} the bound is Õ(d^{4/3}/ε^{4/3}), a factor of order (d ε²)^{−1/3} below the previous bound up to logarithmic factors.

**Status.** Claim (written proof below). The scalar steps are checked in Lean (`lean/`), and the script in `sim/` checks the deterministic inequalities of Steps 3 and 4 on random instances.

## Theorem 1

For all d ≥ 2 and 0 < ε ≤ 1 there is a tester that decides ρ = σ against ‖ρ − σ‖_1 ≥ ε with success probability at least 2/3 from

n = O( min{ d/ε², (‖σ*‖_{1/2}/ε² + d^{4/3}/ε^{4/3}) · L⁵ log L } )

copies of each state, where L = log(d/ε).

## Proof

The tester works in stages, and each stage measures fresh copies. It uses three tools.

- *Learning* [4, Theorem 1.2]. From C copies of σ, the estimator of [4] returns a state σ̂ with E‖σ̂ − σ‖_2² ≤ 4d/C.
- *Hilbert-Schmidt test* [3, Theorem 1.4], [2, Lemma 6.2]. O(log(1/β)/η²) copies of each of two unknown states decide, with error probability β, between equality and Hilbert-Schmidt distance above η.
- *Blocks of a state* [5, Lemma 3.15]. For a state ρ and orthogonal projectors P, Q with PQ = 0, ‖PρQ‖_1 ≤ √(tr(Pρ) tr(Qρ)).

**Step 1 (buckets).** Take C = ⌈d^{4/3}/ε^{4/3}⌉ copies of σ and compute σ̂. By Markov's inequality, e = ‖σ̂ − σ‖_2 satisfies e² ≤ 40d/C with probability 0.9. Let J = ⌈log₂(d²/ε²)⌉ and m = J + 1. For a < J let B_a be the span of the eigenvectors of σ̂ with eigenvalue in (2^{−a−1}, 2^{−a}], and let B_J be the span of the remaining ones. Write P_a for the projector onto B_a, D_a = dim B_a, w_a = tr(P_a σ), and for a pair (a, b) let U = B_a ⊕ B_b and r = min(D_a, D_b) (r = D_a when a = b). By the triangle inequality ‖ρ − σ‖_1 ≤ Σ_{a,b} ‖P_a (ρ − σ) P_b‖_1, so under the alternative some pair has δ = ‖P_a (ρ − σ) P_b‖_1 ≥ δ₀ := ε/m². Every later step is correct for any orthogonal decomposition; the learning error only enters the cost.

**Step 2 (one test per pair).** For each unordered pair {a, b} (with a = b allowed) such that D_a, D_b ≥ 1:

1. Estimate w_ρ = tr(P_U ρ) and w_σ = tr(P_U σ) to within δ₀/16, for all pairs together with probability 0.95. This takes O(log m/δ₀²) copies of each state in total, measured with the projective measurement {P_0, …, P_J}. Reject if the estimates differ by more than δ₀/8.
2. If the estimate ŵ_σ is below δ₀/4, skip the pair.
3. Otherwise let W = ŵ_σ + δ₀/16 and η = 3δ₀/(8W√r). Measure {P_U, I − P_U} on M = O(r W log m/δ₀²) further copies of each state. If fewer than N = O(r W² log m/δ₀²) copies of either state land in U, reject. Otherwise run the Hilbert-Schmidt test with gap η and error probability 1/(20 m²) on the conditional states ρ_U = P_U ρ P_U/w_ρ and σ_U = P_U σ P_U/w_σ.

The tester rejects if some pair rejects.

*Null hypothesis.* The weight estimates differ by at most δ₀/8, w_σ ≥ 3δ₀/16 and W ≤ w_σ + δ₀/8 ≤ 5w_σ/3 for every pair that is not skipped. So enough copies land in U, by Chernoff's inequality, and ρ_U = σ_U. All pairs accept with probability at least 0.8.

*Alternative.* Take the pair with δ ≥ δ₀. If the weight test passes, then |w_ρ − w_σ| ≤ δ₀/4. By [5, Lemma 3.15], δ ≤ ‖P_a ρ P_b‖_1 + ‖P_a σ P_b‖_1 ≤ w_ρ + w_σ. Skipping would give w_σ < 5δ₀/16 and w_ρ < 9δ₀/16, so δ < δ₀; hence the pair is tested. From P_a (ρ − σ) P_b = w_ρ P_a (ρ_U − σ_U) P_b + (w_ρ − w_σ) P_a σ_U P_b,

‖P_a (ρ_U − σ_U) P_b‖_1 ≥ (δ − |w_ρ − w_σ|)/w_ρ ≥ 3δ₀/(4 w_ρ) ≥ 3δ₀/(8W),

since w_ρ ≤ w_σ + δ₀/4 ≤ 2W. The block has rank at most r, so ‖ρ_U − σ_U‖_2 ≥ η, and the Hilbert-Schmidt test rejects with probability at least 1 − 1/(20m²), unless the pair was already rejected for too few copies.

**Step 3 (cost per pair).** A tested pair has w_σ(U) ≥ 3δ₀/16 and uses O(r W log m/δ₀²) copies with W ≤ 5 w_σ(U)/3. Since r ≤ min(D_a, D_b),

r (w_a + w_b) ≤ 2 D_c w_c,

where c is the bucket of the pair with the larger mass, so w_c ≥ 3δ₀/32. Call such buckets relevant and let R be their set. Each relevant bucket is charged by at most m unordered pairs, so all pair tests together use O(m log m · Σ_{a∈R} D_a w_a/δ₀²) copies.

**Step 4 (learning error).** For a < J, w_a ≤ tr(P_a σ̂) + |tr(P_a (σ − σ̂))| ≤ D_a 2^{−a} + √D_a e, and D_a² 2^{−a} ≤ 2(Σ_{i∈B_a} √μ_i)², where μ_1 ≥ μ_2 ≥ … are the eigenvalues of σ̂. For a = J, D_J w_J ≤ d² 2^{−J} + D_J^{3/2} e. Let S be the set of indices of the eigenvalues of σ̂ in relevant buckets below level J, and let λ_1 ≥ λ_2 ≥ … be the eigenvalues of σ. The Hoffman-Wielandt inequality gives Σ_i (μ_i − λ_i)² ≤ e², so by Hölder's inequality

Σ_{i∈S} √μ_i ≤ Σ_{i∈S} √λ_i + Σ_{i∈S} |μ_i − λ_i|^{1/2} ≤ Σ_{i∈S} √λ_i + d^{3/4} e^{1/2}.

Let T be the set of indices of the eigenvalues removed in σ*. Then Σ_{i∈S∩T} √λ_i ≤ (|T| ε²/20)^{1/2} by Cauchy-Schwarz, so Σ_{i∈S} √λ_i ≤ tr √σ* + (d ε²/20)^{1/2}. With Σ_a D_a^{3/2} ≤ d^{3/2} this gives

Σ_{a∈R} D_a w_a ≤ 6 ‖σ*‖_{1/2} + d ε²/3 + 7 d^{3/2} e + d² 2^{−J}.

Here d² 2^{−J} ≤ ε², and 7 d^{3/2} e ≤ 7√40 d²/√C ≤ 45 d^{4/3} ε^{2/3}. Dividing by δ₀² = ε²/m⁴ and adding C ≤ 2 d^{4/3}/ε^{4/3} copies for learning gives the second bound of Theorem 1, with probability at least 0.9 over the learning step.

**Step 5 (budget).** As usual for instance-dependent bounds, the tester receives a number n of copies, and the claim is that it succeeds once n is at least the bound of Theorem 1 for the unknown σ. If n ≥ K d/ε² for a suitable constant K, the tester runs the closeness test of [3]. Otherwise it runs Steps 1 and 2 and accepts if their planned cost exceeds n. Under the null hypothesis this only lowers the rejection probability. Under the alternative, an overflow requires a failure of the learning step (probability 0.1) or of the weight estimates (probability 0.05), so the error probabilities add up to less than 1/3.

## Scope

- The second term d^{4/3}/ε^{4/3} comes from learning σ in Frobenius norm and does not depend on σ. The bound matches the certification bounds of [2] when ‖σ*‖_{1/2} ≥ d^{4/3} ε^{2/3}, which needs ε ≤ d^{−1/2}. For smaller ‖σ*‖_{1/2} the exact instance-dependent complexity of closeness testing is open.
- The tester is adaptive across its stages, and the measurements within a stage are entangled across copies.
- Step 4 does not use the relevance of the buckets; it bounds Σ_a D_a w_a over all buckets.
- Constants and logarithmic factors are not optimized.

## Lean

`lean/` (Lean 4 v4.36.0-rc1, Mathlib revision d875a8de) checks the following steps with only the standard axioms (`lean/axioms.txt`), in the module `InstClose.Basic`.

- `skip_sound`: the skip rule of Step 2 (estimates within δ₀/16, estimates within δ₀/8 of each other, ŵ_σ < δ₀/4 and δ ≤ w_ρ + w_σ give δ < δ₀). `witness_gap`: the conditional gap 3δ₀/(8W) of Step 2.
- `pair_cost`: r (w_a + w_b) ≤ 2 D_a w_a for r ≤ D_a and w_b ≤ w_a.
- `sqrt_perturb`: Σ_{i∈S} √μ_i ≤ Σ_{i∈S} √λ_i + |S|^{3/4} (Σ_{i∈S} (μ_i − λ_i)²)^{1/4} for non-negative μ, λ. `sum_sqrt_le`: Σ_{i∈T} √λ_i ≤ (|T| Σ_{i∈T} λ_i)^{1/2}. `sum_three_halves`: Σ D_a^{3/2} ≤ (Σ D_a)^{3/2}. `three_sq`: (x + y + z)² ≤ 3(x² + y² + z²).
- `bucket_sq`: D² λ ≤ 2 (Σ √μ_i)² for D eigenvalues in (λ/2, λ]. `learning_balance`: with u³ = d²/ε² and √C ≥ u, d²/(√C ε²) ≤ u².
- Non-vacuity: `skip_sound_sat` and `witness_gap_sat` give numbers that satisfy all hypotheses, `pair_cost_tight` gives numbers that satisfy the hypotheses of `pair_cost` with equality, and `sqrt_perturb_content` shows that the perturbation term is needed.

Not formalized: the operator steps (the triangle inequality over blocks, the block inequality of [5], the Hoffman-Wielandt inequality, the rank bound), the learning bound of [4], the Hilbert-Schmidt test of [3] and the probability bookkeeping.

## Simulations

- `sim/learned_buckets.py`: on 600 random instances (flat, low-rank, power-law, a pure state with weak noise, and K heavy directions over a light flat part, d up to 64, ε from 10⁻³ to 0.5), with estimates from random Frobenius errors and from rotations of the eigenbasis, it checks the inequality of Step 4, the pair inequality of Step 3 and the perturbation bound for the square roots of the spectra.

## References

1. C. Wadhwa, S. Chen. Optimal quantum state testing even with limited entanglement. arXiv:2604.07460 (2026).
2. R. O'Donnell, C. Wadhwa. Instance-optimal quantum state certification with entangled measurements. STOC 2026, arXiv:2507.06010.
3. C. Bădescu, R. O'Donnell, J. Wright. Quantum state certification. STOC 2019, arXiv:1708.06002.
4. R. O'Donnell, J. Wright. Efficient quantum tomography. STOC 2016, arXiv:1508.01907.
5. S. Chen, J. Li, R. O'Donnell. Toward instance-optimal state certification with incoherent measurements. COLT 2022, arXiv:2102.13098.

## Use of AI

The results, proofs and scripts in this folder were produced with Claude Opus 5.5 (Anthropic) and checked with machine and AI checks.
