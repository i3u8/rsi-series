# Certifying the completely depolarizing channel from Choi states

1 December 2026

**Problem.** A channel M from a d_in-dimensional system to a d_out-dimensional system is given as a black box. Decide whether M is the completely depolarizing channel D(X) = tr(X) I/d_out, or whether ‖M − D‖_◇ ≥ ε in diamond distance. The queries are coherent and non-adaptive: all n channel uses act in parallel on one input state, and the outputs are measured jointly. For this setting [1] proves the upper bound O(d_in² d_out/ε²), the lower bound Ω(max(d_in^{3/2} d_out, d_in²)/ε²), and states that a matching upper bound would decide whether the crossover between its two lower bounds is real.

**Results.**

| | Previous best bound | This folder |
|---|---|---|
| Upper bound, non-adaptive (Choi states) | O(d_in² d_out/ε²) [1] | Õ((d_in^{5/3} d_out + d_in²)/ε² + d_in² d_out^{2/3}/ε^{4/3}) (Theorem 1) |
| Lower bound, testers that receive n Choi states | Ω(max(d_in^{3/2} d_out, d_in²)/ε²) [1] (any non-adaptive input) | Ω(d_in^{5/3} d_out/ε²) for d_out ≥ d_in^{1/3} (Theorem 2) |

So for testers that query on halves of maximally entangled states, the copy complexity is Θ̃((d_in^{5/3} d_out + d_in²)/ε²) whenever d_out ≥ d_in ε² (Õ hides factors polylogarithmic in d_in d_out/ε). The last term of Theorem 1 is below the first one exactly in this range. For general non-adaptive inputs the gap between [1] and Theorem 1 shrinks from √d_in to d_in^{1/6}.

**Status.** Claim (written proofs below). The scalar and counting steps are checked in Lean (`lean/`), and scripts in `sim/` check the exact identities and the tail bounds that the proofs use.

## Theorem 1 (upper bound)

There is a non-adaptive tester that feeds each of n channel uses one half of a maximally entangled state, accepts D with probability at least 2/3, and rejects every M with ‖M − D‖_◇ ≥ ε with probability at least 2/3, where

n = O( (d_in^{5/3} d_out + d_in²) L^5 / ε² + d_in² d_out^{2/3} L^3 / ε^{4/3} ),  L = log(d_in d_out/ε).

**Proof sketch.**

1. *Where the distance sits.* Write the Choi state of M as J = τ_in ⊗ τ_out + Δ, with tr_out Δ = 0. An input with reference marginal ρ produces the output deviation d_in (A ⊗ I) Δ (A ⊗ I) with A = ρ^{1/2}. Split the eigenvalues of A into dyadic levels. Some pair of levels (j, l), with r_j ≤ r_l eigenvalues, carries a block P_j Δ P_l of trace norm at least ε 2^{j+l}/(2 d_in L²), and 2^j ≥ √r_j/2 because the eigenvalues of A² sum to 1.
2. *Two tests.* The block bound gives two lower bounds. (F) ‖Δ‖_F² ≥ ε² r_l/(64 d_in² d_out L⁴), so a collision test on the Choi states detects M once n ≳ d_in² d_out L⁴/(r_l ε²). (S) Let Q be the span of both levels, k = dim Q ≤ 2 r_l. Projecting the reference half of a Choi state onto Q succeeds with probability exactly k/d_in under both hypotheses. The post-measurement state on Q ⊗ C^{d_out} is τ ⊗ τ + (d_in/k) P_Q Δ P_Q, and its Frobenius distance from the maximally mixed state is at least ε/(8L²) in units of 1/√(k d_out).
3. *Scan.* For every k and every Q in a net of the k-dimensional subspaces (all k ≤ d_in) (log-size t = O(k d_in L)) we run the mixedness test of Lemma 3, whose false-alarm probability is exponentially small, on the copies whose reference half landed in Q. The quantum OR lemma [2, Corollary 11] combines all these projective tests into one measurement. It fires with probability at least 1/8 if one test accepts with probability 0.9, and with probability at most 4 Σ_Q (false-alarm probability) under D.
4. *Bookkeeping.* With m = n k/d_in copies in Q, Lemma 3 needs n ≳ (√k d_in^{3/2} d_out + d_in²)/ε² + d_in² √(k d_out)/ε up to logarithms. Taking the cheaper of (F) and (S) for each r_l, the worst case is r_l = d_in^{1/3}, which gives the bound.

**Lemma 3 (mixedness test with exponentially small false-alarm probability).** Let ω be a state on C^K, 0 < f ≤ min(1, K ‖ω − I/K‖_F²) and t ≥ 1. From m copies, measure the Young diagram λ (weak Schur sampling), and reject if c(λ) − m(m−1)/(2K) ≥ x or λ_1 ≥ m/K + y, where c(λ) is the content sum. With y = 2√m + O(√((m/K + √m)(t + ln m)) + t + ln m) and x = 2m√t + 8mt/K + 2(y + 1)t, the false-alarm probability for ω = I/K is at most 3e^{−t}, and ω is rejected with probability at least 0.9 once m ≥ C(K√t/f + t/f + t√(K/f)).

Proof idea. Under I/K, grow the diagram one box at a time (the Young-basis chain on the first 1, 2, ..., m copies). The added box lands in row i with probability (1/K) ∏_{j≠i}(1 + 1/(l_i − l_j)), where l_j = λ_j − j. Its content has conditional mean |λ|/K and conditional second moment |λ| + 2c(λ)/K, exactly. Both identities follow from the expansion of ∏_j (z − l_j)/(z − l_j − 1). So c(λ) − |λ|(|λ|−1)/(2K) is a martingale whose conditional variance grows linearly in the martingale itself, as for a squared Bessel process. The content of a new box is at most λ_1. The first row concentrates at m/K + 2√m [3, Theorem 5.2], with tails from concentration for certifiable functions, because λ_1 is the longest weakly increasing subsequence of a uniform random word. A martingale Bernstein inequality with one-sided bounded increments, stopped when the martingale first reaches x, gives the null bound. Under the alternative, Chebyshev's inequality with the exact variance of Σ_{i<j} SWAP_ij finishes the proof.

## Theorem 2 (lower bound for Choi-state testers)

Let d_out ≥ d_in^{1/3}, ε ≤ 1/4 and d_in large enough. Any tester that receives n copies of the Choi state of M and decides D against ‖M − D‖_◇ ≥ ε with success probability 2/3 needs n ≥ c d_in^{5/3} d_out/ε².

**Hard family.** Take W: C^r → C^{d_in} a Haar-random isometry with r = d_in^{1/3}, and G = σ Π(H), where H is a random Hermitian Gaussian matrix on C^r ⊗ C^{d_out}, Π removes the partial trace over the output, and σ = c₁ ε/(√r d_out^{3/2}), c₁ = (3π/8)(1 + δ)/√(1 − 1/d_out²). The Choi state is τ ⊗ τ + (1/d_in)(W ⊗ I) G (W† ⊗ I), conditioned on ‖G‖_1 ≥ rε and ‖G‖_op ≤ 1/d_out. The maximally entangled input on the range of W shows ‖M − D‖_◇ ≥ ‖G‖_1/r ≥ ε.

**Proof sketch.** χ² + 1 is at most a constant times E exp(n d_out d_in^{−1} ⟨G, (O ⊗ I) G′ (O† ⊗ I)⟩), with O = W†W′. Integrating out G′ and then G gives ∏_{a,b} (1 − θ² c_a c_b)^{−d_out²/2}, where c_a are the squared cosines of the principal angles between the two ranges and θ = c₁² n ε²/(r d_in d_out²). This is at most exp(κ s²), with s = Σ c_a and κ = θ² d_out²/(2(1 − θ²)). The principal angles form a Jacobi ensemble with β = d_in − 2r, and the Selberg integral with the integer g = ⌈3β/4⌉ gives P(s ≥ u) ≤ e^{−gu} ∏_{j<r} [(β − g + j)! (β + r + j)!]/[(β + j)! (β − g + r + j)!] ≤ exp(−(3/4)β u + 3r² + 1) once β ≥ 4r². The second moment stays bounded while n ≤ c min(r d_in d_out², √r d_in^{3/2} d_out, d_in² d_out/r)/ε². At r = d_in^{1/3} the last two terms are equal to d_in^{5/3} d_out.

## Scope

- Theorem 1 uses only maximally entangled inputs, and Theorem 2 covers exactly this access model. For general non-adaptive inputs the best lower bound remains Ω(max(d_in^{3/2} d_out, d_in²)/ε²) [1].
- The last term of Theorem 1 comes from the one-sided increment bound in Lemma 3. Exact computations of the Schur-Weyl measure (`sim/capped_exact.py`) suggest that a version of Lemma 3 with capped rows has no such term.
- The gain over [1] is asymptotic: it needs min(d_in^{1/3}, d_out, (d_out/ε²)^{1/3}) to exceed the polylogarithmic factors.
- Constants are not optimized, and the tester is not computationally efficient (it scans a net of subspaces).

## Lean

`lean/` (Lean 4 v4.36.0-rc1, Mathlib revision d875a8de) checks the following steps with only the standard axioms (`lean/axioms.txt`), in the module `DepolCert.Basic`.

- `level_card`: a dyadic level with eigenvalues above x/2 and squares summing to at most 1 has √r ≤ 2/x. `frob_F`, `frob_S`: the bounds (F) and (S) of Step 2 of Theorem 1.
- `min_le_cube`, `bookkeeping`: min(A/r, √r B) ≤ X whenever X³ = AB², so the cheaper test costs at most d_in^{5/3} d_out for every level size r (with d_in = y⁶), and the same lemma gives the last term of Theorem 1. `extra_le_main_iff`: that term is below the first one exactly when d_in ε² ≤ d_out.
- `freedman_exponent`, `variance_sum`: the threshold x of Lemma 3 satisfies x² ≥ 2t(v + bx), so the Freedman bound is at most e^{−t}, and the conditional variances sum to at most v.
- `log_mgf_bound`: ∏_{a,b} (1 − θ² c_a c_b)^{−D/2} ≤ exp(κ s²) with κ = Dθ²/(2(1 − θ²)), for c_a ∈ [0, 1] and θ² < 1. `factorial_ratio`, `selberg_ratio`: the ratio of Selberg normalizations is at most exp(g r²/(β − g + 1)) for integers 0 ≤ g ≤ β. `tail_constants`: with g ≤ 3β/4 + 1 and β ≥ 4r² this is at most exp(3r² + 1). `lb_balance`: the three constraints of Theorem 2 at r = d_in^{1/3}.
- Non-vacuity: `min_le_cube_tight` (equality at the balancing point), `freedman_content` (with x = m√t the inequality fails), `selberg_content` (for β = g = r = 1 the ratio is 2, above exp(1/2)), `tail_constants_sat` and `frob_F_sat` (hypotheses satisfiable, with the conclusion within a factor 1.02, respectively equal).

Not formalized: the operator steps (Hölder, off-diagonal blocks, the net and the quantum OR lemma [2]), the martingale and concentration arguments of Lemma 3, the Gaussian and Jacobi ensemble integrals of Theorem 2 and the Selberg integral itself.

## Simulations

- `sim/transition_identity.py`: the two conditional moment identities, in exact rational arithmetic on 400 random diagrams.
- `sim/casimir_exact.py`, `sim/capped_exact.py`: exact null tails of the content statistic, uncapped and with capped rows.
- `sim/casimir_rsk.py`: Monte Carlo of the content statistic via row insertion, null and alternative means.
- `sim/lb_checks.py`: the overlap identity, the spectrum c_a c_b of the averaged quadratic form, and the Selberg tail bound against sampled subspaces.

## References

1. H. Ghosh, A. Jackson, A. Datta. Lower bounds for testing the completely depolarizing channel. arXiv:2611.20366 (2026).
2. A. W. Harrow, C. Y.-Y. Lin, A. Montanaro. Sequential measurements, disturbance and property testing. SODA 2017, arXiv:1607.03236.
3. R. O'Donnell, J. Wright. Efficient quantum tomography. STOC 2016, arXiv:1508.01907.

## Use of AI

The results, proofs and scripts in this folder were produced with Claude Opus 5.5 (Anthropic) and checked with machine and AI checks.
