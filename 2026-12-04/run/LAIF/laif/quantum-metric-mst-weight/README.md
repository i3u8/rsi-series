# Quantum estimation of metric MST weight

Written 1 Dec 2026.

A metric on n points is given by its distance matrix, and an algorithm reads one distance d(p, q) per query. The task is to estimate the weight mst of a minimum spanning tree within a factor 1 ± ε. Classically this takes O~(n ε^{-8}) queries and time, which is sublinear in the n² entries of the input, and every classical algorithm with any constant factor needs Ω(n) queries [1]. For graphs of bounded degree, the estimate through counting connected components of threshold graphs goes back to [2]. On a quantum computer, a minimum spanning tree of a complete graph can be computed exactly with Θ(n^{1.5}) queries [3]. A quantum estimator of MST weight in sublinear time is listed as an open application in [4].

**Model.** Queries return one entry of the distance matrix. Time counts quantum gates and classical operations; no quantum random access memory is used. With b-bit distances, each gate count carries an extra factor poly(b). An algorithm must answer correctly with probability at least 2/3.

## Results

| Problem | Previous best bound | Quantum bound |
|---|---|---|
| metric MST weight, factor 1 ± ε | classical O~(n ε^{-8}) [1]; quantum exact Θ(n^{1.5}) [3] | O~(√n ε^{-9}) queries and time (Theorem 1) |
| metric MST weight, any constant factor | classical Ω(n) [1] | Ω(√n) queries (Theorem 2) |
| metric MST weight, factor 1 + ε | | Ω(√(n/ε)) queries for 1/n ≤ ε ≤ 1/10 (Theorem 2) |
| metric TSP and Steiner tree, factor 2 + ε | classical O~(n ε^{-8}) and O~(k ε^{-8}), implied by [1] | O~(√n ε^{-9}), O~(√k ε^{-9}) for k terminals (Corollary 3) |
| (1,2)-TSP, factor 1.75 + ε | | O~(√(n d̄) ε^{-1.5} + √n ε^{-1}) expected queries (Corollary 4) |

Theorems 1 and 2 give the quantum query complexity of the problem up to polylogarithmic factors in n, for every fixed ε. In ε the two bounds are polynomially apart.

### Preliminaries

For t > 0 let G(t) be the graph on the n points with an edge pq whenever d(p, q) ≤ t, and c(t) its number of connected components. The number of MST edges of weight larger than t is c(t) − 1, so

  mst = ∫₀^∞ (c(t) − 1) dt.

For levels t_i = t₀(1 + ε)^i this gives ε t_i (c(t_{i+1}) − 1) ≤ ∫_{t_i}^{t_{i+1}} (c − 1) ≤ ε t_i (c(t_i) − 1) (Lemma 1).

**Lemma 3 (separated sets).** If S is δ-separated, that is d(s, s') ≥ δ for all s ≠ s' in S, then |S| ≤ 1 + 2 mst/δ.

*Proof.* A spanning tree of S has weight at least (|S| − 1)δ. Doubling an MST of all points, shortcutting the tour to S and deleting one edge gives a spanning path of S of weight at most 2 mst. ∎

Two consequences, with deg_t(p) the degree of p in G(t):
- (4a) Σ_p 1/(deg_t(p) + 1) ≤ 1 + 4 mst/(εt). Take a maximal (εt/2)-separated set S and assign each point to a member of S within distance εt/2. The ball of radius εt/2 around s lies in the closed neighbourhood of every point assigned to s, so the points assigned to s contribute at most 1, and |S| is bounded by Lemma 3.
- (4b) The number of points of degree at most a is at most (a + 1)(1 + 2 mst/(εt)), by the same argument with a maximal εt-separated subset of these points.

**Normalization.** Quantum maximum finding gives W̃ = max_q d(p₀, q) with O(√n) queries, and Δ/2 ≤ W̃ ≤ Δ ≤ mst for the diameter Δ. Take t₀ = εW̃/n and I = ⌈ln(2n/ε)/ln(1 + ε)⌉ = O(ε^{-1} log(n/ε)) levels. Then t_I ≥ Δ, so c = 1 above the last level, and ∫₀^{t₀} (c − 1) ≤ (n − 1)t₀ ≤ ε mst. No bound on the aspect ratio and no lower bound on mst are needed.

### The traversal

Trav(p, t) keeps a set R of representatives, starting with R = {p}. It repeatedly uses Grover search for a point q with εt ≤ min_{r ∈ R} d(q, r) ≤ (1 + ε)t; each check reads |R| distances, and the search runs with error 1/poly(n) in O(√n |R| log n) queries. A point that is found joins R. If |R| exceeds K, the traversal stops and reports that it was truncated. If no point is found, it returns R and E = {q : min_{r ∈ R} d(q, r) < εt}.

**Lemma 2.** (i) If the traversal is not truncated, C_p(t) ⊆ E ⊆ C_p((1 + ε)t), where C_p(s) is the component of p in G(s). (ii) R is εt-separated and lies in C_p((1 + ε)t). (iii) Let 𝒟 be the set of components of G((1 + ε)t) that contain a point whose traversal is truncated with positive probability. Then |𝒟|(K + 1) ≤ 1 + 2 mst/(εt).

*Proof.* (i) If q ∈ E with d(q, r) < εt and d(q, u) ≤ t, then d(r, u) < (1 + ε)t. Since no further point was found, min_r d(u, r) < εt, so u ∈ E. Hence E is closed under the edges of G(t) and contains C_p(t). Every point of E lies within εt of a representative, and consecutive representatives are joined by steps of length at most (1 + ε)t, so E ⊆ C_p((1 + ε)t). (ii) A new representative has distance at least εt to all earlier ones. (iii) Each component in 𝒟 contains K + 1 representatives that are εt-separated, and representatives in different components of G((1 + ε)t) are more than (1 + ε)t apart. Lemma 3 applies to their union. ∎

The set E depends on the start point, and the estimator only uses the sandwich (i). The traversal follows the (1 + ε)t variant sketched in [1, Section 7]. Any candidate may join R, so Grover search replaces minimum finding.

### Theorem 1

For 0 < ε ≤ 1/10 there is a quantum algorithm that outputs M with |M − mst| ≤ ε·mst with probability at least 2/3, using O~(√n ε^{-9}) queries and the same gate complexity up to polylogarithmic factors, without quantum random access memory.

*Proof.* Fix ζ = Θ(ε²/log(n/ε)) and K = ⌈1/ζ⌉. For a level t, one sample of the sampler S_t draws a uniform point p and X = 1/U for U uniform on a grid of ⌈n/ε⌉³ points in (0, 1], so Pr[X ≥ a] = 1/a for a ≥ 1 up to (ε/n)². It then runs three steps.
1. A degree test estimates deg_t(p) within a factor 2 in stages; stage j tests deg_t(p) ≥ n/4^j at cost O~(2^j), so the test stops after O~(√(n/(deg_t(p) + 1))) queries. If the estimate exceeds 4X, output 0.
2. Run Trav(p, t). If it is truncated, output 0.
3. Count |E| within a factor 1 ± ζ at the fixed cost O~(√n |R|/ζ), and output 1 if X is at least this count ẽ.

A rejection in step 1 implies deg_t(p) > 2X, so |E| > 2X and ẽ > X: step 1 never changes the output and only saves time. With f(p) the probability of output 1 given p, Lemma 2 gives

  (c((1 + ε)t) − |𝒟|)/(1 + ζ) ≤ Σ_p f(p) ≤ c(t)/(1 − ζ),  |𝒟| ≤ ζ(1 + 2 mst/(εt)).  (★)

*Cost.* Let Q = K²/2 + K/ζ = O(ζ^{-2}), so steps 2 and 3 cost O~(√n Q). Step 1 passes only if deg_t(p) ≤ 8X, which has probability at most 16/(deg_t(p) + 1). By (4a), the running time T of one sample satisfies E[T²] ≤ 34 Q² polylog(n) · min(n, Λ) with Λ = 1 + 4 mst/(εt).

*Estimation.* With probability 1/2 the sample is replaced by a coin with bias λ = min(1, L̂/n), where L̂ = 1 + 4G/(εt) and G is a guess with mst/2 < G ≤ 3 mst. The output bit then has mean μ_pad = (μ + λ)/2 ≥ λ/2, with μ = Σ_p f(p)/n. The variable-time mean estimation of [4, Section 3] reaches relative error ζ with O~(Δ_S ζ^{-2} T_ℓ2 log⁴ T_max) gates, where Δ_S ≥ √(E[v²])/E[v] = 1/√μ_pad for a bit v and T_ℓ2 = √(E[T²]) is the ℓ₂-average running time of [5]. Since T_ℓ2²/μ_pad ≤ 136 n Q², one level costs O~(√n Q ζ^{-2}) = O~(√n ζ^{-4}). The estimate ĉ_t = n(2μ̂ − λ) satisfies |ĉ_t − Σ_p f(p)| ≤ ζ(Σ_p f(p) + L̂).

*Assembly.* Output M = Σ_i ε t_i (ĉ_{t_i} − 1). By Lemma 1, (★), c(t) ≤ 1 + mst/t and L̂ ≤ 1 + 12 mst/(εt),

  |M − mst| ≤ (2ε + 2ε²) mst + Σ_i ε t_i ζ O(1 + mst/(εt_i)) ≤ (2ε + O(ζI) + O(ε²)) mst,

which is O(ε) mst for ζ = ε/(5I); rescaling ε gives the claim.

*Guess.* Try G_j = 2nW̃/2^j for j = 0, 1, ..., at most log₂(2n) rounds, and stop at the first j with M_j ≥ G_j/2. Errors scale with max(G_j, mst). If M_j < G_j/2 then mst < 0.6 G_j, and the round with G_j in (mst/2, mst] stops, so the final round has G_j > mst/2 and mst ≥ G_j/3. Each estimate gets the fixed budget of the round with G = mst/2 and is cut off there, so earlier rounds do not raise the worst-case cost.

The total is I = O~(ε^{-1}) levels at O~(√n ζ^{-4}) = O~(√n ε^{-8}) each, times polylogarithmic factors for the rounds and a union bound over all estimates, which gives O~(√n ε^{-9}). ∎

### Theorem 2

Approximating metric MST weight within any constant factor B needs Ω(√n) quantum queries. Approximating it within a factor 1 + ε needs Ω(√(n/ε)) quantum queries for 1/n ≤ ε ≤ 1/10.

*Proof.* For x ∈ {0, 1}^n let d(i, j) = 1 if x_i = x_j = 0 and d(i, j) = D otherwise, for i ≠ j. Every triangle with an edge of length D has at least two such edges, so d is a metric, and mst = (n − |x| − 1) + D|x| for |x| ≤ n − 1. Each distance query costs two queries to x.
- With |x| ∈ {0, 1} and D = 2B²n, mst is n − 1 or n − 2 + 2B²n > B²(n − 1), so an estimate within [mst/B, B·mst] computes the OR of n bits, which needs Ω(√n) queries [6].
- With |x| ∈ {k, k + 1} for k = ⌊1/(5ε)⌋ and D = n², the estimates for weight k and weight k + 1 do not overlap, (1 + ε) mst_k < (1 − ε) mst_{k+1}. Distinguishing Hamming weight k from k + 1 needs Ω(√(k(n − k))) queries [6, 7], which is Ω(√(n/ε)). ∎

The same instances give Ω(√n) for metric TSP and Steiner tree with any constant factor.

### Corollary 3

Metric TSP lies in [mst, 2 mst], and for a terminal set S of size k, the Steiner tree weight lies in [mst(S)/2, mst(S)]. Theorem 1 therefore estimates metric TSP within a factor 2 + ε with O~(√n ε^{-9}) queries, and the Steiner tree weight within a factor 2 + ε with O~(√k ε^{-9}) queries when S is given as a list.

### Corollary 4

In a (1,2)-metric, let G₁ be the graph of pairs at distance 1, with maximum matching size μ and average degree d̄. Then TSP ∈ [max(n, 2n − 2μ − 1), 2n − μ]; the term −1 covers a Hamiltonian G₁ such as an odd cycle, where TSP = n. The quantum matching-size estimator of [quantum-matching-size-estimation](../quantum-matching-size-estimation/) (Theorem 6 there) returns μ̂ with μ/2 − εn ≤ μ̂ ≤ μ, for ε ≥ 1/n, using O~(√(n d̄) ε^{-1.5} + √n ε^{-1}) queries in the adjacency-matrix model; the count is expected, and worst case when an upper bound on d̄ is given. The output Y = 2n − μ̂ satisfies TSP ≤ Y ≤ (1.75 + O(ε)) TSP, with the worst case at μ = n/2. The bound is sublinear only when d̄ = o(n).

## Scope

- In n the bounds are tight up to polylogarithmic factors. The exponent 9 of 1/ε is not optimized, and the gap to the lower bound Ω(√(n/ε)) is polynomial in 1/ε.
- Estimating metric TSP within a factor below 2 is not covered. The best quantum bound known to us for that goes through an exact MST with Θ(n^{1.5}) queries [3].
- The analysis uses the variable-time mean estimation of [4] as stated there.

## Checks

- [sim/mst_estimator.py](sim/mst_estimator.py) runs the estimator with each quantum subroutine replaced by its guarantee, on seven families of metrics (Euclidean, two far clusters, a geometric line with aspect ratio about 10⁵, hidden far points, random tree metrics, (1,2)-metrics, dense tight clusters) with n from 40 to 400. It asserts Lemma 2 (i) to (iii), Lemma 3, (4a), (4b), (★), the final error bound, and the bound on E[T²] used in the cost analysis.
- [sim/truncation_check.py](sim/truncation_check.py) forces K ∈ {1, 2, 3, 6}, so that traversals are truncated on 622 levels, and asserts Lemma 2 (i) and (iii) and both sides of (★) there. It also asserts the (1,2)-TSP lower bound of Corollary 4 on odd cycles.
- [sim/lower_bound.py](sim/lower_bound.py) asserts that the instances of Theorem 2 are metrics, their MST formula, TSP ≥ mst by brute force for n ≤ 7, and both gaps.

## Lean

The library `MetricMST` in `lean/` (Lean v4.36.0-rc1, Mathlib d875a8de) checks Lemma 3, (4a) and the arithmetic of Theorems 1 and 2 and Corollaries 3 and 4.

- Lemma 3: `sep_walk` and `separated_card_le` show that if a walk visits every point of a δ-separated set S, then (|S| − 1)δ is at most the length of the walk, by the triangle inequality along the shortcut path in visiting order. `separated_card_le_div` gives |S| ≤ 1 + 2 mst/δ for a walk of length at most 2 mst.
- (4a): `exists_maximal_separated` gives an r-separated subset that is within r of every point, `sum_inv_nbhd_le` shows that the points assigned to one centre contribute at most 1 when 2r ≤ t, and `inv_degree_sum` gives Σ_p 1/(deg_t(p) + 1) ≤ 1 + 4 mst/(εt) for 0 < ε ≤ 1.
- Lemma 1: `level_integral_bounds` gives (b − a)(c(b) − 1) ≤ ∫_a^b (c − 1) ≤ (b − a)(c(a) − 1) for c nonincreasing on [a, b], which is Lemma 1 with a = t_i and b = (1 + ε)t_i.
- Normalization: `below_t0` gives (n − 1)t₀ ≤ ε mst for t₀ = εW̃/n and W̃ ≤ mst, and `levels_reach` gives t₀(1 + ε)^I ≥ Δ for I = ⌈ln(2n/ε)/ln(1 + ε)⌉ and Δ/2 ≤ W̃.
- Theorem 2: `hardDist_symm` and `hardDist_triangle` show that the instance d ∈ {1, D} is a metric for D ≥ 1. `gap_factorB_two_sided` gives n − 2 + 2B²n > B²(n − 1) for B ≥ 1 and n ≥ 2, the gap for D = 2B²n. `gap_eps` (with `floor_k` for k = ⌊1/(5ε)⌋) gives (1 + ε) mst_k < (1 − ε) mst_{k+1} for D = n², n ≥ 2 and 0 < ε ≤ 1/10. `gap_factorB` gives the one-sided gap n − 2 + 2Bn > B(n − 1).
- Corollary 3: `tsp_factor` shows that M/(1 + ε) ≤ TSP ≤ (2 + 5ε) M/(1 + ε) when |M − mst| ≤ ε mst and mst ≤ TSP ≤ 2 mst, and `steiner_factor` shows the same for M/(2(1 + ε)) and mst(S)/2 ≤ ST ≤ mst(S), both for 0 ≤ ε ≤ 1/10. This is the factor 2 + ε of Corollary 3 after replacing ε by ε/5.
- Corollary 4: `tsp12_factor` shows TSP ≤ 2n − μ̂ ≤ (1.75 + 3ε) TSP when max(n, 2n − 2μ − 1) ≤ TSP ≤ 2n − μ, μ/2 − εn ≤ μ̂ ≤ μ and εn ≥ 1.
- Assuming: a walk of length at most 2 mst through all points (an Euler tour of the doubled minimum spanning tree), as the hypotheses `hvisit` and `hwalk` of `separated_card_le_div` and `inv_degree_sum`.
- Non-vacuity:
  - `separated_instance`: on the real line the walk 0, 1 visits the 1-separated set {0, 1}, and Lemma 3 holds with equality.
  - `hardDist_instance`: the instance takes both values 1 and D = 2.
  - `gap_eps_instance`: n = 2, ε = 1/10 and k = 2 satisfy the hypotheses of `gap_eps`.
  - `factor_instance` and `tsp12_instance`: concrete values satisfy all hypotheses of Corollaries 3 and 4.
  - In `inv_degree_sum` every neighbourhood contains p, so no division by zero enters.

lean/axioms.txt lists only propext, Classical.choice and Quot.sound.

**Not formalized:** Theorems 1 and 2 and Corollaries 3 and 4 are Claims. Lean checks Lemma 3, (4a) and the arithmetic listed above. On paper only: the identity mst = ∫₀^∞ (c(t) − 1) dt, the bound c(t) ≤ 1 + mst/t, the walk of length 2 mst through all points, (4b), Lemma 2 and the sandwich (★), the sampler with its cost and error analysis, the MST weight (n − |x| − 1) + D|x| of the instances of Theorem 2, the reductions to OR and to Hamming weight, the bounds TSP ∈ [mst, 2 mst] and Steiner tree ∈ [mst(S)/2, mst(S)], and the bounds on TSP in a (1,2)-metric. The variable-time mean estimation of [4], Grover search and quantum counting [8, 9], the lower bounds of [6, 7] and the matching-size estimator of Corollary 4 are used as stated there.

## References

1. A. Czumaj, C. Sohler. Estimating the weight of metric minimum spanning trees in sublinear-time. STOC 2004.
2. B. Chazelle, R. Rubinfeld, L. Trevisan. Approximating the minimum spanning tree weight in sublinear time. SIAM Journal on Computing 34 (2005).
3. C. Dürr, M. Heiligman, P. Høyer, M. Mhalla. Quantum query complexity of some graph problems. SIAM Journal on Computing 35 (2006). arXiv:quant-ph/0401091.
4. Y. Hamoudi, F. Magniez. Quantum Chebyshev's inequality and applications. ICALP 2019. arXiv:1807.06456.
5. A. Ambainis. Quantum search with variable times. STACS 2008.
6. R. Beals, H. Buhrman, R. Cleve, M. Mosca, R. de Wolf. Quantum lower bounds by polynomials. Journal of the ACM 48 (2001).
7. A. Nayak, F. Wu. The quantum query complexity of approximating the median and related statistics. STOC 1999.
8. L. K. Grover. A fast quantum mechanical algorithm for database search. STOC 1996.
9. G. Brassard, P. Høyer, M. Mosca, A. Tapp. Quantum amplitude amplification and estimation. Contemporary Mathematics 305 (2002).
