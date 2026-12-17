# Quantum approximation scheme for 0-1 Knapsack

Written 1 Dec 2026.

An instance of 0-1 Knapsack has n items with profits p_i ≥ 0 and weights w_i ≥ 0 and a capacity W; OPT is the largest profit p(S) = Σ_{i∈S} p_i of a set S with w(S) ≤ W. With the whole input in memory, a (1−ε)-approximation takes Õ(n + ε^{-2}) time [1, 2], which is optimal up to polylogarithmic factors under the (min,+)-convolution hypothesis [1]. If the items can only be read one index at a time, every classical algorithm with any constant approximation factor reads Ω(n) items (Theorem 4), and sublinear classical algorithms are known only with extra access such as profit-weighted sampling [3]. The known quantum algorithms for Knapsack solve it exactly in exponential time [4]. To our knowledge, no quantum approximation scheme with a sublinear number of queries has been stated.

**Model.** The items are given by the oracle |i⟩|0⟩ ↦ |i⟩|p_i, w_i⟩ for i ∈ [n], with L-bit rational entries, and W is known. An algorithm outputs a value V with (1−ε)OPT ≤ V ≤ OPT, with probability at least 2/3, together with an implicit solution: an explicit list of items and a threshold rule t = (b, i) such that one query to item k decides whether k belongs to the solution. Queries count at unit cost; time counts gates and classical steps, and every quantum step compares oracle outputs with classical numbers only, so no quantum memory access to stored data is used.

## Results

| Problem | Previous best bound | Quantum bound |
|---|---|---|
| (1−ε)-approximation, queries | Θ(n) classical (Theorem 4) | Õ(√n · ε^{-3/2}) (Theorem 1) |
| (1−ε)-approximation, time | Õ(n + ε^{-2}) [1, 2] | Õ(√n · ε^{-3/2} + ε^{-4}) (Theorem 1) |
| Lower bound, queries | Ω(n) classical (Theorem 4) | Ω(√n + √(n/ε)) (Theorem 4) |

The quantum time is below the classical bound whenever n ≥ ε^{-4}, and the query bound is below n whenever n ≥ ε^{-3}.

**Theorem 1.** For 0 < ε ≤ 1/4 there is a quantum algorithm that, with probability at least 2/3, outputs V with (1 − 19ε − 4ε²)·OPT ≤ V ≤ OPT, an explicit list of at most 1/ε items and a threshold rule whose union is a feasible solution of profit at least V. It makes

Q = O(√n · ε^{-3/2} · log n · (log n + log(1/ε) + log L) · log(log(nL)/ε))

queries and runs in time Q · polylog(n, L, 1/ε) + O(ε^{-4} log n). Running it with ε/20 in place of ε gives a (1−ε)-approximation within the same Õ bounds.

### Grid and notation

Let s = ⌈1/ε⌉ and σ_b = (1 + (b mod s)/s) · 2^{⌊b/s⌋} for integers b. These are dyadic rationals, σ_0 = 1, and σ_{b+1}/σ_b lies in [1 + 1/(2s), 1 + 1/s] ⊆ (1, 1+ε]. For x > 0 write β(x) = max{b : σ_b ≤ x}; then σ_{β(x)} ≤ x < σ_{β(x)+1}, and β(x) is computed exactly from the bits of x. If n ≤ ε^{-3}, the algorithm reads all items and solves the instance classically with n ≤ √n ε^{-3/2} queries; from now on n > ε^{-3}.

### Lemma 2 (prefix sums)

Let a classical predicate select a set P ⊆ [n] and let v_k ∈ [0, εU] for k ∈ P, where membership and v_k are computed from one query to item k. Amplitude estimation [5, Theorem 12] with M = ⌈8π√(εn)/η⌉ rounds on a = Σ_{k∈P} v_k/(εUn), repeated O(log 1/δ) times with the median taken, outputs Ŝ such that, with probability at least 1 − δ: if S = Σ_{k∈P} v_k ≤ 4U then |Ŝ − S| ≤ ηU, and if S > 4U then Ŝ > 3U. It makes O(√(εn)/η · log(1/δ)) queries.

*Proof.* One run returns ã with |ã − a| ≤ 2π√(a(1−a))/M + π²/M² with probability at least 8/π² [5]. For a ≤ a₀ = 4/(εn) this is at most 2π√a₀/M + π²/M² ≤ η/(2εn) + η²/(64εn) ≤ η/(εn), which is ηU after scaling. For a > a₀ the estimate is at least f(a) = a − 2π√a/M − π²/M². The function f increases for a ≥ π²/M², and π²/M² < a₀, so f(a) > f(a₀) ≥ (4 − η)/(εn) > 3/(εn). The median of O(log 1/δ) runs lies in the same interval with probability at least 1 − δ. ∎

### Lemma 3 (the k lightest members of a class)

Let C ⊆ [n] be given by a predicate on (p_i, w_i), with the distinct keys κ_i = (w_i, i), and let k ≥ 1. There is a quantum procedure that returns the min(k, |C|) members of C with the smallest keys, with probability at least 1 − δ, using O(√(nk) · (log n + log(k/δ)) · log(log n/δ)) queries, where every query is followed only by comparisons with classical numbers.

*Proof.* (i) *Threshold test.* For a classical key θ and an integer m ≥ 1, let c = |{i ∈ C : κ_i ≤ θ}|. Amplitude estimation of a = c/n with M = ⌈8π√((m+1)n)⌉ rounds answers whether c ≥ m: for c ≤ m − 1 the estimate is below (m − ½)/n, and for c ≥ m it is above (m − ½)/n, by the error bound of [5] and the monotonicity argument of Lemma 2. With O(log 1/δ') repetitions this costs O(√(mn) log 1/δ') queries.
(ii) If the test with θ = ∞ and m = k+1 says |C| ≤ k, set θ* = ∞. Otherwise keep classical keys lo < hi with c(lo) < k ≤ c(hi), starting from lo = −∞ and hi = +∞. In each round draw a uniformly random member u of C with lo < κ_u ≤ hi by amplitude amplification with an unknown number of marked items [6], which costs O(√n) expected queries and returns a uniform marked item. Test c(κ_u) ≥ k and c(κ_u) ≥ k+1. If c(κ_u) = k, set θ* = κ_u and stop; otherwise move hi or lo to κ_u. This is randomized selection on the ranks between c(lo) and c(hi), and each round shrinks the number of remaining candidates by a factor of 3/4 with probability at least 1/2. By a Chernoff bound, O(log n + log 1/δ) rounds suffice with probability 1 − δ/3.
(iii) Exactly min(k, |C|) =: m members have κ ≤ θ*. Draw uniform members with κ ≤ θ* by [6], O(√(n/m)) expected queries each. After O(m log(m/δ)) draws all m have been seen with probability 1 − δ/3 (coupon collector).
Summing (ii) and (iii) and setting δ' = δ/(3 · #tests) gives the bound. ∎

### Algorithm

0. Items with w_i > W or p_i = 0 are ignored (the oracle is wrapped so that they read as absent). Find p_max = max p_i by maximum finding [7], O(√n log 1/δ) queries. If p_max = 0, output 0. Since OPT ∈ [p_max, n·p_max], run steps 1 to 4 for every guess G = 2^g · p_max, g = 0, ..., ⌈log₂ n⌉, set η = ε, and output the result of the guess with the largest V_G among the guesses with V_G ≤ G.
1. *Large items* are those with p_i ≥ εG. Item i is in class j = β(p_i/(εG)); let k_j = ⌊1/(εσ_j)⌋ and keep the classes with k_j ≥ 1. With Lemma 3 find the k_j lightest members of every class and read their profits and weights. Their union is the candidate set Cand.
2. *Small items* are those with 0 < p_i < εG. Write d_k = p_k/w_k and b_k = β(d_k) for w_k > 0. Small items with b_k < b_lo = β(εG/W) are dropped. Let b_hi be the largest b_k (maximum finding), and give the small items with w_k = 0 the band b_hi + 1. The threshold domain T consists of the pairs (b, i) with b_lo ≤ b ≤ b_hi + 1 and 0 ≤ i ≤ n, ordered by b descending and then by i ascending. The prefix of t = (b, i) is the set of kept small items k with b_k > b, or with b_k = b and k < i. Prefixes grow along T, consecutive elements of T differ by at most one item, the first element of T has the empty prefix and the last has all kept small items, and log |T| = O(log n + log(1/ε) + log L). Write A(t) and B(t) for the profit and weight of the prefix, and τ(t) = σ_b. Every item of the prefix of t with positive weight has d_k ≥ τ(t), hence w_k ≤ p_k/τ(t) < εG/τ(t).
3. *Levels.* For ℓ = 1, ..., ⌈1/ε⌉ let P_ℓ = ℓεG and pred_ℓ(t) = [Â(t) − ηG ≥ P_ℓ], where Â(t) comes from Lemma 2 with U = G and v_k = p_k. On the first element of T pred_ℓ is false. If pred_ℓ is false on the last element, skip ℓ. Otherwise binary search on T finds t_ℓ with pred_ℓ(t_ℓ) true and pred_ℓ false on its predecessor, both as evaluated. If t_ℓ lies in band b_hi + 1, its prefix has weight 0; set R_ℓ = 0. Otherwise compute B̂(t_ℓ) by Lemma 2 with U = G/τ(t_ℓ) and v_k = w_k; skip ℓ if B̂ > 3G/τ(t_ℓ), else set R_ℓ = B̂ + ηG/τ(t_ℓ). Level 0 has P_0 = 0, R_0 = 0 and the empty prefix.
4. *Selection.* Round the candidate profits down to multiples of ε²G and compute, by dynamic programming over Cand, the least weight of a subset of Cand for each rounded profit up to G; this takes O(|Cand| · ε^{-2}) = O(ε^{-4}) steps. Let V_G be the largest p(S) + P_ℓ over the levels ℓ and the stored subsets S with w(S) ≤ W − R_ℓ, where p(S) is the true profit. The output for this guess is V_G, the list S and the rule t_ℓ.

### Proof of Theorem 1

Condition on all uses of Lemmas 2 and 3 and of maximum finding being correct. There are O(log n · (ε^{-1} log |T| + ε^{-1} log(1/ε))) of them; with δ = 1/(10 times this number) the union bound costs probability 1/10.

*Soundness, for every guess G.* (i) If pred_ℓ(t) is true then A(t) ≥ P_ℓ: for A(t) ≤ 4G, A(t) ≥ Â(t) − ηG ≥ P_ℓ, and for A(t) > 4G this holds because P_ℓ ≤ (1+ε)G. (ii) R_ℓ ≥ B(t_ℓ): this is clear for R_ℓ = 0; otherwise B̂ ≤ 3G/τ excludes B(t_ℓ) > 4G/τ by Lemma 2, so B(t_ℓ) ≤ B̂ + ηG/τ = R_ℓ. Large and small items are disjoint, so S together with the prefix of t_ℓ weighs at most w(S) + R_ℓ ≤ W and has profit at least p(S) + P_ℓ = V_G. Hence V_G ≤ OPT, and so V ≤ OPT. On a guess with V_G ≤ G, every item of S has profit at least εG and p(S) ≤ V_G ≤ G, so |S| ≤ 1/ε.

*Completeness.* Let G* be the guess with OPT ≤ G* < 2OPT. By soundness V_{G*} ≤ OPT ≤ G*, so this guess is not discarded, and it suffices to show V_{G*} ≥ (1 − 19ε − 4ε²)OPT. Write G = G*, and let O be an optimal solution with large part O_L, small part O_S, and O_low ⊆ O_S the items in dropped bands. They have density below σ_{b_lo} ≤ εG/W, so p(O_low) < εG. Let O_S' = O_S ∖ O_low.

(a) *Exchange.* Every item of O has profit at most OPT ≤ G. The class j contains m_j ≤ OPT/(εGσ_j) ≤ k_j items of O_L. Replace them by the m_j lightest members of class j, which are in Cand. Weights do not grow, and since profits within a class differ by a factor of at most σ_{j+1}/σ_j ≤ 1+ε, the new large set X has p(X) ≥ p(O_L)/(1+ε) and w(X) ≤ w(O_L). Let R* = W − w(X) ≥ w(O_S').

(b) *Greedy by bands.* Let Z be the kept small items of weight 0. The fractional greedy that takes the kept small items in the order of T with capacity R* first takes all of Z. On the other items it is the optimal fractional solution for the rounded profits σ_{b_k} w_k, and σ_{b_k} ≤ d_k < (1+ε)σ_{b_k}. So its true profit Φ satisfies Φ ≥ p(Z) + p(O_S' ∖ Z)/(1+ε) ≥ p(O_S')/(1+ε). Its integral part is the prefix of t*, the last element of T with B(t*) ≤ R*, and at most one further item is taken in part. Hence A(t*) ≥ Φ − εG. Also A(t*) ≤ OPT ≤ G, since X together with the prefix of t* is feasible.

(c) *Level.* Let c₁ = 2η + ε + 2(1+ε)η and let ℓ be the largest integer with P_ℓ ≤ A(t*) − c₁G (ℓ = 0 if there is none; ℓ ≤ 1/ε). Take ℓ ≥ 1. On the last element of T, A ≥ A(t*) ≥ P_ℓ + c₁G, so pred_ℓ is true there by Lemma 2. On the predecessor t⁻ of t_ℓ, pred_ℓ was false. A(t⁻) > 4G would give Â > 3G > P_ℓ + ηG, so A(t⁻) ≤ 4G and A(t⁻) < P_ℓ + 2ηG. Adding one small item, A(t_ℓ) < P_ℓ + 2ηG + εG ≤ A(t*) − 2(1+ε)ηG. Since prefixes are nested, the prefix of t_ℓ is a proper subset of the prefix of t*. If t_ℓ lies in band b_hi + 1, then R_ℓ = 0 ≤ R*. Otherwise every item of the prefix of t* outside the prefix of t_ℓ has band at most b(t_ℓ), so its density is below (1+ε)τ(t_ℓ); these items carry profit at least 2(1+ε)ηG, hence weight at least 2ηG/τ(t_ℓ), and B(t*) ≥ B(t_ℓ) + 2ηG/τ(t_ℓ). Moreover B(t_ℓ) ≤ A(t_ℓ)/τ(t_ℓ) < (1+3ε)G/τ(t_ℓ), so Lemma 2 gives B̂ ≤ (1+4ε)G/τ(t_ℓ) < 3G/τ(t_ℓ). The level is kept and R_ℓ ≤ B(t_ℓ) + 2ηG/τ(t_ℓ) ≤ B(t*) ≤ R*.

(d) *Value.* X is admissible for level ℓ, since w(X) ≤ W − R*. Its items have profit at least εG and p(X) ≤ G, so |X| ≤ 1/ε, and rounding loses at most ε²G per item. Hence the selection finds S with p(S) ≥ p(X) − εG and w(S) ≤ W − R_ℓ. With η = ε, c₁ = 5ε + 2ε², and

V_G ≥ p(X) − εG + P_ℓ ≥ p(O_L)/(1+ε) + A(t*) − c₁G − 2εG ≥ (p(O_L) + p(O_S) − εG)/(1+ε) − (3ε + c₁)G ≥ OPT/(1+ε) − (9ε + 2ε²)G.

With G < 2OPT this is at least (1 − ε − 18ε − 4ε²)OPT.

*Cost.* Maximum finding costs O(√n) per guess. Class j costs O(√(nk_j)) up to the logarithmic factors of Lemma 3. Since σ_j ≥ (1 + 1/(2s))^j, Σ_j √(k_j) ≤ ε^{-1/2} Σ_j (1 + 1/(2s))^{-j/2} = O(ε^{-3/2}). The small items use at most (⌈1/ε⌉)(log₂|T| + 2) applications of Lemma 2, each with O(√(εn)/η) = O(√(n/ε)) queries. Multiplying by the ⌈log₂ n⌉ + 1 guesses and the confidence factors gives Q. Every query is followed by arithmetic on L-bit numbers and comparisons with classical values, which is polylog(n, L, 1/ε) gates. The classical work is the selection, O(ε^{-4}) per guess, plus O(ε^{-2} log(1/ε)) bookkeeping in Lemma 3. ∎

### Theorem 4 (lower bounds)

(a) Let 1/n ≤ ε ≤ 1/4. Every quantum algorithm that outputs, with probability at least 2/3, a value V with (1−ε)OPT ≤ V ≤ (1+ε)OPT makes Ω(√(n/ε)) queries. This holds already for unit weights, W = n and p_i ∈ {0, 1}. For ε < 1/n the bound is Ω(n).

(b) Deciding OPT > 0, and hence every multiplicative approximation, takes Ω(√n) quantum queries and Ω(n) randomized classical queries.

*Proof.* (a) Here OPT = |x| for x_i = p_i. Let k = ⌊1/(3ε)⌋ ≥ 1. Since 2εk ≤ 2/3 < 1 − ε, we have (1−ε)(k+1) > (1+ε)k, so the output separates |x| = k from |x| = k + 1. The acceptance probability of a T-query algorithm is a polynomial of degree at most 2T in x [8]. Symmetrized, it is a univariate polynomial with values in [0, 1] at 0, 1, ..., n that changes by at least 1/3 between k and k + 1, so its degree is Ω(√((k+1)(n−k))) [9, 10]. With k ≤ n/2 this is Ω(√(nk)) = Ω(√(n/ε)). For ε < 1/n take k = ⌊n/2⌋. (b) With p_i = x_i, w_i = 1 and W = 1, OPT > 0 is the OR of x, which needs Ω(√n) quantum queries [8] and Ω(n) randomized classical queries. ∎

## Scope

- The ε-dependence is open: the queries are between Ω(√(n/ε)) and Õ(√n ε^{-3/2}).
- The query bound carries a factor log L from the binary search over density bands; for integer data of size poly(n) it is O(log n).
- The output list has at most 1/ε items because only guesses with V_G ≤ G are used. The largest V_G over all guesses is also at most OPT, with an explicit list of O(ε^{-2}) items.
- The same algorithm with p_i = w_i approximates Subset Sum within the same bounds.

## Checks

- [sim/qas_sim.py](sim/qas_sim.py) runs the algorithm classically. Lemma 3 is simulated step by step (random pivots, exact threshold tests, uniform sampling), maximum finding is exact, and every estimate of Lemma 2 returns a value allowed by the lemma, chosen at random, always high, always low, or alternating. All thresholds use the dyadic grid with exact rational comparisons. On 948 runs (ε ∈ {1/4, 1/10, 1/20, 1/50, 1/100}, instance families with uniform, correlated, equal-density, zero-weight, single-large-item, counting, small-residual, profits near εOPT, widely spread densities, and one item set filling every profit class), it asserts:
  - for every guess, a feasible witness with true profit at least V_G;
  - V ≤ OPT, with OPT computed exactly by dynamic programming;
  - V ≥ (1 − 17ε − 4ε²)OPT (exact selection, without the rounding of step 4);
  - at most 1/ε explicit items;
  - the number of estimates per guess, and that Lemma 3 returns exactly the k_j lightest members.
  The smallest observed V/OPT is 0.941 at ε = 1/100, 0.894 at ε = 1/50 and 0.745 at ε = 1/20.
- The same script checks the constants of Lemma 2 for n up to 10^9 and ε down to 10^{-3}.

**Not formalized:** Theorems 1 and 4 and Lemmas 2 and 3 are Claims.

## References

1. L. Chen, J. Lian, Y. Mao, G. Zhang. A nearly quadratic-time FPTAS for Knapsack. arXiv:2308.07821.
2. X. Mao. (1−ε)-approximation of Knapsack in nearly quadratic time. arXiv:2308.07004.
3. C. L. Canonne, Y. Li, S. W. Umboh. Local computation algorithms for Knapsack: impossibility results, and how to avoid them. arXiv:2504.01543.
4. V. Arvind, R. Schuler. The quantum query complexity of 0-1 Knapsack and associated claw problems. arXiv:quant-ph/0212048.
5. G. Brassard, P. Høyer, M. Mosca, A. Tapp. Quantum amplitude amplification and estimation. arXiv:quant-ph/0005055.
6. M. Boyer, G. Brassard, P. Høyer, A. Tapp. Tight bounds on quantum searching. Fortschritte der Physik 46 (1998). arXiv:quant-ph/9605034.
7. C. Dürr, P. Høyer. A quantum algorithm for finding the minimum. arXiv:quant-ph/9607014.
8. R. Beals, H. Buhrman, R. Cleve, M. Mosca, R. de Wolf. Quantum lower bounds by polynomials. arXiv:quant-ph/9802049.
9. R. Paturi. On the degree of polynomials that approximate symmetric Boolean functions. STOC 1992.
10. A. Nayak, F. Wu. The quantum query complexity of approximating the median and related statistics. arXiv:quant-ph/9804066.
