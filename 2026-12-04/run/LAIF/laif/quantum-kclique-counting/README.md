# Quantum approximate k-clique counting in the general graph model

Written 1 Dec 2026.

Let G be a graph with n vertices, m edges and C ≥ 1 cliques on k vertices. The task is to output Ĉ with |Ĉ − C| ≤ εC. Classically this takes Θ*(n/C^{1/k} + m^{k/2}/C) queries [1], and for graphs of arboricity at most α it takes Θ*(min{nα^{k−1}/C, n/C^{1/k} + mα^{k−2}/C}) queries [2]. For triangles (k = 3) the classical bound goes back to [3], and a quantum algorithm with O*(√n/C^{1/6} + m^{3/4}/√C) queries and a nearly matching lower bound are known [5]. Here the quantum bounds are extended to every fixed k, for general graphs, for graphs of bounded arboricity and for graphs of bounded degree, together with quantum lower bounds for all three classes. For bounded arboricity, a k-clique close to uniform in total variation can be sampled at the same cost as counting. For every motif with a cycle through all its vertices, the classical algorithm is sped up quadratically in its m-term and by the exponent k/(k+1) in its n-term, and the sampling cost per copy is the square root of the classical one.

**Model.** Quantum general graph model: unitary oracles for degree queries v ↦ d_v, neighbour queries (v, i) ↦ the i-th neighbour of v (or a null symbol if i > d_v), and pair queries (u, v) ↦ [uv ∈ E]. The cost is the number of queries. The vertex set is [n] and n is known; m and C are not. An algorithm succeeds with probability at least 2/3 (Theorem 1: at least 1 − 1/log n). O*(·) hides factors polynomial in log n and 1/ε and a factor e^{O(k)}; k ≥ 3 is a constant.

## Results

| Problem | Previous best bound | Quantum bound |
|---|---|---|
| (1 ± ε)-approximate count of k-cliques, k ≥ 4, general graphs | O*(n/C^{1/k} + m^{k/2}/C) classical [1] | O*(√n/C^{1/(2k)} + m^{k/4}/√C) (Theorem 1) |
| The same, maximum degree at most Δ, k ≥ 3 | O*(√n/C^{1/6} + m^{3/4}/√C) quantum for k = 3 [5]; O*(min{nα^{k−1}/C, n/C^{1/k} + mα^{k−2}/C}) classical [2], with α ≤ Δ | O*(min{√(nΔ^{k−1}/C), √n/C^{1/(2k)} + √(mΔ^{k−2}/C)}) (Theorem 2) |
| The same, arboricity at most α, k ≥ 3 | O*(min{nα^{k−1}/C, n/C^{1/k}} + mα^{k−2}/C) classical [2] | O(min{√(nα^{k−1}/C), √n/C^{1/(2k)}} + √(mα^{k−2}/C)) · (log n/ε)^{O(k)} · k^{O(k²)} (Theorem 4); matches Theorem 3(b) up to polylog n, poly(1/ε) and k^{O(k²)} for C ≥ (α/k)^{k−2} |
| Sampling a k-clique ε-close in total variation to uniform, arboricity at most α, k ≥ 3 | O*(min{nα, max{((nα)^{k/2}/C)^{1/(k−1)}, nα^{k−1}/C}}) classical, pointwise close to uniform, for m = O(nα) [11] | O(min{√(nα^{k−1}/C), √n/C^{1/(2k)}} + √(mα^{k−2}/C)) · (log n/ε)^{O(k)} · k^{O(k²)} expected (Theorem 5); matches Theorem 3(b) in the same range as Theorem 4 |
| Approximate counting of a Hamiltonian motif F on k vertices (cycles C_k, k ≥ 4, chorded cycles) | O*(min{n/n_F^{1/k} + m^{k/2}/n_F, n + m}) classical [12] | O*(min{(n/n_F^{1/k})^{k/(k+1)} + n/√m + m^{k/4}/√n_F, n + m}) (Theorem 6); lower bound Ω̃(√(n/(k n_F^{1/k}))) (Theorem 8) |
| Lower bound, general graphs, k ≥ 4 | quantum lower bound for k = 3 only [5] | Ω̃_k(√n/C^{1/(2k)} + min{m^{k/4}/√C, √m}) (Theorem 3(a)); tight for C ≥ (√m/k)^{k−2} |
| Lower bound, arboricity at most α, or maximum degree at most 3α, k ≥ 3 | Ω(min{nα^{k−1}/(k^k C), n/(kC^{1/k})} + min{m(α/k)^{k−2}/C, m}) classical [2] | Ω̃(min{√(nα^{k−1}/(k^k C)), √(n/(kC^{1/k}))} + min{√(m(α/k)^{k−2}/C), √m}) (Theorem 3(b), (c)) |

Ω̃ hides a factor 1/log n. For general graphs and C ≥ (√m/k)^{k−2}, Theorems 1 and 3(a) give Θ̃(√n/C^{1/(2k)} + m^{k/4}/√C) up to a factor k^{Θ(k)} and poly(1/ε): a quadratic speedup over [1]. For maximum degree Δ and C ≥ (Δ/(3k))^{k−2}, Theorems 2 and 3(c) match in the same sense. For arboricity α and C ≥ (α/k)^{k−2}, Theorems 4 and 3(b) match up to polylog n, poly(1/ε) and k^{O(k²)}, and so do Theorems 5 and 3(b): a sampler that outputs some k-clique tells 0 from C cliques after binom(k, 2) pair queries that verify its output.

## Notation

Order the vertices by degree: u ≺ w iff (d_u, u) < (d_w, w). Let N⁺(w) = {x ∈ N(w) : w ≺ x} and Φ = max_w |N⁺(w)|. Let c_v be the number of k-cliques that contain v, so Σ_v c_v = kC.

**Fact 1.** Φ ≤ √(2m) and Φ ≤ Δ. If d_w ≤ √(2m) then |N⁺(w)| ≤ d_w. Otherwise every x ∈ N⁺(w) has d_x ≥ d_w > √(2m), and fewer than √(2m) vertices have such a degree.

## The chain estimator

The estimator takes a vertex v and a threshold θ > 0. Theorem 1 uses θ = √m̄ for an estimate m̄ ∈ [m/4, m], and Theorem 2 uses θ = Δ when Δ ≤ √m̄.

**Chains.** For a k-clique K ∋ v, write K ∖ {v} = {w_1 ≺ ... ≺ w_{k−1}}. An ordered tuple T = (v, w_1, ..., w_{j−1}) with j ≥ 2 is a chain if it is a clique and w_1 ≺ ... ≺ w_{j−1}. Its last vertex is ℓ(T) = w_{j−1} and its pivot is p(T) = min_≺(v, w_1). Every later vertex is ≻ w_1, so p(T) is the ≺-least vertex of T and stays the same along the chain. A vertex x is a valid extension of T if it is adjacent to all of T and ℓ(T) ≺ x. Let f(T) be the number of k-cliques K ∋ v whose chain from v has T as a prefix. Then f(T) = 1 for |T| = k, f(T) = Σ_{x valid} f(Tx), and Σ_{w ∈ N(v)} f((v, w)) = c_v. Valid extensions lie in N(p(T)) ∩ N⁺(ℓ(T)), so their number n_val(T) is at most min(d_{p(T)}, Φ), and f(T) ≤ Φ^{k−|T|}.

**Procedure F(T).** If |T| = k, return 1. Otherwise let D = max(d_{p(T)}, θ) and r = ⌈D/θ⌉. Repeat r times independently: draw i uniformly from [0, D); if i < d_{p(T)}, let x be neighbour number ⌊i⌋ + 1 of p(T), and if x is a valid extension set Y = D · F(Tx) with a fresh recursive call; otherwise Y = 0. Return the mean of the r values of Y.

**Estimator X_v.** If d_v = 0, output 0. Otherwise draw w uniformly from N(v) and output X_v = d_v · F((v, w)).

One trial costs at most k + 1 queries. Let Q(T) be the number of trials of F(T) including recursive calls, Q_v = 1 + Q((v, w)), and let N(T) and N_v be the number of complete k-cliques reached. Two facts are used throughout: D and r are the same along a chain (the pivot is fixed), and D/r ≤ θ and r/D ≤ 2/θ. Put L = max(θ, Φ), ρ = 1 + Φ/θ and M = 2 max(1, Φ/θ). For θ = √m̄: L ≤ √(2m), ρ ≤ 1 + √8 and M ≤ 2√8. For θ = Δ ≤ √m̄: L = Δ, ρ ≤ 2 and M = 2.

**Lemma 1.** E[F(T)] = f(T) and E[X_v] = c_v.

*Proof.* By induction on k − |T|. Each valid x is hit with probability 1/D, so one trial has mean Σ_{x valid} (1/D) · D · f(Tx) = f(T). Averaging keeps the mean, and E[X_v] = (1/d_v) Σ_w d_v f((v, w)) = c_v. ∎

**Lemma 2.** E[F(T)²] ≤ f(T)² + θ Σ_{x valid} E[F(Tx)²], hence E[F(T)²] ≤ (k − |T| + 1) L^{k−|T|} f(T).

*Proof.* F(T) is the mean of r independent copies of Y, so E[F²] = E[Y²]/r + (1 − 1/r) E[Y]² ≤ E[Y²]/r + f(T)². Also E[Y²] = D Σ_x E[F(Tx)²] and D/r ≤ θ. Unrolling, with Ch_i(T) the chains that extend T by i vertices, E[F(T)²] ≤ Σ_{i=0}^{k−|T|} θ^i Σ_{S ∈ Ch_i(T)} f(TS)². Each completion of T has exactly one prefix in Ch_i(T), so Σ_{S ∈ Ch_i(T)} f(TS) = f(T), and f(TS) ≤ Φ^{k−|T|−i}. Each of the k − |T| + 1 terms is therefore at most θ^i Φ^{k−|T|−i} f(T) ≤ L^{k−|T|} f(T). ∎

**Lemma 3.** E[X_v²] ≤ (k − 1) L^{k−2} d_v c_v. For θ = √m̄ this is at most (k − 1)(2m)^{(k−2)/2} d_v c_v.

*Proof.* E[X_v²] = (1/d_v) Σ_w d_v² E[F((v, w))²] ≤ (k − 1) L^{k−2} d_v Σ_w f((v, w)) by Lemma 2. ∎

**Lemma 4.** Let a_0 = b_0 = 0, a_i = 1 + ρ a_{i−1} and b_i = 2 + 2ρ b_{i−1} + a_i². Then E[Q(T)] ≤ a_{k−|T|} r and E[Q(T)²] ≤ b_{k−|T|} r², and E[Q_v²] ≤ 2 + 2 b_{k−2} E_w[r((v, w))²]. Here E_w[r²] ≤ 18 for θ = √m̄ and r = 1 for θ = Δ, and b_i ≤ (ρ + 2)^{2i}. So E[Q_v²] = e^{O(k)} for every vertex v.

*Proof.* Q(T) = Σ_{t ≤ r} Z_t with independent Z = 1 + [x valid] Q(Tx), so E[Q²] ≤ r E[Z²] + (r E[Z])². A valid x occurs with probability n_val/D, and r · n_val/D ≤ (D/θ + 1) n_val/D ≤ Φ/θ + 1 = ρ. By induction, r E[Z] ≤ r(1 + ρ a) and r E[Z²] ≤ r(2 + 2 (n_val/D) b r²) ≤ (2 + 2ρ b) r², which gives the recursions. For θ = √m̄, r((v, w)) ≤ 1 + min(d_v, d_w)/θ, and since min(d_v, d_w)² ≤ d_v d_w and Σ_{w ∈ N(v)} d_w ≤ 2m, E_w[r²] ≤ 2 + 2 Σ_{w ∈ N(v)} d_w/θ² ≤ 2 + 4m/m̄ ≤ 18. ∎

**Lemma 5.** E[N_v] ≤ (2/θ)^{k−2} c_v/d_v and E[N_v²] ≤ k M^k E[N_v].

*Proof.* μ(T) = E[N(T)] satisfies μ(T) = (r/D) Σ_{x valid} μ(Tx), so μ(T) ≤ (2/θ)^{k−|T|} f(T) ≤ M^{k−|T|}. Also E[N(T)²] ≤ (r/D) Σ_x E[N(Tx)²] + μ(T)². Unrolling as in Lemma 2 and using Σ_{S ∈ Ch_i(T)} Π(r/D) μ(TS) = μ(T) for each i gives E[N(T)²] ≤ (k − |T| + 1) · max μ · μ(T). Averaging over w ∈ N(v) gives both bounds. ∎

The proofs use only per-vertex bounds: the pivot of a chain is fixed, a high-degree pivot is handled by r repetitions with variance factor D/r ≤ θ per level, the number of valid extensions per level is at most Φ, and the cost of the repetitions is controlled by Σ_{w ∈ N(v)} min(d_v, d_w)² ≤ 2m d_v. For k = 3 the estimator is the triangle-degree estimator of [5, Prop. 6.4.8].

**Weighted variant.** Replace the leaf value 1 by w̃(K) = 1/max(1, k − h̃), where h̃ is the number of vertices of K that the heaviness test below declares heavy, run on all k vertices of K. The mean lies in [c_v/k, c_v], Lemma 2 holds unchanged because leaf values are at most 1, and the stopping time is Q_v + k N_v T_H, where T_H is the cost of one test. By Lemmas 4 and 5, E[T²] ≤ e^{O(k)} (1 + (c_v/(d_v θ^{k−2})) T_H²).

## Theorem 1

**Theorem 1.** For every fixed k ≥ 3 there is a quantum algorithm that, given n, k, ε ∈ (0, 1/2) and query access to G, outputs Ĉ with |Ĉ − C| ≤ εC using O*(√n/C^{1/(2k)} + m^{k/4}/√C) queries, with probability at least 1 − 1/log n.

*Proof.* The algorithm is the triangle counting algorithm of [5, Section 6.4, Algorithm 6.9] with the triangle-degree estimator replaced by X_v, the weighted triangle-degree estimator by the weighted variant, and the parameters below. It uses the variable-time mean estimators of [5, Chapter 5]: for a variable with coefficient of variation at most f(μ) and ℓ2-average stopping time T₂, the relative, interval and exponential estimators [5, Thm 5.4.4, Props 5.4.5, 5.4.6] cost O*(f · T₂). The steps of [5, Props 6.4.9 to 6.4.17] that use the estimators only through these two quantities carry over unchanged. The steps that depend on k are the following.

| Step of [5] | k = 3 in [5] | k-cliques |
|---|---|---|
| edge estimate m̄ (Thm 6.3.2) | O*(√n/m^{1/4}) | unchanged; at most 2^{1/4} √n/C^{1/(2k)} because C ≤ (2m)^{k/2}/k! |
| search for the count estimate (Alg. 6.9) | t̄ = n³, n³/2, ...; stop when t̃ ≥ 3t̄ | C̄ = n^k, n^k/2, ...; stop when Ĉ ≥ 3k C̄; ends with C̄ ∈ [C/(12k), C] |
| heaviness threshold τ⁻ | in [16, 32] · t̄^{2/3}/ε^{1/3} | in [c_k, 2c_k] · C̄^{1−1/k}/ε^{1/k}, c_k = 96ek |
| degree-heavy cut | d_v > 2^{11} m̄/(ε^{4/3} t̄^{1/3}) | d_v > γ_k m̄/(ε^{1+1/k} C̄^{1/k}), γ_k = 2^{11} k c_k |
| total weight | Σ t_v = 3t | Σ c_v = kC |
| weight of a clique | 1/max(1, 3 − h) | 1/max(1, k − h) |
| significance thresholds | εt̄/(30Kν_{i+1}), weak εt̄/(60Kν_{i+1}) | εC̄/(30kKν_{i+1}), weak εC̄/(60kKν_{i+1}) |
| anti-concentration of random thresholds (Lemmas 6.4.1, 6.4.2) | ε/30 | ε/(30k) |
| upper sandwich (Prop. 6.4.7) | Σ τ̂_v ≤ 3\|T̂₂\| + \|T̂₃\| | Σ τ̂_v ≤ k\|T̂₂\| + \|T̂₃\| |
| estimator (Prop. 6.4.8) | Var ≤ 3√m d_v t_v, E[T²] = O(1) | Lemmas 1, 3, 4 |
| weighted estimator (Prop. 6.4.13) | E[T²] ≤ O*(1 + (t_v/(d_v√m)) T_H²) | weighted variant, Lemma 5 |

Here K = O(k log⁴ n/ε) is the number of buckets. The k-specific facts are these.

(i) *Search.* When the assumptions on C̄ do not hold, the output is still at most about Σ_i ν_{i+1}|B̂_i|, which is proportional to Σ_v c_v = kC [5, Prop. 6.4.17(2)]. With the stop rule Ĉ ≥ 3kC̄ the search ends with C̄ ∈ [(1 − ε)C/(6k), C] ⊇ [C/(12k), C], after O(k log n) rounds.

(ii) *Degree-heavy vertices.* Let H₁ be the vertices above the degree cut with c_v ≤ τ. Then |H₁| ≤ 2m/cut ≤ 8 ε^{1+1/k} C^{1/k}/γ_k, and Σ_{H₁} c_v ≤ |H₁| τ⁺ ≤ 8 · 2.02 c_k εC/γ_k ≤ εC/(100k).

(iii) *All-heavy cliques.* Let H₂ be the non-significant vertices with c_v > τ. Then |H₂| ≤ kC/τ⁻ ≤ k(12k)^{1−1/k} ε^{1/k} C^{1/k}/c_k = (12k)^{−1/k} (k/(8e)) ε^{1/k} C^{1/k}. The number of k-cliques inside H₂ is at most |H₂|^k/k! ≤ εC/(8^k · 12k · √(2πk)) ≤ εC/(100k), using k! ≥ (k/e)^k √(2πk). A clique with h ≤ k − 1 vertices in H₂ and k − h significant light vertices has total weight 1 on the significant vertices, and c_v/k ≤ τ_v ≤ c_v.

(iv) *Sandwich.* A clique that meets a bad set (non weakly significant, weakly degree-heavy, weakly heavy significant, or outside every bucket) is counted by at most k vertices of the weakly significant set, each with weight at most 1. With the ε/k thresholds of the table every bad set carries at most O(ε/k) C, so the k-fold count stays O(ε) C, and Σ_{v ∈ S} τ_v lies within (1 ± O(ε)) C as in [5, Props 6.4.6, 6.4.7].

(v) *Significant buckets are large.* A significant bucket has ν_i ≤ τ = O(c_k C^{1−1/k}/ε^{1/k}) and |B_i| ≥ εC̄/(30kKν_{i+1}), so |B_i| = Ω(ε^{1+1/k} C^{1/k}/(k³ K)) and √(n/|B_i|) = O*(√n/C^{1/(2k)}).

*Costs.* Bucket test for v [5, Prop. 6.4.9]: the interval estimator on X_v with f(y) = max(1, √((k − 1)(8m̄)^{(k−2)/2} d_v/y)) (Lemma 3, 2m ≤ 8m̄, X_v rescaled to [0, 1]) and T₂ = e^{O(k)} (Lemma 4) costs O*(1 + m^{(k−2)/4} √(d_v/ν_i)). The bucket-size estimator has ℓ2-average stopping time (1/n) Σ_v O*(1 + m^{(k−2)/2} d_v/ν_i) = O*(1 + m^{k/2}/(nν_i)). The significance test for ν_i ≤ τ costs O*(√(nKν_{i+1}/(εC)) (1 + m^{k/4}/√(nν_i))) = O*(√n/C^{1/(2k)} + m^{k/4}/√C). The heaviness test answers from the degree above the cut, and otherwise costs O*(√(m^{(k−2)/2} d_v/τ)) ≤ O*(√(m^{(k−2)/2} · m/C^{1/k} · 1/C^{1−1/k})) = O*(m^{k/4}/√C). The relative estimate of τ_v for v in bucket i costs O*(√(m^{(k−2)/2} d_v/ν_i) + m^{k/4}/√C) by the weighted variant. The bucket-weight estimator has ℓ2-average stopping time O*(1 + m^{k/2}/(nν_i) + (|B_i|/n) m^{k/2}/C) and coefficient of variation O(√(n/|B_i|)), so its cost is O*(√(n/|B_i|) + m^{k/4}/√(|B_i|ν_i) + m^{k/4}/√C) = O*(√n/C^{1/(2k)} + m^{k/4}/√C) for significant buckets, which have |B_i|ν_i = Ω(εC/(kK)). Summing over the K buckets and the O(k log n) rounds of the search proves the theorem. ∎

## Theorem 2

**Theorem 2.** If an upper bound Δ on the maximum degree is given, (1 ± ε)-approximate k-clique counting takes O*(min{√(nΔ^{k−1}/C), √n/C^{1/(2k)} + √(mΔ^{k−2}/C)}) queries.

*Proof.* For the second term, run the algorithm of Theorem 1 with θ = Δ (if Δ > √m̄, Theorem 1 is at least as good). Then L = Δ, every r is 1, and each factor m^{(k−2)/2} that came from Lemma 3 becomes Δ^{k−2}: the bucket-size estimator has ℓ2-average stopping time O*(1 + mΔ^{k−2}/(nν_i)), and the heaviness test costs O*(√(Δ^{k−2} d_v/τ)) ≤ O*(√(mΔ^{k−2}/C)) below the degree cut. For the first term, draw v uniformly and i_1, ..., i_{k−1} uniformly from [Δ], and output nΔ^{k−1} if the neighbours x_j = nbr(v, i_j) exist, v ≺ x_1 ≺ ... ≺ x_{k−1}, and v, x_1, ..., x_{k−1} form a clique. Each clique is hit by exactly one outcome, so this is a scaled Bernoulli variable with mean C and E[Y²]/C² = nΔ^{k−1}/C, and amplitude estimation [8] gives O*(√(nΔ^{k−1}/C)) queries. Inside the search over C̄ the algorithm runs the cheaper of the two for the current C̄. ∎

## Theorem 3

**Theorem 3.** Let k ≥ 3. Every quantum algorithm that outputs a (1 ± 1/2)-approximation of C with probability at least 2/3 on all graphs of the class makes at least the following number of queries, up to a factor 1/log n.

(a) General graphs: Ω(√(n/(kC^{1/k})) + min{√(m(√m/k)^{k−2}/C), √m}).

(b) Arboricity at most α: Ω(min{√(nα^{k−1}/(k^k C)), √(n/(kC^{1/k}))} + min{√(m(α/k)^{k−2}/C), √m}).

(c) Maximum degree at most 3α: the bound of (b).

*Proof.* An embedding E: {0, 1}^N × {0, 1}^N → graphs is efficient if each degree, neighbour or pair query on E(x, y) can be answered by a deterministic protocol exchanging O(1) bits. A quantum algorithm with q queries on E(x, y) then gives a quantum communication protocol with O(q log n) qubits [6], [5, Prop. 6.5.3]. The promise problem INT_r^N (decide |x ∧ y| = 0 or |x ∧ y| = r) has quantum communication complexity Ω(√(N/r)) [5, Prop. 6.5.5], from [7] and the reduction of [4, Cor. 2.7]. So if E(x, y) has no k-clique when x ∧ y = 0 and at least C k-cliques when |x ∧ y| = r, every algorithm that tells 0 from C makes Ω(√(N/r)/log n) queries. Both families below are those of [2, Thm 5] with small changes.

*Family B.* A fixed graph without k-cliques that has Θ(m) edges and arboricity at most α (for example an α-regular bipartite graph), and N blocks of w vertices each; block i is a clique iff x_i y_i = 1. Every query on block i depends on (x_i, y_i) only. With w the least integer such that binom(w, k) ≥ C (so k ≤ w ≤ kC^{1/k}), N = n/w and r = 1, this gives Ω(√(n/(kC^{1/k}))), provided w ≤ α. With w = α, N = n/α and r = ⌈C/binom(α, k)⌉ it gives Ω(√(nα^{k−1}/(k^k C))). All degrees are at most α, and since nα^{k−1}/C ≤ n/C^{1/k} exactly when C ≥ α^k, the minimum in (b) is the relevant one of the two.

*Family E.* Sets A, A′, B, B′ of size m/α, and parts S_1, ..., S_{k−2} of size α/k. A ∪ B is completely joined to S = S_1 ∪ ... ∪ S_{k−2}, and the parts are pairwise completely joined. For a bit index (i, j) with i < m/α and j < α, if x_ij y_ij = 0 the graph has the edges a_i a′_{i+j} and b_{i+j} b′_i, and otherwise a_i b_{i+j} and a′_{i+j} b′_i (indices mod m/α). Slot j of the neighbour lists of a_i, b_{i+j}, a′_{i+j} and b′_i belongs to bit (i, j), all other slots are fixed, and the degrees do not depend on (x, y). Each edge a_i b_{i+j} lies in exactly (α/k)^{k−2} k-cliques and there are no others. With N = m and r = C/(α/k)^{k−2} ≤ N/2 (the degeneracy stays at most α in that range) this gives Ω(√(m(α/k)^{k−2}/C)). For C < (α/k)^{k−2} the parts shrink to C^{1/(k−2)} vertices and r = 1, which gives Ω(√m).

For (a) take α = √m in Family E and a bipartite base graph in Family B. For (b) take both families as stated. For (c), Family B already has maximum degree at most α; Family E is replaced by m/α² disjoint copies with M = α² edges each and the input split across the copies, which keeps every degree at most 3α and every intersection worth (α/k)^{k−2} k-cliques. ∎

## Theorem 4

**Theorem 4.** Let k ≥ 3 be fixed and let an upper bound α on the arboricity be given. (1 ± ε)-approximate k-clique counting takes

O( (min{√(nα^{k−1}/C), √n/C^{1/(2k)}} + √(mα^{k−2}/C)) · (log n/ε)^{O(k)} · k^{O(k²)} )

queries. For triangles this is Õ(min{√(nα²/C), √n/C^{1/6}} + √(mα/C)) · poly(1/ε).

The algorithm is a quantum form of the algorithm of [2]. We recall what it uses from [2, Section 6], with γ = ε/(16k·k!) and β = 1/(6k).
- **Thresholds.** τ^U_t = k^{4k}α^{k−t}/(β^kγ²) for 2 ≤ t ≤ k − 1, τ^U_1 = (k^{4k}/(kγ²))·min{α^{k−1}, ñ_k^{(k−1)/k}} for an estimate ñ_k of C, τ^U_k = 1, and τ^L_t = β^kτ^U_t/(4(k!)²).
- **Sociable cliques.** An ordered t-clique T is sociable if c_k(T) > τ^U_t and non-sociable if c_k(T) ≤ τ^L_t, where c_k(T) is the number of k-cliques that contain T.
- **Costly cliques.** An i-clique I is costly if d(C_j(I))/c_k(I) > 2mα^{j−1}/(γñ_k) for some j ∈ [i, k − 1]. Here d(T) is the least degree of a vertex of T, and d(C_j(I)) sums d over the j-cliques that contain I.
- **Active sets.** A set A of ordered cliques assigns each k-clique to its first ordering whose prefixes all lie in A; ω^A(T) counts the k-cliques assigned through T. The two conditions are (N1): A contains every non-sociable ordered clique that is not costly, and (N2): A contains no sociable ordered clique. By [2, Lemma 6.1, Claim 6.2], (N1) and (N2) give ω^A(V) ≥ (1 − ε/2)C when ñ_k ∈ [C/4, C], and ω^A(T) ≤ τ^U_t for every T ∈ A. Cliques that are in neither class, and costly cliques, may lie on either side, but A has to be one fixed set.

A variable-time algorithm is as in [5, Def. 5.2.1]: each branch stops at its own time t, T₂ = √E[t²] is the ℓ2-average stopping time, and s = ⌈log₂ T_max⌉ = O(log n).

**Lemma 6 (the amplified chain).** Fix A with ω^A(T) ≤ τ_t for all T ∈ A, and thresholds τ_t (τ_k = 1). At an ordered t-clique T, the sampler S_T draws u uniformly from the neighbours of the least-degree vertex of T, runs S_{(T,u)} if (T, u) is an ordered clique, and multiplies its success probability by A_T = d(T)τ_{t+1}/τ_t. At a k-clique it accepts if A assigns its clique to this ordering. Then S_v succeeds with probability ω^A(v)/τ_1. If every node pays a factor A_T in squared time, c(T)² = A_T(1 + E_u c(T, u)²), then c(T)² equals the expected number of draws W(T) = Σ_t (τ_{t+1}/τ_{|T|})·d(O_t(T)) of the same process with Poisson(A_T) draws per node, where O_t(T) is the set of ordered t-cliques that extend T. With the thresholds above, E_v W(v) = O_k(mα^{k−2}/(nτ_1γ²)), by d(C_t) ≤ 2mα^{t−1} [2, Claim 3.1].

*Proof.* Downward induction. ω^A(T) = Σ_u ω^A(T, u), and every extension (T, u) has u adjacent to the least-degree vertex of T. The recursion for c² is the one for W, and W(v) collects d(T)τ_{t+1}/τ_1 over T ∈ O_t(v), with d(O_t(v)) = t!·d(C_t(v)). ∎

**Lemma 7 (linear variable-time amplifier).** Let U be a variable-time algorithm that accepts with probability p, and let A ≥ 1, η > 0 and δ > 0 with Ap ≤ η/8 and sη ≤ 1/4. There is a variable-time algorithm U′ with:
- (a) Pr[U′ accepts] ≤ Ap for every outcome of its internal estimates;
- (b) the mean of Pr[U′ accepts] over the estimates is at least Ap(1 − sη/2 − sδ);
- (c) the accepted part of U′ is a scalar multiple of the accepted part of U, output by output;
- (d) T₂(U′)² ≤ 2τ*² + 2A(1 + sη)T₂(U)², with τ* = O(s^{3/2}·log(1/δ)·√A·T₂(U)/η).
There is no T_max term.

*Construction.* Pad the stopping times to t_i = 2^i, i ≤ s. Let A_0 be the identity and Φ_0 = 1. At stage i, B_i is U truncated at t_i after A_{i−1}, a fixed-time algorithm, and b_i is the probability that B_i has not rejected. Estimate b_i within a factor 2 with failure probability δ by amplitude estimation [8].
- If A b̃_i/Φ_{i−1} ≤ η/2, take the least odd N with Φ_{i−1}N² ≥ A and the coin c = A/(Φ_{i−1}N²) ∈ (1/9, 1]. Amplify coin ∘ B_i with (N − 1)/2 rounds towards "accepted or still running". Then stop amplifying.
- Otherwise, if b̃_i ≤ η/18, take the least odd N with N²b̃_i ≥ η/18, amplify B_i with (N − 1)/2 rounds and set Φ_i = Φ_{i−1}N².
- Otherwise set A_i = B_i and Φ_i = Φ_{i−1}.
After the capped stage i*, the branches still running continue with U, without amplification, and stop at their own times. This is the staged construction of [9] as presented in [5, Alg. 5.3], with the factor fixed in advance and the tail left variable-time.

*Proof.*
- (a) Amplitude amplification with N = 2j + 1 maps the mass b = sin²θ to sin²(Nθ) ≤ N²b and rescales the whole component "accepted or running" by one factor. The factors N² and the coin multiply to exactly A.
- (b) When every estimate is within a factor 2, every amplified stage has N²b ≤ η, and sin²(Nθ) ≥ N²θ²(1 − N²θ²/3) gives each factor up to 1 − η/2. The cap fires by stage s, since Ap ≤ η/8.
- (c) Amplification rescales the component uniformly.
- (d) The prefix time is Σ_i (t_i − t_{i−1})·Π_{l ≥ i} N_l, and Π_{l≥i} N_l ≤ 3√(A/Φ_{i−1}). After each stage the mass not yet rejected is at least η/40, and it equals Φ_{i−1}r_{i−1}(1 ± O(sη)) with r_{i−1} = Pr_U[not rejected by t_{i−1}] ≤ p + T₂²/t_{i−1}². Cauchy-Schwarz over the dyadic stages bounds the T₂ part by O(√(As/η)·T₂). The capped stage has A·Pr_U[T > t_{i*−1}] = Ω(η), so t_{i*} = O(T₂√(A/η)), and the p part is O(√(A/η)·T₂). Each estimate costs O(log(1/δ)/√η) runs of the current prefix, which gives τ*. A branch of U that stops at t > t_{i*} stops in U′ at τ* + t − t_{i*}, with mass at most A(1 + sη)·Pr_U[T = t]. ∎

Inside another algorithm the estimates are computed coherently on a fresh copy. The algorithm B_i that stage i amplifies is a state preparation from the node's classical label T and the schedule σ_{<i} of the earlier stages (their round counts and coins), both held in classical registers. The copy prepares B_i(T; σ_{<i}) from copies of these labels, with the recorded round counts and no new estimation, and runs the estimation there; equivalently, the whole schedule is computed on copies first, and then the amplifier with that schedule is applied to the main registers. So for each value σ of the schedule register, the main registers see one fixed unitary that does not act on that register, its inverse in the Grover iterate is well defined, and properties (a) to (c) hold. They hold for the mixture over σ as well. The copy runs the same circuit as the estimation counted in (d), so the cost does not change.

**Lemma 8 (saturating amplifier).** Change Lemma 7 as follows: at each stage, also estimate the accepted mass P_i within a factor 2, and if A P̃_i/Φ_{i−1} > η/16, accept with probability η/64 and stop. Then, for every p ∈ [0, 1] and with probability at least 1 − sδ over the estimates, (1 − O(sη))·min{Ap, η/64} ≤ Pr[accept] ≤ Ap, and (d) of Lemma 7 holds.

*Proof.* Saturation needs AP_i/Φ > η/32, so Ap > η/64. A run that neither saturates nor caps at stage i has A·Pr_U[T > t_i] ≥ η/8, which gives the bound on t_i used in (d). At stage s nothing is running, so the cap fires unless the run has saturated. ∎

**The chain from I.** For t < k let Z_t = 64(k − t)!τ^U_t/η, and Z_k = 1. For an ordered i-clique I, S_I is the sampler of Lemma 6 started at I, with factors A_T = d(T)Z_{t+1}/Z_t, the amplifier of Lemma 8, and acceptance at every k-clique. Let g(I) be its acceptance probability. It is a number determined by I.

**Lemma 9 (sandwich).** Let G*(I) be the number of ordered extensions of I to k-cliques whose prefixes of lengths i + 1 to k − 1 are all non-sociable. Take δ = η·n^{−3k} and sη ≤ 1/(8kc) for the constant c of Lemma 8. Then

(7/8)·min{G*(I)/Z_i, η/64} − e ≤ g(I) ≤ (k − i)!·c_k(I)/Z_i + e,

with e ≤ k·n^{−2k}·poly(n)·η = o(η/n^k). Hence a non-sociable I has g(I) ≤ (η/64)·τ^L_i/τ^U_i + e, and a sociable I has g(I) ≥ (7/8)(1 − kγ)(η/64)/(k − i)! − e. The two bounds differ by a factor of at least 3(6k)^k.

*Proof.*
- **Upper bound.** By Lemma 8, g(T) ≤ A_T·E_u g(T, u). This telescopes to the number of ordered extensions of T over Z_t.
- **Lower bound.** g(T) ≥ (1 − O(sη))·min{A_T·E_u g(T, u), η/64}. The mean only grows if the sum is restricted to non-sociable children. For a non-sociable child, G*(T, u)/Z_{t+1} ≤ (k − t − 1)!τ^U_{t+1}/Z_{t+1} = η/64, so the minimum is not attained below the root.
- **Failure events.** A failed estimate adds at most sδη/64 at one node. The telescoping multiplies it by Z_t/Z_i ≤ poly(n) and sums it over at most n^k nodes, which gives e.
- **Consequences.** [2, Lemma 6.1], applied to the set of all non-sociable ordered cliques, gives G*(I) ≥ (1 − kγ)c_k(I). The ratio of the two bounds is (7/8)(1 − kγ)τ^U_i/((k − i)!τ^L_i) with τ^U/τ^L = 4(k!)²(6k)^k. ∎

**Lemma 10 (time cap and costly cliques).**
- (a) Let W(I) = Σ_{t=i}^{k−1} (Z_{t+1}/Z_i)·d(O_t(I)). If c_k(I) ≤ τ^U_i and I is not costly, then W(I) ≤ W_max(i) := (2m/(γñ_k))·Σ_{t=i}^{k−1} τ^U_{t+1}α^{t−1} = O_k(mα^{k−2}/(γ³ñ_k)). Moreover T₂(S_I)² ≤ (4K)^k(1 + 2W(I)) with K = O(s³log²(1/δ)/η²).
- (b) Let B_i = (4K)^k(1 + 2W_max(i)), and let S^c_I be S_I stopped at τ_c = 2√(B_i/x_lo,i), where every branch still running accepts (x_lo,i is defined in Lemma 11). Its acceptance probability g_c(I) satisfies g(I) ≤ g_c(I) ≤ g(I) + T₂(S_I)²/τ_c². So g_c(I) ≤ g(I) + x_lo,i/4 for every I as in (a), and g_c(I) ≥ g(I) for every I.
- (c) Every set A that satisfies (N2) and contains all non-sociable cliques that are not costly loses, compared with A ∪ {costly cliques}, at most the k-cliques that contain a costly clique. By [2, Claim 6.2] there are at most 2^{k+1}γñ_k ≤ εñ_k/18 of them.

*Proof.*
- (a) Not costly means d(C_t(I)) ≤ c_k(I)·2mα^{t−1}/(γñ_k) ≤ τ^U_i·2mα^{t−1}/(γñ_k). Also d(O_t(I)) = (t − i)!·d(C_t(I)), and (t − i)!(k − t − 1)! ≤ (k − i)!. The bound on T₂ follows from Lemmas 6 and 8, with 1 + 2W covering nodes where A_T < 1.
- (b) Stopping moves the mass still running at τ_c to "accept". By Markov's inequality for t², that mass is at most T₂²/τ_c².
- (c) The assignment of a k-clique depends only on its own prefixes. ∎

**Lemma 11 (one fixed threshold).** Let x_lo,i = 4(η/64)·τ^L_i/τ^U_i and x_hi,i = (7/16)(1 − kγ)(η/64)/(k − i)!, and let L = min_i ln(x_hi,i/x_lo,i) ≥ ln((7/16)(1 − kγ)·k·k!·(6k)^k) ≥ 2.1e. Draw one u uniformly from [0, 1], classically and once, and set x_i = x_lo,i(x_hi,i/x_lo,i)^u. Is-Active(I) estimates g_c(I) to additive error ε′x_i by amplitude estimation on S^c_I [8], takes the median of O(k log n) runs, and returns Active if the median is at most x_i. Let A_x = {I : g_c(I) ≤ x_{|I|}} and F_x = {I : |g_c(I) − x_{|I|}| ≤ ε′x_{|I|}}. Then:
- (a) a call on I ∉ F_x returns [I ∈ A_x], except with probability n^{−4k};
- (b) A_x satisfies (N1) and (N2);
- (c) Pr_u[I ∈ F_x] ≤ ln((1 + ε′)/(1 − ε′))/L for every I;
- (d) a call takes O(√(B_i/x_lo,i)·k log n/(ε′√x_i)) = O(√(mα^{k−2}/ñ_k)·(log n/ε)^{O(k)}·k^{O(k²)}) queries, in the worst case.

*Proof.*
- (a) Accuracy of amplitude estimation, then the median.
- (b) For (N1): a non-sociable I that is not costly has g_c(I) ≤ x_lo,i/4 + e + x_lo,i/4 < x_i(1 − ε′), by Lemmas 9 and 10(b). For (N2): a sociable I has g_c(I) ≥ g(I) ≥ 2x_hi,i − e > x_i(1 + ε′), by Lemma 9 and e ≤ x_hi,i/2.
- (c) The cap τ_c does not depend on u, so g_c(I) is a number determined by I, and x_i is log-uniform on a range of log-length at least L.
- (d) The circuit S^c_I runs for τ_c steps, and amplitude estimation needs O(1/(ε′√x_i)) runs. Also B_i = O_k(polylog(n)·η^{−2k}·mα^{k−2}/(γ³ñ_k)), and x_lo,i, x_hi,i = Θ_k(η). ∎

*Proof of Theorem 4.*
- **Estimates.** An estimate m̄ ∈ [m, 4m] comes from X = n·d_v·[v ≺ w] for v uniform and w a uniform neighbour of v. Then E[X] = m and E[X²] ≤ n·Σ_{uw ∈ E} min{d_u, d_w} ≤ 2nαm [10]. Quantum mean estimation with this relative variance [5, Ch. 5] costs O*(√(nα/m)) ≤ O*(√(nα^{k−1}/C)), since C ≤ mα^{k−2} [10]. The edge estimate of Theorem 1 costs O*(√n/m^{1/4}) ≤ O*(√n/C^{1/(2k)}). A larger m̄ only weakens "costly" and enlarges B_i. The count estimate ñ_k is found by the search over guesses of [2, Section 7] and Theorem 1. A guess above C keeps (N2), so its output stays below the guess with high probability. For each guess, the median is taken over O(log log n) draws of u.
- **Active set.** Fix u and let A = A_x. By Lemma 11(b), [2, Lemma 6.1, Claim 6.2] and Lemma 10(c), ω^A(V) ≥ (1 − ε/2)C, and ω^A(T) ≤ τ^U_t for T ∈ A.
- **Main sampler.** Use the sampler of Lemma 6 with thresholds τ′_t = 8·k!·τ^U_t/η, the amplifier of Lemma 7 at every node, and a leaf test that calls Is-Active on the at most (e − 1)·k! ≤ k·k! distinct prefixes of the orderings of the clique. Every node has Ap ≤ η/8, since its subtree succeeds with probability at most k!·c_k(T)/τ′_t. A k-clique none of whose prefixes lies in F_x contributes exactly as under A. Any other k-clique contributes between 0 and k! units. A clique has at most e·k! prefixes, so by Lemma 11(c) the expected bias over u is at most e(k!)²·2.1ε′·C/L. With ε′ = ε/(100(k!)²) this is at most εC/100, and by Markov's inequality it is at most εC/10 with probability 9/10. The total error of all Is-Active calls in one run is at most n^{−k}.
- **Cost.** By Lemma 6 and Lemma 7(d) at each of the k levels, the squared ℓ2-average time is at most (4K)^k(1 + 2E_v W(v)) + (4K)^k·(k!C/(nτ′_1))·(k·k!·T_IA)², where T_IA is the cost of Lemma 11(d). Variable-time mean estimation [5, Thm 5.4.4] with success probability p = (1 ± ε/2)·C/(nτ′_1) costs Õ(√(E[t²]/p))·poly(1/ε). This gives (4K)^{k/2}·(√(nτ_1/C)·√(1 + E_v W(v)) + k^{O(k)}T_IA). The product √(nτ_1/C)·√(E_v W(v)) is O_k(√(mα^{k−2}/C)/γ) by Lemma 6. The thresholds give τ_1 = Θ_k(min{α^{k−1}, C^{(k−1)/k}}/γ²), and (4K)^{k/2} = (log n/ε)^{O(k)}. ∎

Theorem 4 matches Theorem 3(b) up to polylog n, poly(1/ε) and k^{O(k²)} when C ≥ (α/k)^{k−2}. It implies Theorem 1, since α ≤ √(2m), and it implies the second branch of Theorem 2, since α ≤ Δ.

## Theorem 5

**Theorem 5.** Let k ≥ 3 be fixed and let an upper bound α on the arboricity be given. A quantum algorithm outputs a k-clique whose distribution is ε-close in total variation to the uniform distribution on the k-cliques of G, with an expected number of queries

O((min{√(nα^{k−1}/C), √n/C^{1/(2k)}} + √(mα^{k−2}/C)) · (log n/ε)^{O(k)} · k^{O(k²)}).

With probability 1 − O(ε) over its first step, no k-clique is output with probability above (1 + O(ε))/C. Stopping after 4/ε times the expected budget, computed from the estimates of step 1, gives a worst-case bound with an extra factor O(1/ε) and total variation at most 4ε/3; running with 3ε/4 brings this back to ε.

*Proof.*
- **Step 1, estimates.** Run Theorem 4 with ε = 1/2, and take the median of O(log n) runs, so that with probability at least 1 − min{ε/10, n^{−3k}} the estimate ñ_k = Ĉ/2 lies in [C/4, C]. From ñ_k and m̄ compute the budget Q of the expected cost of the steps below; Q ≤ poly(n) since ñ_k ≥ 1. Stop with no output after Q queries or after O(s log(1/ε)) runs of step 4. This adds at most ε/5 to the total variation and n^{−3k}·poly(n) to the expected cost.
- **Step 2, a fixed active set.** Fix the threshold of Lemma 11 (u = 1/2) and take ε′ = 1/10. Let A_min be the set of ordered cliques that are neither sociable nor costly. It satisfies (N1) and (N2), so by [2, Lemma 6.1, Claim 6.2] and Lemma 10(c) at least (1 − ε/2)C of the k-cliques have an ordering whose prefixes all lie in A_min; call them sure. A prefix I ∈ A_min has g_c(I) ≤ x_lo,i/2 + e < (1 − ε′)x_i (proof of Lemma 11(b)), so it is not in F_x, and Is-Active answers Active on it except with probability n^{−4k}.
- **Step 3, the base sampler U.** Draw v uniformly and run the chain of Lemma 6 with thresholds τ′_t = 8·k!·τ^U_t/η (τ′_k = 1), the amplifier of Lemma 7 at every node, and this leaf test at an ordered k-clique o of a clique K: call Is-Active once on each distinct prefix of each ordering of K, find the first ordering whose prefixes all answered Active, and accept if it is o. The answers of one test do not depend on o, and the decision is a function of the answers, so the events "the first fully active ordering is o" are disjoint and Σ_o Pr[leaf test accepts o] ≤ 1. Write Pr[U accepts K] = w_K/(nτ′_1). The factors A_T = d(T)τ′_{t+1}/τ′_t telescope along every ordering, and Lemma 7(a) holds per schedule, so w_K ≤ 1 for every K. Every node is in the linear regime of Lemma 7: a node T that is not sociable has A_T·p_T ≤ c_k(T)/τ′_t ≤ η/(8·k!), and below a sociable node every leaf test rejects except with probability n^{−4k}. For a sure clique the leaf test finds a fully active ordering except with probability k·n^{−4k}, and Lemma 7(b) at each of the at most k nodes gives w_K ≥ 1 − ε₁ with ε₁ = O(ksη + ksδ + k·n^{−4k}) ≤ ε/8 for η = ε/(16ks).
- **Step 4, total variation.** Given acceptance, U outputs K with probability q_K = w_K/W, where W = Σ_K w_K ≤ C. So q_K ≥ (1 − ε₁)/C for every sure K, and TV(q, uniform) = Σ_K (1/C − q_K)^+ ≤ ε₁ + ε/2. Also W ≥ (1 − ε₁)(1 − ε/2)C, which gives q_K ≤ 1/W ≤ (1 + O(ε))/C.
- **Step 5, the top level.** Let p̂ = ñ_k/(nτ′_1). Then Pr[U accepts] = W/(nτ′_1) ≤ 4p̂. Apply Lemma 7 to U with η_top = 1/(4s) and A_top = 1/(128·s·p̂), so A_top·Pr[U accepts] ≤ η_top/8, and measure the stop flag of the outer algorithm after each stage. The acceptance probability is Ω(1/s), since W ≥ C/2, so O(s) runs are expected. By Lemma 7(c) the accepted part is a scalar multiple of that of U for every schedule, so the output given acceptance has the distribution q exactly. By Wald's identity the expected cost is O(s)·T₂(U′) = O(s^{7/2}·log(1/δ)·√A_top·T₂(U)), by Lemma 7(d), and √A_top·T₂(U) is the cost of the main sampler in the proof of Theorem 4 before mean estimation. With step 1 this gives the bound. The total variation is at most ε/8 + ε/2 + ε/5 < ε. ∎

The proof uses one fixed threshold and a constant ε′: the sure cliques are found for every value of u. For the lower bound, stop the sampler after three times its expected cost; on the graphs of Theorem 3(b) with C cliques it then outputs a k-clique with probability at least 2/3 − ε, which binom(k, 2) pair queries verify, and on the graphs without k-cliques it outputs none. A constant number of repetitions tells the two cases apart with probability 2/3, so Theorem 3(b) bounds the cost of Theorem 5 from below, and Theorem 5 is tight in the range C ≥ (α/k)^{k−2}.

## Hamiltonian motifs

A motif F on k ≥ 3 vertices is Hamiltonian if it has a cycle through all k vertices: cycles C_k, k-cliques, and cycles with chords are examples. A copy of F is a subgraph of G isomorphic to F, and n_F is the number of copies. Here m counts ordered edges, m̄ ∈ [m, 4m] is an estimate, and O* also hides factors k^{O(k)}. Classically, (1 ± ε)-approximate counting of a Hamiltonian F takes O*(min{n/n_F^{1/k} + m^{k/2}/n_F, n + m}) queries [12], where n + m is the cost of reading the graph.

**The samplers of [12].** Fix an integer γ ≤ √m̄. Let κ_F ≤ k! be the number of copies of F in K_k that contain a fixed Hamiltonian cycle.
- A copy is *low* if all its vertices have degree at most γ. The low sampler draws a uniform vertex and walks k − 1 steps, each choosing an index in [γ] and failing if it exceeds the degree or reaches a vertex of degree above γ. It closes the cycle with a pair query, chooses a copy of F through the cycle with probability 1/κ_F, and keeps it with a fixed probability. Every low copy is output with probability exactly 1/(nγ^{k−1}κ_F).
- A copy is *mixed* otherwise. A degree structure is built from a multiset of O*(n/γ) uniform vertices and their degrees. After that, a vertex v with d(v) > γ is drawn with probability (1 ± ε)d(v)/(2m) at unit cost. The mixed sampler covers a copy by paths. Each path starts at a vertex of degree above γ drawn from the structure, and continues through vertices of degree at most √m̄, each step taken with probability 1/(2√m̄). The paths are joined by pair queries, and a copy is kept with probability inverse to the number of its path covers. Every mixed copy is output with probability (1 ± ε)^k/B_>, where B_> = Θ_k(m̄^{k/2}κ_F).
- The combined sampler runs one of the two and outputs every copy with probability (1 ± ε)^k/B, where B = nγ^{k−1}κ_F + B_>. Each run makes O(k²) queries.

**Theorem 6.** Let F be a Hamiltonian motif on k ≥ 3 vertices. A quantum algorithm outputs a (1 ± ε)-estimate of n_F with probability at least 2/3 using an expected

O*(min{n/γ* + m^{k/4}/√n_F, n + m}) queries, where γ* = min{(n·n_F)^{1/(k+1)}, √m}.

The first term n/γ* is (n/n_F^{1/k})^{k/(k+1)} when n·n_F ≤ m^{(k+1)/2}, and n/√m otherwise. The bound is never above the classical bound of [12]. It is below it by a polynomial factor exactly when n_F ≤ m^{k/2}/n^{Ω(1)} and m^{k/2}/n_F ≤ (n + m)^{2−Ω(1)}.

*Proof.*
- **Advice.** Given m̄ and a guess n̄_F, set γ = min{(n·n̄_F)^{1/(k+1)}, √m̄}. Build the degree structure classically with O*(n/γ) queries; the construction of [12] needs only γ ≤ √m̄. The combined sampler uses a fixed number of random bits and O(k²) queries. With the structure stored classically, it runs as a unitary, and every copy is accepted with probability (1 ± ε/(6k))^k/B. Amplitude estimation [8] with O(√(B/n̄_F)/ε) iterations estimates the acceptance probability P to relative error ε/3 when n̄_F ≤ n_F, and the output is B times the estimate.
- **Cost.** The cost is O*(n/γ + √(B/n̄_F)) = O*(n/γ + √(nγ^{k−1}/n̄_F) + m̄^{k/4}/√n̄_F). At γ = (n·n̄_F)^{1/(k+1)} the first two terms are equal to (n/n̄_F^{1/k})^{k/(k+1)}. If this γ is above √m̄, then γ = √m̄ and the second term is at most the first, n/√m̄.
- **Search.** An estimate m̄ costs O*(√n/m^{1/4}) [5], which is at most n/√m. The guesses n̄_F halve from κ_F m̄^{k/2}, and the search stops at the first guess with n̂ ≥ n̄_F/2.
  - At each guess, the decision uses 20√(B/n̄_F) iterations, so the additive error is at most (π/20 + π²/400)·n̄_F/B. A guess n̄_F > 4n_F then gives n̂ < n̄_F/2, and a guess n̄_F ≤ n_F gives n̂ ≥ n̄_F/2.
  - The search therefore stops at some n̄_F ∈ [n_F/2, 4n_F], where the final estimate is taken with ε.
  - Each of the O(k log n) guesses builds its own structure and estimates with failure probability 1/(20k log n). The cost grows by a factor of at most √2 per guess, so the total is O(k) times the cost at the last guess.
- **Reading the graph.** If the cost computed from n, m̄ and n̄_F would exceed n + m̄, the algorithm reads all degrees and neighbour lists and counts exactly.
- **Comparison.** (n·n_F)^{1/(k+1)} ≥ n_F^{1/k}, since n_F ≤ n^k, and √m ≥ n_F^{1/k}, since n_F ≤ m^{k/2}. So n/γ* ≤ n/n_F^{1/k}, and the second term is the square root of the classical one. ∎

**Theorem 7.** Let F be a Hamiltonian motif on k ≥ 3 vertices. There is a preprocessing step: Theorem 6, then the classical degree structure with γ = n̄_F^{1/k}, at cost O*(n/n_F^{1/k}) classical queries plus the cost of Theorem 6. It succeeds with probability 1 − δ. After it, each further copy of F is output with an expected O*(√(n/n_F^{1/k}) + m^{k/4}/√n_F) queries. Every copy has probability in (1 ± ε)/n_F, and the samples are independent.

*Proof.* Given the structure, the combined sampler accepts every copy f with probability q_f ∈ (1 ± ε/(6k))^k/B, and in total with P ≥ n_F/(2B). Amplitude amplification with an unknown success probability [8] returns an accepted outcome after an expected O(√(B/n_F)) runs. Each amplification step multiplies the accepted part by one scalar, so the output is f with probability exactly q_f/P. With γ = n_F^{1/k}, B/n_F = O*(n/n_F^{1/k} + m^{k/2}/n_F). ∎

At the same γ this is the square root of the classical cost per sample [12]. A smaller γ trades a cheaper sample for a larger preprocessing cost n/γ, both classically and here.

**Theorem 8.** Let F be a Hamiltonian motif on k ≥ 3 vertices, and let C ≥ 1 with binom(n/2, k) ≥ C. Let w ≤ kC^{1/k} be the least integer with binom(w, k) ≥ C. Every quantum algorithm that tells n_F = 0 from n_F ≥ C with probability 2/3 makes Ω(√(n/(kC^{1/k}))/log n) queries, on graphs with Θ(M + w²) edges, where
- M ≤ n²/16 is arbitrary if F is not bipartite, and
- M ≤ ex(n/2, F), the largest number of edges of a graph on n/2 vertices without a copy of F, if F is bipartite (for C_4 this is Θ(n^{3/2})).

The same bound holds for every algorithm that outputs a copy of F with probability at least 2/3 whenever one exists.

*Proof.* Split the vertices into two halves.
- On the first half, put a fixed graph H with M edges and no copy of F: a bipartite graph if F is not bipartite, and an extremal graph without F otherwise.
- On the second half, put N = ⌊n/(2w)⌋ blocks of w vertices. Block i is K_w if x_i y_i = 1 and has no edges otherwise.
- No edges join the halves, and F is connected, so every copy of F lies in one block. For x ∧ y = 0 there is no copy, and for |x ∧ y| = 1 there are binom(w, k)·n_F(K_k) ≥ C.
- Queries on H do not depend on the input, and queries on block i depend on (x_i, y_i) only. So, as in the proof of Theorem 3, q queries give a protocol for INT_1^N with O(q log n) qubits [6], which needs Ω(√N) qubits [7].
- A sampler gives such an algorithm: its output is checked with binom(k, 2) pair queries. ∎

For F = K_k, Theorem 3(a) adds the lower bound for the m-term.

## Scope

- Theorems 1 and 3(a) match for C ≥ (√m/k)^{k−2}, up to a factor k^{Θ(k)}, polylogarithmic factors and poly(1/ε). For smaller C the bounds m^{k/4}/√C and √m differ; for triangles this range is open as well [5].
- The factor hidden in O* grows as e^{O(k)} in Theorems 1 and 2, and the lower bounds of Theorem 3 carry factors k^{−(k−2)/2} and k^{−1/2}.
- The dependence on ε is polynomial, with the exponent of the triangle algorithm [5] and extra factors ε^{−1/k} and ε^{−(1+1/k)} from the thresholds. No explicit exponent is stated.
- Theorem 4 counts queries and carries the factor (log n/ε)^{O(k)}·k^{O(k²)}: (log n/ε)^{O(k)} comes from one amplifier per level of the chain (Lemmas 7 and 8), and k^{O(k²)} from the thresholds of [2] and the width of the threshold range in Lemma 11. Its ε-exponent grows with k. The arboricity bound α is part of the input.
- Theorem 4 uses [2, Claim 3.1, Lemma 6.1, Claim 6.2] and the search over count estimates of [2, Section 7] as stated there, and the variable-time mean estimation of [5, Thm 5.4.4] as stated there, with the estimates of Lemma 7 kept in a register of the variable-time algorithm. Branches in superposition run different numbers of amplification rounds, which is counted in the variable-time model of [5, Def. 5.2.1].
- Theorem 5 gives closeness in total variation. Sampling where every k-clique is output with probability (1 ± ε)/C, the notion of [11], is not covered. Its cost bound is in expectation, and the worst-case form adds a factor O(1/ε).
- In Theorem 6 the n-term has the exponent k/(k+1) of the classical n-term (or is n/√m), while Theorem 8 gives the exponent 1/2. Theorem 7 gives the square root per sample, after a classical preprocessing of cost O*(n/n_F^{1/k}).
- A quantum lower bound for the m-term m^{k/4}/√n_F of Theorem 6 is covered for k-cliques (Theorem 3(a)); for odd cycles it is not covered. For bipartite F, Theorem 8 holds for edge counts up to ex(n/2, F).
- Theorems 6 and 7 use the samplers, the degree structure and the search of [12] (Lemmas 3.2 to 3.9 and Theorem 3.10 there) as stated. For F = K_k, Theorem 1 gives the stronger bound.
- Theorem 3 holds for ε = 1/2 and success probability 2/3, and loses a factor log n from the simulation of queries by communication.
- Theorem 1 relies on the variable-time mean estimators of [5, Chapter 5] and on the parts of the analysis of [5, Section 6.4] that use only the coefficient of variation and the ℓ2-average stopping time of the estimators.

## Checks

- [sim/estimator_moments.py](sim/estimator_moments.py) computes E[X_v], E[X_v²], E[Q_v²], E[N_v] and E[N_v²] exactly, by recursion over all chains, for every vertex of 8 graph families and k = 3, 4, 5, at θ = √m, θ = √(m/4) and θ = Δ where Δ ≤ √(m/4). It asserts Lemma 1 exactly and the bounds of Fact 1 and Lemmas 3, 4, 5. The families include a clique with many pendant leaves per vertex (pivots of high degree, r > 1), random graphs, preferential attachment, power-law cluster graphs, K_{k−2} joined with a cycle, a grid with both diagonals (with an apex for k = 5), a (k − 1)-clique whose vertices share 40 hubs, and a complete 4-partite graph with in-part edges; every row has C > 0. Largest ratios to the bounds: 0.56 (Lemma 3), 0.998 and 0.06 (Lemma 5); largest E[Q_v²] is 93. A Monte Carlo run of the sampler for k = 4 lands within 0.7 standard deviations of c_v.
- [sim/check_exhaustive.py](sim/check_exhaustive.py) is an independent implementation. On all 1023 graphs with 5 vertices it enumerates the full joint distribution of (F, Q, N) and compares it with a moment recursion; on all 32767 graphs with 6 vertices it checks Lemmas 1, 3, 4 and 5 for k = 3, 4, 5 and θ ∈ {0.5, 1, √(m/4), √m, 2√m}. Largest ratios: 0.50 (Lemma 3), 0.943 and 0.061 (Lemma 5).
- [sim/lower_bound_families.py](sim/lower_bound_families.py) builds Family E slot by slot for k = 3, 4, 5 and asserts: the k-clique count is r(α/k)^{k−2} for |x ∧ y| = r up to N/2 and 0 for disjoint inputs; neighbour lists are symmetric and duplicate-free; degrees do not depend on the input; every neighbour slot and every pair query depends on one bit index only; the degeneracy is at most α; the copy variant has maximum degree at most 3α. For Family B it asserts the clique count r binom(w, k) ≥ rC with the least admissible w, that all changes stay inside the blocks of x ∧ y, and degeneracy at most α.

- [sim/amp_linvtaa.py](sim/amp_linvtaa.py) simulates the amplifier of Lemma 7 exactly in the two-dimensional rotation picture of each stage, on 2014 random variable-time profiles with s ≤ 16 stages and η ∈ {0.01, 0.02, 0.05}. It asserts |Pr[accept]/(Ap) − 1| ≤ 2sη (largest value 0.04·sη), proportionality of the accepted part per stopping stage to 10⁻⁹, T₂(U′)² ≤ 64(A/η)·s·T₂² (largest 5.4) and a prefix time at most 8√(As/η)·T₂ (largest 2.3). With estimates off by up to a factor 2, and wild with probability 0.01, the mean of Pr[accept]/(Ap) stays within 0.025 of 1. The option `sat=True` gives the amplifier of Lemma 8.
- [sim/amp_heavy.py](sim/amp_heavy.py) runs both amplifiers on 6567 heavy-tailed profiles (running mass proportional to 4^{−i}i^{−σ}, σ ∈ {0, 0.5, 1.1, 2}), with Ap from η/64 to 4η and noisy estimates. Pr[accept] ≤ Ap holds in every run, the smallest ratio Pr[accept]/min{Ap, η/64} is 0.935, and T₂(U′)² ≤ 4.7·(A/η)·s·T₂².
- [sim/arb_moments.py](sim/arb_moments.py) computes, by exact recursion over all ordered cliques of five graph families (grid with diagonals, random Apollonian networks, cliques with hubs, random graphs of bounded degeneracy, cliques with pendant leaves) for k = 3, 4, the mean, second moment and expected number of draws of the sampler of Lemma 6 in its Poisson form, and asserts the success probability ω^A(v)/τ_1, the identity c(T)² = W(T) and the bound on E_v W(v). A Monte Carlo run checks the mean.
- [sim/arb_ia_check.py](sim/arb_ia_check.py) checks Lemma 8 on 2259 profiles with Ap over six orders of magnitude, and Lemmas 9 to 11 on six graph families (including one with costly cliques) for k = 3, 4: the upper value (k − i)!c_k(I)/Z_i exactly, the lower envelope of Lemma 9, the bound W(I) ≤ W_max(i) for every I that is not costly with c_k(I) ≤ τ^U_i, [2, Claim 6.2], and that the change of the assignment under the time cap is at most the number of k-cliques with a costly prefix. For the threshold it gives every prefix a straggler profile that uses its whole time budget (and an unbounded one for costly prefixes): with τ_c = 2√(B_i/x_lo,i) it asserts (N1), (N2) and Pr_u[I ∈ F_x] ≤ ln((1 + ε′)/(1 − ε′))/L exactly for every prefix, and that a cap depending on x would exceed this bound (by a factor of up to 159 on these profiles). The script uses thresholds scaled down from those of [2] so that all classes of cliques occur in small graphs; the separation in Lemma 9 at the real thresholds is analytic.
- [sim/arb_xdep.py](sim/arb_xdep.py) computes, for one prefix with a straggler profile inside its budget, Pr_u[I ∈ F_x] with the cap τ_c = 2√(B_i/x_lo,i) (5.0·10⁻⁶, against the bound 5.2·10⁻⁶ at k = 3, ε = 0.1) and with a cap 2√(B_i/x) that depends on the threshold (0.023), which shows why the cap is fixed.
- [sim/amp_fresh_copy.py](sim/amp_fresh_copy.py) models one amplifier stage on one qubit. With the estimation on a fresh copy, the accepted mass equals the calibrated mixture of Lemma 7. With the estimation on the main register (phase register kept, or the estimate copied and the estimation undone) it is 0.50 to 0.57, resp. 0.11 to 0.38, instead of 0.08 to 0.23, for success probabilities from 10⁻³ to 0.027.
- [sim/samp_tv.py](sim/samp_tv.py) computes the output distribution of the base sampler of Theorem 5 exactly on six graph families for k = 3, 4: one amplification per node, the leaf test with one answer per prefix, and answers with probability 1/2 at prefixes near the threshold. It asserts Σ_o Pr[leaf test accepts o] ≤ 1, w_K ≤ 1, ε₁ ≤ 3η (largest value 10⁻⁴) and the bound TV ≤ ε₁ + (number of cliques that are not sure)/C.
- [sim/samp_adv.py](sim/samp_adv.py) repeats this with a random schedule at every node (N ∈ {N₀, N₀ + 2, N₀ + 4}, coin A/N²) and answers near the threshold that say Active with probability 10⁻³, 0.999 or uniform in [0, 1]. It asserts w_K ≤ 1, the total variation bound and W ≥ (1 − ε₁)·(number of sure cliques) for every threshold. Both scripts scale the thresholds of [2] down and set sociable prefixes inactive, as (N2) gives at the real thresholds; they do not model the staged estimates of Lemma 7, the top level or the cost.
- [sim/hm_samplers.py](sim/hm_samplers.py) follows the low and mixed samplers of [12] step by step with exact fractions, with a degree structure that draws v with probability exactly d(v)/(2m̄), on 42 runs: graphs with 7 to 12 vertices, F ∈ {C_3, C_4, C_4 with a chord, K_4, C_5, C_5 with a chord}, and several γ ≤ √m̄. Every low copy has probability exactly 1/(nγ^{k−1}κ_F), every mixed copy exactly 1/(2^{2k−1}m̄^{k/2}κ_F), and nothing else is output (11 low and 724 mixed copies). The sampled structure of [12], amplitude estimation and the search are not modelled.
- [sim/hm_bounds.py](sim/hm_bounds.py) compares the exponents of the classical bound, Theorem 6 and Theorem 8 for k = 3 to 8 on a grid of m and n_F, all capped at n + m. It asserts that Theorem 6 is never above the classical bound, that it is strictly below exactly in the range stated after Theorem 6, that it is never below Theorem 8 where Theorem 8 is proved, and the identity for the first term. It also checks the copy counts of the blocks of Theorem 8, that forests and a complete bipartite graph contain no copy of the non-bipartite motifs, and the stopping rule of the search.

## Lean

The library `KCliqueCount` in `lean/` (Lean v4.36.0-rc1, Mathlib d875a8de) checks the finite inequalities behind the estimator, the threshold arithmetic of Theorem 1 and the constants of the amplifier analysis of Theorem 4.

- Repetitions: `D_div_r_le` and `r_div_D_le` give D/r ≤ θ and r/D ≤ 2/θ for D ≥ θ > 0 and r = ⌈D/θ⌉.
- Fact 1: `fact1_count` (with `card_gt_mul_le_sum`) shows that at most √(2m) vertices have degree above √(2m) when the degrees sum to 2m.
- Lemma 1: `trial_mean` gives the mean Σ_x (1/D)·D·f(Tx) = f(T) of one trial.
- Lemma 2: `mean_of_copies_le` and `second_moment_step` give E[F²] = E[Y²]/r + (1 − 1/r)E[Y]² ≤ f(T)² + θ Σ_x E[F(Tx)²]. `second_moment_unroll` and `second_moment_bound` (with `geomSum_succ` and `geomSum_le`) unroll this over any tree of chains in which f is additive over extensions and f(T) ≤ Φ^{k−|T|}, and give E[F(T)²] ≤ (k − |T| + 1) L^{k−|T|} f(T) with L = max(θ, Φ).
- Lemma 3: `lemma3_avg` gives (1/d_v) Σ_w d_v² E[F((v, w))²] ≤ B d_v c_v from the per-neighbour bound E[F((v, w))²] ≤ B f((v, w)). For θ = √m̄ with m ≤ 4m̄ and Φ ≤ √(2m), `phi_div_theta_le`, `rho_le` and `M_le` give Φ/θ ≤ √8, ρ ≤ 1 + √8 and M ≤ 2√8.
- Lemma 4: `aSeq_le` and `bSeq_le` give a_i ≤ (ρ + 1)^i and b_i ≤ (ρ + 2)^{2i}, and `Qv_const` gives 2 + 2 b_j · 18 ≤ 38 · 36^j for 0 ≤ ρ ≤ 1 + √8. `mean_r_sq_le` gives E_w[r((v, w))²] ≤ 18 from r_w ≤ 1 + min(d_v, d_w)/θ, Σ_{w ∈ N(v)} d_w ≤ 2m and m ≤ 4θ².
- Lemma 5: `mu_le_M_pow` gives (2/θ)^j f(T) ≤ M^j for f(T) ≤ Φ^j.
- Theorem 1, step (ii): `degHeavy_weight` gives |H₁| τ⁺ ≤ εC/(100k) from |H₁| ≤ 8 ε^{1+1/k} C^{1/k}/γ_k and τ⁺ ≤ 2.02 c_k C^{1−1/k}/ε^{1/k}, with γ_k = 2^{11} k c_k.
- Theorem 1, step (iii): `heavy_count` gives |H₂| ≤ kC/τ when Σ_v c_v = kC, `cliques_inside_le` bounds the k-cliques inside a vertex set H by |H|^k/k!, and `allHeavy_small` (with `pow_le_exp_mul_factorial`, k! ≥ (k/e)^k) gives |H₂|^k/k! ≤ εC/(100k) for k ≥ 2 from τ^k ε ≥ c_k^k C̄^{k−1}, c_k = 96ek, C̄ ≥ C/(12k) and |H₂| τ ≤ kC. The hypothesis on τ is the k-th power of τ⁻ ≥ c_k C̄^{1−1/k}/ε^{1/k}.
- Theorems 1 and 3(a): `lb_sq_mul` shows that the square of the lower-bound term, m(√m/k)^{k−2}/C, times k^{k−2} equals the square m^{k/2}/C of the upper-bound term, and `lb_le_sqrt_m` shows that the minimum in Theorem 3(a) is its first term for C ≥ (√m/k)^{k−2}.
- Amplifier (`KCliqueCount/Amplifier.lean`):
  - Lemma 7(a): `abs_sin_nat_mul_le`, `sin_sq_nat_mul_le`, `stages_le` and `amplifier_le` give |sin(Nθ)| ≤ N|sin θ|, and over s stages with p_{i+1} ≤ N_i²p_i and a coin of bias c ≥ 0 an output of at most Ap with A = c∏N_i².
  - Lemma 7(b) in s-stage form: `sin_sq_ge` gives sin²y ≥ y²(1 − y²/3); `sin_sq_nat_mul_ge` and `sin_sq_nat_mul_ge_eta` give sin²(Nθ) ≥ N²sin²θ(1 − η/2) for 0 ≤ θ ≤ π/2 and N²sin²θ ≤ η ≤ 1/4; `stages_ge` gives p_s ≥ (∏N_i²)(1 − sη/2)p_0.
  - Lemma 9: `tau_ratio` gives τ^U/τ^L = 4(k!)²(6k)^k, and `separation` gives (7/8)(1 − kγ)·4(k!)²(6k)^k/(k − i)! ≥ 3(6k)^k for k ≥ 3, ε ≤ 1 and γ = ε/(16k·k!).
  - Lemma 10(c): `costly_const` and `costly_weight` give 2^{k+1}·18 ≤ 16k·k! for k ≥ 3, so 2^{k+1}γñ_k ≤ εñ_k/18 (`costly_const_three`: equality at k = 3).
  - Lemma 11: `threshold_ratio` gives x_hi/x_lo ≥ (7/16)(1 − kγ)·k·k!·(6k)^k; `active_sides` gives both sides of (b) for x_lo ≤ x ≤ x_hi and ε′ ≤ 1/10, with e ≤ x_lo/4 and e ≤ x_hi/2; `fuzzy_measure_le`, `log_ratio_le` and `fuzzy_measure_le_lin` bound the measure of the thresholds u with |g − x| ≤ ε′x by ln((1 + ε′)/(1 − ε′))/L ≤ 2.1ε′/L for ε′ ≤ 1/10.
  - Theorem 4, bias: `L_ge` gives L ≥ 2.1e for k ≥ 3 and ε ≤ 1, and `bias_le` gives e(k!)²·2.1ε′·C/L ≤ εC/100 for ε′ = ε/(100(k!)²).
  - Lemmas 7 to 11 as a whole stay Claims: Lean checks these inequalities, not the amplifiers as variable-time algorithms, the chain, the time cap or Is-Active.
- Non-vacuity:
  - `unroll_instance`: a path of chains with θ = Φ = 1, f = 1 and E[F²] = |path| + 1 satisfies every hypothesis of `second_moment_unroll`, and the bound holds with equality.
  - `mean_r_sq_instance`: a vertex with one neighbour of degree 1 satisfies the hypotheses of `mean_r_sq_le`.
  - `allHeavy_instance`: k = 3, ε = C = C̄ = 1, τ = 288e and |H₂| = 3/(288e) > 0 satisfy all hypotheses of `allHeavy_small`, which then gives |H₂|³/3! ≤ εC/300.
  - `degHeavy_instance`: k = 3, c_k = 96ek, ε = C = 1, |H₁| = 8/(2^{11} · 3 · c_k) > 0 and τ⁺ = 2.02 c_k satisfy all hypotheses of `degHeavy_weight`, which then gives |H₁| τ⁺ ≤ εC/300.
  - `cliques_inside_instance`: the triangle of K_3 is counted, so the set bounded by `cliques_inside_le` is not empty.
  - `sin_strict_instance`, `sin_lower_instance`, `stages_instance`, `fuzzy_instance` and `threshold_instance` give values that satisfy every hypothesis of `sin_sq_nat_mul_le` (strictly), `sin_sq_nat_mul_ge_eta`, `stages_le`, `fuzzy_measure_le_lin` and `threshold_ratio`.

lean/axioms.txt lists only propext, Classical.choice and Quot.sound.

**Not formalized:** Theorems 1 to 8, Fact 1 and Lemmas 1 to 11 are Claims. Lean checks the inequalities listed above. On paper only: the sampler and the probabilistic content of Lemmas 1 to 5 (expectations, independence, the chain structure of the k-cliques), the bound Φ ≤ √(2m) of Fact 1, the moment bound E[N_v²] ≤ k M^k E[N_v] of Lemma 5, the weighted variant, the search, bucket and cost analysis of Theorem 1, the estimator of Theorem 2, the families B and E of Theorem 3 with their clique counts, the amplifiers of Lemmas 7 and 8, the chain from I and Lemmas 9 to 11, the estimates and cost analysis of Theorem 4, the leaf test, top level and total variation bound of Theorem 5, and Theorems 6 to 8. The variable-time mean estimators and the triangle analysis of [5], amplitude estimation [8], the simulation of [6], the communication bounds of [7] and [4], the lemmas of [2] named in Theorem 4, the clique bounds of [10] and the samplers, degree structure and search of [12] are used as stated there.

## References

1. T. Eden, D. Ron, C. Seshadhri. On approximating the number of k-cliques in sublinear time. STOC 2018. arXiv:1707.04858.
2. T. Eden, D. Ron, C. Seshadhri. Faster sublinear approximations of k-cliques for low arboricity graphs. arXiv:1811.04425.
3. T. Eden, A. Levi, D. Ron, C. Seshadhri. Approximately counting triangles in sublinear time. FOCS 2015, pages 614 to 633.
4. T. Eden, W. Rosenbaum. Lower bounds for approximating graph parameters via communication complexity. APPROX/RANDOM 2018, 11:1 to 11:18.
5. Y. Hamoudi. Quantum algorithms for the Monte Carlo method. PhD thesis, Université de Paris, 2021.
6. H. Buhrman, R. Cleve, A. Wigderson. Quantum vs. classical communication and computation. STOC 1998, pages 63 to 68.
7. A. A. Razborov. Quantum communication complexity of symmetric predicates. Izvestiya: Mathematics 67(1), 2003, pages 145 to 159.
8. G. Brassard, P. Høyer, M. Mosca, A. Tapp. Quantum amplitude amplification and estimation. Contemporary Mathematics 305 (2002).
9. A. Ambainis. Variable time amplitude amplification and a faster quantum algorithm for solving systems of linear equations. STACS 2012. arXiv:1010.4458.
10. N. Chiba, T. Nishizeki. Arboricity and subgraph listing algorithms. SIAM Journal on Computing 14(1), 1985, pages 210 to 223.
11. T. Eden, D. Ron, W. Rosenbaum. Almost optimal bounds for sublinear-time sampling of k-cliques in bounded arboricity graphs. ICALP 2022. arXiv:2012.04090.
12. T. Eden, R. Levi, D. Ron, R. Rubinfeld. Approximately counting and sampling Hamiltonian motifs in sublinear time. STOC 2025. arXiv:2503.09810.
