# Partial quantum search: the optimal saving constant

2 Dec 2026

## Setting

A database of N = Kb items is split into K blocks of b items. One item x is marked, and the task is to name the block of x with as few oracle queries as possible. Finding x itself needs about (π/4)√N queries, and naming only its block saves a multiple of √b. The best known algorithm [1, 2] uses (π/4)√N − c_\*(K)√b + o(√b) queries, where c_\*(K) = η_K − α_K with tan(2η_K/√K) = √(3K − 4)/(K − 2) and cos 2α_K = (K − 2)/(2(K − 1)): c_\* = 0.3253, 0.3370, 0.3398, 0.3418 for K = 2, 3, 4, 8, and √3/2 − π/6 = 0.3424 as K → ∞ [2, Eq. (21)]. In [1] it is shown that every algorithm with error O(N^{−1/4}) needs at least (π/4)(1 − 1/√K)√N − o(√N) queries, so the saving is at most (π/4)√b + o(√N). In the large-block limit, the algorithm of [1, 2] is optimal among algorithms built from global and local amplitude-amplification steps [3].

Here the algorithm is arbitrary: any number of workspace qubits, adaptive unitaries, intermediate measurements, and a phase, bit or controlled oracle, with a number of queries T fixed in advance. The answer must be exact (zero error) in Theorems 1 (a), 2 and 3; Theorems 1 (b), 4 and 5 also allow an error δ.

## Results

| Quantity | Previous best bound | This folder |
|---|---|---|
| Saved queries (π/4)√N − T of partial search, every K | at most (π/4)√b + o(√N) for error O(N^{−1/4}) [1] | at most c_0(K)√b + O(1) for exact algorithms and c_0(K)√b + O(√(δN)) for error δ, c_0(K) = (√K/2) arcsin(1/√K) ≤ 0.5554 (Theorem 1) |
| Saved queries of exact algorithms, every K | at most (π/4)√b + o(√N), implied by [1]; the algorithm of [1, 2] saves c_\*√b + o(√b) | **at most c_\*(K)√b + (π/4)K/√N**, for every N = Kb (Theorems 3 and 5); equivalently T ≥ √K τ_\*/arcsin(√(K/N)) |
| Saved queries with error δ → 0, every K | at most (π/4)√b + o(√N) for error O(N^{−1/4}) [1]; the algorithm of [1, 2] saves c_\*√b + o(√b) with error o(1) | **at most c_\*(K)√b + ε_K(δ)√N + (π/4)K/√N** with ε_K(δ) = O(δ^{1/4}) for K ≥ 3 and O(δ^{1/6}) for K = 2 (Theorems 4 and 5) |

So no exact algorithm saves more than the constant c_\*(K) of [1, 2], for any K and any strategy, and for algorithms whose error tends to 0 the optimal constant is exactly c_\*(K).

## Notation

Write Ψ = N^{−1/2} Σ_x |x⟩ ⊗ ψ_x for the joint state after t queries, where ψ_x is the state of the algorithm on input x. The oracle for x is O_x = 1 − 2E_x with mutually orthogonal projectors E_x (this covers phase, bit and controlled oracles with any workspace; measurements are deferred). The group S_b ≀ S_K of permutations that respect the blocks splits C^N into three isotypic parts with projectors Π_1 = J/N (the uniform vector), Π_2 = B − J/N (block-constant, sum zero) and Π_3 = 1 − B, of dimensions d_1 = 1, d_2 = K − 1, d_3 = N − K; here B averages over each block. Set p = ‖Π_1Ψ‖, s = ‖Π_2Ψ‖/√(K − 1) and r = ‖Π_3Ψ‖, so p² + (K − 1)s² + r² = 1. The algorithm need not be symmetric.

**Lemma A (one query).** A query maps Ψ to Ψ' = Ψ − 2ΠΨ with Π = Σ_x |x⟩⟨x| ⊗ E_x. Let h = ‖ΠΨ‖². Then
(a) ‖Π_jΠΨ‖² = (d_j/N) h for j = 1, 2, 3;
(b) √h ≤ g(p, s, r) := (p + (K − 1)s)/√N + √(1 − K/N) r, at Ψ and at Ψ';
(c) |p' − p| ≤ 2√(h/N) and |s' − s| ≤ 2√(h/N).
Unitaries of the algorithm act on the workspace only and leave p, s, r unchanged.

*Proof.* Since E_xE_y = 0 for x ≠ y, ΠΠ_jΠ = Σ_x (Π_j)_{xx} |x⟩⟨x| ⊗ E_x = (d_j/N)Π, which gives (a). Then h = ⟨Ψ, ΠΨ⟩ = Σ_j ⟨Π_jΨ, Π_jΠΨ⟩ ≤ Σ_j ‖Π_jΨ‖ √(d_j h/N), which is (b); since ΠΨ' = −ΠΨ, (b) holds at Ψ' too. Part (c) follows from Π_jΨ' = Π_jΨ − 2Π_jΠΨ and the triangle inequality. ∎

**Lemma B (start and end).** At the start p = 1 and s = 0. If the algorithm names the block exactly, then s = p at the end.

*Proof.* At the start all ψ_x are equal. At the end ψ_x ⊥ ψ_y for x, y in different blocks, so the Gram matrix M of the ψ_x is block diagonal. With S_k the sum of the entries of block k of M, ‖Π_1Ψ‖² = Σ_k S_k/N² and ‖(Π_1 + Π_2)Ψ‖² = K Σ_k S_k/N², so (K − 1)s² = (K − 1)p². ∎

**Theorem 1 (every N and K).** (a) Every exact partial-search algorithm makes T ≥ arccos(1/√K) / (2 arcsin(1/√N)) queries. So T ≥ (π/4)√N − c_0(K)√b − O(1) with c_0(K) = (√K/2) arcsin(1/√K): 0.5554 for K = 2, 0.5236 for K = 4, and c_0(K) → 1/2 as K → ∞. (b) An algorithm that names the block with error at most δ < 1/2 on every input makes T ≥ arccos(√(1/K + (1 − 1/K)·2√(δ(1 − δ)))) / (2 arcsin(1/√N)) queries.

*Proof.* Write p = cos w and sin θ = 1/√N. By Cauchy-Schwarz, g ≤ sin θ cos w + cos θ sin w = sin(w + θ), so by Lemma A, p' ≥ cos w − 2 sin θ sin(w + θ) = cos(w + 2θ): one query increases w by at most 2θ. At the end, Lemma B gives K p² = p² + (K − 1)s² ≤ 1, so w ≥ arccos(1/√K), starting from w = 0. For (b), a measurement that names the block of x with probability at least 1 − δ and that of y with probability at most δ bounds the fidelity, |⟨ψ_x, ψ_y⟩| ≤ 2√(δ(1 − δ)) for x, y in different blocks; splitting ‖Π_1Ψ‖² = N^{−2} Σ_{x,y} ⟨ψ_x, ψ_y⟩ into pairs in the same block (contributing at most N²/K) and the N²(1 − 1/K) pairs in different blocks gives p² ≤ 1/K + (1 − 1/K)·2√(δ(1 − δ)) < 1 at the end. ∎

For K = N this is the familiar bound for exact search of one marked item.

**Continuum problem.** Call an absolutely continuous path (p(τ), s(τ)) with 0 ≤ s ≤ p and p² + (K − 1)s² < 1 for τ > 0 admissible if |p'|, |s'| ≤ 2√(1 − p² − (K − 1)s²). Let V_K(p_0) be the least time in which an admissible path from (p_0, 0) reaches the line s = p, and V_K = V_K(1). The global search step (amplitude amplification over all items) moves along s = 0 and shows V_K ≤ arccos(p_0)/2 + V_K(p_0). The algorithm of [1, 2] corresponds to an admissible path of time τ_\* = π/4 − c_\*(K)/√K, so V_K ≤ τ_\*.

**Theorem 2 (every N = Kb).** Every exact partial-search algorithm makes T ≥ √N V_K − (√N/2)√(e + e²) queries, e = b^{−1/2}. Equivalently T ≥ (π/4)√N − c√b − (√K/2) b^{1/4} √(1 + b^{−1/2}) for every c with V_K ≥ π/4 − c/√K.

*Proof.* With r = √(1 − p² − (K − 1)s²), g is a concave function of (p, s), and with e = b^{−1/2}, g ≤ e√(1 − r²) + r ≤ √(r² + e + e²) = √(ρ² − p² − (K − 1)s²), where ρ² = 1 + e + e². Interpolate (p_t, s_t) linearly between queries, with τ = t/√N. By Lemma A (b) at both ends of a step and concavity, the interpolated path satisfies |p'|, |s'| ≤ 2√(ρ² − p² − (K − 1)s²). Dividing p and s by ρ gives an admissible path from (1/ρ, 0) that reaches s = p by time T/√N (Lemma B). So T/√N ≥ V_K(1/ρ) ≥ V_K − arccos(1/ρ)/2 ≥ V_K − √(ρ² − 1)/2. ∎

**Theorem 3 (every K ≥ 2).** V_K = τ_\*. Hence every exact partial-search algorithm makes T ≥ (π/4)√N − c_\*(K)√b − (√K/2) b^{1/4} √(1 + b^{−1/2}) queries, for every N = Kb.

*Proof.* Change coordinates to u = √((K − 1)/K)(p − s) and w = √((K − 1)/K)(p + s), and set c = (K − 2)/K, V² = 1 − c² − u² − w² + 2cuw and f = 1/V. Then V = 2√(K − 1) r/K with r² = 1 − p² − (K − 1)s², and the speed limit |p'|, |s'| ≤ 2r becomes exactly |u'| + |w'| ≤ 2√K V. So the time of a path is at least its cost ∫ f (|du| + |dw|) divided by 2√K. The domain is D = {0 ≤ u ≤ w, V > 0} (the wall u = w is s = 0), the target is u = 0, and the start (1, 0) is u = w = u_0 = √((K − 1)/K).

Two families of strategies reach the target from (u, w) ∈ D. Strategy G(w_1), for u ≤ w_1 ≤ min(w, m) with m = √(1 − c²), lowers w to w_1 and then u to 0. Strategy H(t), for 0 ≤ t ≤ min(u, m), lowers w to u, follows the wall u = w down to (t, t), and then lowers u to 0. On the wall, H is the global search step followed by the local one, as in [1, 2]. Every leg has a closed-form arcsin cost, since V² is a concave quadratic along each leg. Let W(u, w) be the least cost over both families. It is continuous on D: the parameter ranges vary continuously, except that for K > 4 the range of G shrinks to the single point m as u rises to m, and G(m) coincides with H(m). On the target W = 0.

Three elementary facts drive the proof. (i) ∂_w V² = 2(cx − w) < 0 for x ≤ w, so f(x, ·) increases on [x, ∞) and so does L(u, w) = ∫_0^u f(x, w) dx in w ≥ u. (ii) For the cost F of G(w_1), with f_u = (u − cy)/V³ and f_y = (y − cu)/V³,
F_u − f(u, w) = (1 + c) ∫_{w_1}^{w} (u − y)/V(u, y)³ dy ≤ 0 and F_u + f(u, w) = 2f(u, w_1) + (1 − c) ∫_{w_1}^{w} (u + y)/V(u, y)³ dy ≥ 0,
so |F_u| ≤ f(u, w). (iii) The same identities with w_1 = u give |E_u| ≤ f(u, w) for the cost E of H(t). Fact (ii) says that a move in w is cheaper early, which is why the optimal path starts along the wall.

From these, for every axis step from Y ∈ D to X = Y ± h e_u or Y ± h e_w in D, a strategy optimal at Y can be adapted at X (prepend the step, shorten the first leg, or keep the parameter) so that W(X) ≤ W(Y) + ∫_{[X, Y]} f. A continuous function whose upper Dini derivative along a segment is bounded in this way satisfies |W(X) − W(Y)| ≤ ∫_{[X, Y]} f on every axis segment in D. For Y, Z ∈ D one of the two corners (u_Y, w_Z), (u_Z, w_Y) lies in D, so W is locally Lipschitz, W∘γ is absolutely continuous along every admissible path γ, and (W∘γ)' ≥ −f (|u'| + |w'|) ≥ −2√K. So every admissible path from a point Y to the target takes time at least W(Y)/(2√K), and W(Y) is attained by a strategy.

It remains to evaluate W at the start. On D, W(u, w) ≥ W(u, u) = Φ(u), the least cost of the family H on the wall, and Φ is continuous, so V_K ≥ Φ(u_0)/(2√K). Write the switch point as t = u_0 sin θ and k = (K − 2)/2. Then Φ(u_0) = √K π/2 − max_θ J(θ) with J = √K θ − arcsin σ − arcsin(kσ) and σ = sin θ/√(1 + (K − 1)cos² θ). With x = cos² θ, the sign of J' is the sign of (K − 1)² x[(1 − k²) + (K²/4)x] − k²K, which increases in x on the admissible range, so J has a single maximum, at tan θ = √(3K − 4)/(K − 2) = tan(2η_K/√K). There cos(arcsin σ + arcsin kσ) = (K − 2)/(2(K − 1)) = cos 2α_K, so max J = 2(η_K − α_K) = 2c_\* and Φ(u_0)/(2√K) = π/4 − c_\*/√K = τ_\*. With V_K ≤ τ_\* this gives V_K = τ_\*, and Theorem 2 gives the bound. ∎

`sim/analytic.py` checks the closed forms, facts (ii) and (iii) at random points, and the step inequality at numerically minimized W, for several K. An independent, computer-assisted lower bound on V_K from an exact linear-programming certificate (`sim/lpcal.py`) agrees: for example V_4 ≥ 0.612969 against τ_\* = 0.615479.

**Lemma D (end condition with error).** If the algorithm names the block with average error δ over the inputs, then at the end u = √((K − 1)/K)(p − s) ≤ √δ.

*Proof.* Let φ_k be the average of ψ_x over block k and φ̄ the average of the φ_k, so p = ‖φ̄‖ and K(K − 1)s² = Σ_k ‖φ_k − φ̄‖². Let {M_i} be the final measurement, with outcome i naming block i, and put y_j = √M_i φ_j, a_i = ‖y_i‖ and ε_i = ‖z_i‖ with z_i the average of y_j over j ≠ i. Convexity gives Σ_j ‖y_j − √M_i φ̄‖² ≥ ((K − 1)/K)(a_i − ε_i)₊², and summing over i gives s ≥ ‖(a − ε)₊‖/K. Also ‖√M_i φ̄‖ ≤ (a_i + (K − 1)ε_i)/K, so p ≤ ‖a + (K − 1)ε‖/K, and p − s ≤ ‖ε‖ by the triangle inequality. Finally ε_i² ≤ (1/(K − 1)) Σ_{j≠i} ‖√M_i φ_j‖² and ‖√M_i φ_j‖² is at most the average over x in block j of the probability of outcome i, so ‖ε‖² ≤ Kδ/(K − 1). ∎

**Theorem 4 (error δ, every K ≥ 2).** Let m = 2√(K − 1)/K and suppose √δ < min(m, √((K − 1)/(3K))). Every partial-search algorithm with error at most δ on average makes
T ≥ (π/4)√N − c_\*(K)√b − ε_K(δ)√N − (√K/2) b^{1/4} √(1 + b^{−1/2})
queries, where ε_K(δ) = B(√δ)/(2√K) and
B(ũ) = min over 0 < t ≤ m − ũ of π[√((t + cũ)/(2m√(1 − ũ²))) + √(ũ/(2m√(c² + mt)))].
For K ≥ 3, ε_K(δ) = O(δ^{1/4}); for K = 2, ε_2(δ) = O(δ^{1/6}). For example ε_2 ≤ 0.32, 0.07 and ε_4 ≤ 0.13, 0.013 at δ = 10⁻⁴, 10⁻⁸. So for every error δ = δ(N) → 0 the saving is at most c_\*(K)√b + o(√b), and the algorithm of [1, 2] attains this constant.

*Proof.* Lemmas A and C do not use exactness, so the rescaled path of Theorem 2 starts on the wall at u_0/ρ > √δ and, by Lemma D, ends with u ≤ √δ. Stop it when it first reaches u = ũ = √δ, at a point Z. As in Theorem 3, its time is at least (W(start) − W(Z))/(2√K). To bound W(Z), use the strategy G(w_1) with w_1 = min(w, m − t): both legs have arcsin costs, and |arcsin a − arcsin a'| ≤ π√(|a − a'|/2) on [−1, 1]. The w-leg moves the arcsin argument by at most (t + cũ)/(m√(1 − ũ²)), since V² ≥ 0 forces w ≤ m + cũ, and the u-leg by at most ũ/(m√(c² + mt)), since 1 − w_1² ≥ c² + mt. This gives W(Z) ≤ B(ũ), uniformly up to the boundary r = 0. ∎

`sim/bounded_error.py` checks Lemma D on random instances, the arcsin inequality, W ≤ B on the line u = ũ up to r = 0, and the values of ε_K. Numerically the supremum of W on that line gives ε_K(δ) ≈ 0.7 δ^{1/4} for K = 2 and 4.

**Lemma E (smoothed weight).** For σ > 0 let f_σ = 1/(√(V² + σ²) + σ) and Φ_σ(u_0) = min over t ∈ [0, min(u_0, m)] of [2∫_t^{u_0} f_σ(y, y) dy + ∫_0^t f_σ(x, t) dx]. Every absolutely continuous path from the start to the target in the closed domain {0 ≤ s ≤ p, p² + (K − 1)s² ≤ 1} with |p'|, |s'| ≤ 2r that meets r = 0 at finitely many times at most takes time at least Φ_σ(u_0)/(2√K), and Φ(u_0) − Φ_σ(u_0) ≤ (24σ/a) ln(1 + 1/σ) with a = 2(1 − c)u_0.

*Proof.* The proof of Theorem 3 uses the weight only through f = h(V²) with h positive and decreasing, since then f_u = 2|h'|(u − cy) and f_y = 2|h'|(y − cu); so facts (i) to (iii) and the step inequality hold for f_σ. Now f_σ ≤ 1/(2σ) is bounded, so the least cost W_σ is Lipschitz on the closed domain, and on the pieces of the path between its contacts with r = 0 the argument of Theorem 3 applies; continuity of W_σ joins the pieces. Since f_σ ≤ 1/V, the time is at least the f_σ-cost divided by 2√K, which is at least W_σ(start)/(2√K) = Φ_σ(u_0)/(2√K). For the last claim, f − f_σ ≤ 2σ/(V(V + σ)); on the wall V(y, y)² ≥ a(u_0 − y), and on the local leg V² ≥ A_t·dist(x, roots) with A_t ≥ a/2, which gives the estimate. ∎

**Lemma F (one query is one exact box step).** Let X = (p, √(K − 1)s, r), sin β = √(K/N), and let e = (N^{−1/2}, ((K − 1)/N)^{1/2}, (1 − K/N)^{1/2}). One query maps X to X' such that X and X' are joined by a path with |p'|, |s'| ≤ 2r of duration exactly β/√K.

*Proof.* With h = ‖ΠΨ‖² and z_j = ⟨Π_jΨ, Π_jΠΨ⟩, the proof of Lemma A gives |z_j| ≤ X_j e_j √h, Σ_j z_j = h and X'_j² = X_j² − 4 Re z_j + 4e_j²h. Put A_j = Re z_j/(e_j√h) (and A_j = 0 if e_j = 0) and B_j = √(X_j² − A_j²). Then e·A = √h, and with the reflection Refl(A) = A − 2(e·A)e one gets (Refl A)_j² + B_j² = X'_j². The reflection in e⊥ followed by the sign change of the third coordinate is the rotation about e × e_3, a multiple of a = (√(K − 1), −1, 0)/√K, by the angle 2β. Signs do not change moduli, so X'_j = |((Rot_a(±2β) A)_j, B_j)|. Along the path A(t) = Rot_a(±2βt)A, t ∈ [0, 1], with B fixed, the moduli m_j(t) = √(A_j(t)² + B_j²) join X to X', and A' = ±2β a × A gives |m_p'| ≤ 2β|A_r|/√K ≤ 2β m_r/√K and |m_q'| ≤ 2β√((K − 1)/K) m_r, that is |p'|, |s'| ≤ 2m_r in the time unit 2β dt/(2√K). The total duration is β/√K. Along a step, A_r(t) = A_r cos ωt + (a × A)_r sin ωt with ωt ∈ [0, 2β] ⊂ [0, π], so the path meets r = 0 at most once inside a step unless p and s stay constant there. ∎

**Theorem 5 (every N = Kb, b ≥ 1).** Every exact partial-search algorithm makes
T ≥ √K τ_\*(K) / arcsin(√(K/N)) ≥ (π/4)√N − c_\*(K)√b − (π/4)K/√N
queries. With error at most δ on average and √δ < min(m, u_0), T ≥ √K (τ_\*(K) − ε_K(δ)) / arcsin(√(K/N)), with ε_K(δ) as in Theorem 4.

*Proof.* By Lemma F, the T queries give a path from the start of duration Tβ/√K that reaches s = p (Lemma B). Deleting the steps on which p and s stay constant only shortens it, and afterwards it meets r = 0 at finitely many times at most. By Lemma E, Tβ/√K ≥ Φ_σ(u_0)/(2√K) for every σ > 0, and letting σ → 0 gives Tβ/√K ≥ Φ(u_0)/(2√K) = τ_\*. The second inequality uses arcsin x ≤ x/√(1 − x²), √(1 − y) ≥ 1 − y and τ_\* ≤ π/4. With error δ, stop the path at the first point with u = √δ (Lemma D) and use W_σ ≤ W ≤ B there, as in Theorem 4. ∎

So the error term is O(K/√N), which tends to 0, and the first form of Theorem 5 is stronger than Theorems 2 to 4 for every b. For K = 4 and N = 10⁶ it gives T ≥ 615.4, so the saving (π/4)√N − T is at most 170.0 queries, while the algorithm of [1, 2] saves about c_\*√b = 169.9; the exact optimum of the symmetric program is 616. Compared with the exact optimum (`sim/comparison.py`), the bound rounded up equals the optimum in most tested cases, for example K = 2, N = 4 (bound 1.000, optimum 1) and K = 8, N = 10⁴ (66.443, optimum 67); in some small cases, such as K = 5, N = 5 and K = 4, N = 12, the optimum is one query higher.

**Numerical observation.** The optimum of the symmetric semidefinite program of exact partial search (`sim/scan.py`) gives savings constants 0.3255 (K = 2), 0.3399 (K = 4), 0.3421 (K = 8), 0.3427 (K = 32) at N up to 4·10⁶, against c_\* = 0.3253, 0.3398, 0.3418, 0.3424, so exact algorithms appear to reach the constant c_\*.

## Lean

The folder `lean/` (Lean 4 with Mathlib, only the standard axioms, see `lean/PartialSearch/axioms.txt`) checks the finite parts of the proofs. Lean v4.36.0-rc1, Mathlib as pinned in `lean/lake-manifest.json`.

- `PartialSearch/QueryStep.lean`: Lemma A and Lemma B on any complex inner product space, for a query Ψ − 2E_xΨ with mutually orthogonal projectors (`query_part_sq`, `sqrt_h_le_g`, `sqrt_h_le_g_after`, `pp_query_step`, `ss_query_step`, `start_values`, `exact_end`), invariance of p, s, r under unitaries on the workspace, and Theorem 1 (a) end to end: every exact T-query algorithm has T ≥ arccos(1/√K)/(2 arcsin(1/√N)) (`exact_search_lower_bound`). Non-vacuity: one query with N = K = 4 meets every hypothesis (`exact_search_instance`).
- `PartialSearch/AngleBound.lean`: the angle step and its telescoped form, the Cauchy-Schwarz bound on g, and the end conditions in Gram form, including p² ≤ 1/K + (1 − 1/K)ε and Theorem 1 (b) with arccos √(1/K + (1 − 1/K)·2√(δ(1 − δ))) (`error_query_bound'`).
- `PartialSearch/ExactStep.lean`: Lemma F. The reflection in e⊥ followed by the sign flip of the third coordinate is the rotation by 2β about a (`flip_refl_eq_rot`); the decomposition (Refl A)_j² + B_j² = X'_j² (`refl_component`); the speed bound |p'|, |s'| ≤ 2r along the rotation path (`box_speed`); and the query-level statement (`lemmaF`): for every query, with sin β = √(K/N), there are A and B whose moduli give X before and after a rotation by 2β about a.
- `PartialSearch/SpeedBound.lean`: Lemma C: concavity of g, g ≤ √(ρ² − p² − (K − 1)s²), the speed bound along the interpolation between two queries (`segment_speed`), and arccos(1/ρ) ≤ √(ρ² − 1).
- `PartialSearch/BoundedError.lean`: Lemma D (`lemmaD`, `lemmaD_herr`) and the arcsine inequality |arcsin a − arcsin b| ≤ π√(|a − b|/2) (`arcsin_sub_le`).
- `PartialSearch/Trajectory.lean`: the discrete trajectory of an exact T-query algorithm: X_0 = (1, 0, 0), |X_t| = 1, s = p at the end, and every step a Lemma F step (`trajectory`), with total duration T·β/√K (`boxDuration_eq_sum`).
- `PartialSearch/WallValue.lean`: the closed form of the wall strategies, ∫_t^{u_0} f(y, y) dy = (√K/2)(π/2 − arcsin(t/u_0)), its minimum at t* = √(3K − 4)/K, and the value at the start, Φ(t*)/(2√K) = π/4 − c_\*/√K, with Φ(t)/(2√K) ≥ τ_\* for every switch point (`wall_min`, `wall_value_tau`, `wall_tau_le`; K > 2).
- `PartialSearch/Bellman.lean` and `PartialSearch/Legs.lean`: the steps in w (prepending and shortening the first leg), the closed-form leg costs as integrals of f, their additivity, and leg cost ≤ length/v_0 where V ≥ v_0.
- `PartialSearch/Theorem5.lean`: Theorem 5 end to end. For every K > 2 and b ≥ 1, every exact algorithm (any workspace, any unitaries between queries) satisfies T·β/√K ≥ π/4 − c_\*/√K with sin β = √(K/N) (`theorem5`), and for K = 2 the same with τ_\* = π/(4√2) (`theorem5_two`). The proof is a discrete calibration: W(X) ≤ W(X') + 2β for every query (`step_ineq`), telescoped along the trajectory from W(start) = 2√K τ_\* to W = 0 at the end (`telescope`).
- `PartialSearch/ErrorBound.lean` and `PartialSearch/ErrorInstance.lean`: the version with error. For every K > 2 and ε > 0 there is δ_0 > 0 such that every algorithm whose error, averaged over the N inputs, is at most δ_0 satisfies T·β/√K ≥ τ_\* − ε (`theorem5_error`; K = 2: `theorem5_error_two`), using Lemma D at the end of the trajectory (`end_u_le`) and continuity of W.
- `PartialSearch/QueryIneq.lean`, `Staircase.lean`, `Segments.lean`, `Rect.lean`, `WCont.lean`, `KTwo.lean`, `Families.lean`, `Coords.lean`: the per-query inequality (`query_ineq`): a query is split into short pieces, each bounded by a staircase of two legs with closed-form costs (`stair`); the exchange inequalities between the strategy families (`rect_M3`, `wall_M4`, `detour_M5`, `detour_M6`), the leg inequalities W(u, w) ≤ W(u, w') + C_a and W(u, w) ≤ W(u', w) + C_l (`seg_La`, `seg_Ll`), W as the minimum over both strategy families with W(start) = 2√K τ_\* (`Wv_start_tau`, `Wv_start_two`), and uniform continuity of W for every K ≥ 2 (`Wv_cont`, `Wv_cont_two`).
- `PartialSearch/ValueFunction.lean`: fact (i), the partial derivatives of f and the identities for f_u ± f_y, the closed-form leg costs, and the u-steps of facts (ii) and (iii) for w_1 < m (`Fcost_step`, `Ecost_step`).
- `PartialSearch/GrkIdentity.lean`: the sign and root of the polynomial that decides the sign of J', and the identity cos(arcsin σ + arcsin kσ) = (K − 2)/(2(K − 1)) at tan θ = √(3K − 4)/(K − 2) (`grk_identity`, `grk_identity_two`).

Every main theorem has a non-vacuity lemma in its module; for Theorem 5, an exact algorithm with K = 4 and Grover search with K = 2, which attains the bound, meet every hypothesis (`theorem5_instance`, `theorem5_two_instance`, `error_instance_zero`). Not formalized: the explicit error term ε_K(δ) of Theorem 4 (the bound W ≤ B and Lemma E); the elementary inequalities that turn T·β/√K ≥ τ_\* into the forms with √N and √b in Theorems 2, 3 and 5. Lemma D is stated with abstract Kraus operators.

## Scope

- Theorems 1 to 5 have written proofs. Theorem 1 (a) and Theorem 5, for exact algorithms and with vanishing error, are machine-checked end to end, in the form T·β/√K ≥ τ_\* (section Lean); `sim/lemma_a.py` checks Lemma A on random instances with workspace, `sim/analytic.py` the facts used in Theorem 3, and `sim/bounded_error.py` those of Theorem 4.
- Theorems 2 and 3 are for exact algorithms. Theorem 4 covers error δ, with a term ε_K(δ)√N that vanishes only as δ → 0; for a fixed error such as 1/3 it gives no useful bound, and the weaker Theorem 1 (b) applies. Fractional-phase queries and query counts that depend on the input are not covered.
- A matching exact algorithm with saving c_\*√b − o(√b) is supported numerically; the algorithm of [1, 2] reaches this saving with error o(1).
- The error term of Theorem 5 is O(K/√N); Theorems 2 to 4 have the weaker error term b^{1/4}.

## Files

- `sim/lemma_a.py`: Lemma A on 300 random instances.
- `sim/bound.py`: the bounds of Theorems 1 and 2 against the exact optimum of the symmetric program and against the algorithm of [1, 2].
- `sim/bounded_error.py`: the checks of Lemma D and Theorem 4.
- `sim/comparison.py`: Lemma F on random instances and the bound of Theorem 5 against the exact optimum.
- `sim/logerr.py`: the smoothed weight of Lemma E and its loss estimate.
- `sim/analytic.py`: the closed-form leg costs, facts (ii) and (iii), and the step inequality of Theorem 3.
- `sim/lpcal.py K n [grade]`: the independent linear-programming certificate (`lpcal.py 4 400 800` takes about 20 minutes and 2 GB; `lpcal.py 2 100 200` a few seconds).
- `lean/`: the Lean library `PartialSearch` (build with `lake exe cache get`, then `lake build`).
- `sim/psym.py`, `sim/scan.py`: the symmetry-reduced semidefinite program of exact partial search and its savings constant.

## References

1. L. K. Grover, J. Radhakrishnan. Is partial quantum search of a database any easier? arXiv:quant-ph/0407122 (2004).
2. Y.-B. Jiang, X.-H. Wang, K. Zhang, V. Korepin. Asymptotic bounds on quantum partial search algorithm and its applications to parallel search. arXiv:2603.01462 (2026).
3. K. Zhang, K.-Y. Chen, X.-H. Wang, V. Korepin. Asymptotic optimality of Grover-Radhakrishnan-Korepin algorithm. arXiv:2604.15886 (2026).

## Use of AI

The programs, the certificates, the proofs and this text were developed with Claude Opus 5.5.
