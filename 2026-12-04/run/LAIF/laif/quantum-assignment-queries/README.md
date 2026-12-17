# Quantum assignment in the cost matrix model

30 November 2026

## Result

The assignment problem asks for a minimum-cost perfect matching of the complete bipartite graph K_{n,n}, given an n × n matrix of integer costs c_uv. In the cost matrix model, a query (u, v) returns c_uv, and the complexity is the number of queries of a bounded-error quantum algorithm.

**Theorem 1 (bounded costs).** For integer costs in {0, 1, ..., C} with 1 ≤ C ≤ n, a quantum algorithm computes a minimum-cost perfect matching and an optimal integral dual with O(n^{3/2} √(C log(nC)) log n) queries and success probability at least 2/3.

**Theorem 2 (general costs).** For integer costs in {0, 1, ..., W} with W ≥ 2, a quantum algorithm computes a minimum-cost perfect matching and an optimal integral dual with

  O(n^{11/6} log n · log(n log W) · log W)

queries and success probability at least 2/3.

For C = 1, Theorem 1 is the bound O(n^{3/2} polylog n) for bipartite perfect matching of [1] up to logarithmic factors. Theorem 2 is below n² whenever log W = o(n^{1/6}); for larger W, reading the whole matrix with n² queries is cheaper than the bound, so the bound holds for all W.

### Before and after

| Problem, cost matrix model | Previous best bound | This folder |
|---|---|---|
| Bipartite perfect matching (costs in {0, 1}) | O(n^{3/2} log² n) [1]; Ω(n^{3/2}) [2] | |
| Assignment, integer costs in {0, ..., C} | Õ(C n^{3/2}), implied by [4] and [1] | O(n^{3/2} √(C log(nC)) log n), Theorem 1 |
| Assignment, integer costs in {0, ..., W} | O(n²) by reading the matrix; Ω(n^{3/2}), implied by [2] | O(n^{11/6} log n · log(n log W) · log W), Theorem 2 |

To our knowledge, no o(n²) quantum query bound with polylogarithmic dependence on W was known for the assignment problem. For weighted problems, the cutting plane method of [1] is stated in the two-party communication model. Quantum algorithms with running time bounds for weighted matching include O(n^{2.5} log³ n) for minimum-weight perfect bipartite matching in the matrix model [4, 3] and Õ(n m^{2/3} log W) for maximum-weight perfect matching in general graphs with m edges [8], which is Õ(n^{7/3}) for dense graphs.

## Notation

Write U and V for the two sides, d = 2n, and a = (u, v) for a pair. Dual vectors are y ∈ R^U × R^V, and the dual of the assignment problem is: maximize Σ y subject to y_u + y_v ≤ c_a for all pairs. The dual polytope has an integral optimum, and its value is the optimum OPT of the assignment problem (the constraint matrix is the incidence matrix of a bipartite graph).

## Bounded costs: the cutting plane CP(C)

The algorithm of Theorem 1 is a cutting plane method on the dual, where the knowledge gained from the queries is of two kinds:

- **Exact pairs.** A pair a whose cost has been queried; its constraint y_u + y_v ≤ c_a is a cut. Initially, every pair carries the free cut y_u + y_v ≤ C, which is valid because all costs are at most C.
- **Lower bounds.** Every other pair carries an integer l_a with l_a ≤ c_a, initially 0. A NO answer of a block search, "no pair of the block has c_a < τ_a", is permanent: c_a ≥ τ_a, and since c_a is an integer, c_a ≥ ⌈τ_a⌉. The algorithm sets l_a := ⌈τ_a⌉ (a *raise*).

The body is described in the coordinates x = B·1 − y with B = 2nC: Up(K) = {x ≥ 0 : x_u + x_v ≥ 2B − κ_a for every exact or capped pair a}, where κ_a is c_a for exact pairs and C otherwise. Phases use the log-concave measure μ ∝ exp(−λ Σ x) on Up(K), with λ_0 = 1/(2nB) doubled after each phase, until λ ≥ 4d + 1.

**A round.** Let p be the mean of μ (in y coordinates). The candidates are the non-exact pairs with μ(y_u + y_v > l_a) > 2β, where β = 0.15. For a candidate let τ_a be the value with μ(y_u + y_v > τ_a) = β. The candidates are searched in blocks of k pairs; the search "is there a pair of the block with c_a < τ_a?" costs O(√k) queries [7], with O(log n) repetitions for error at most n^{−10}.

- If a block answers NO, all its pairs are raised.
- If a pair with c_a < τ_a is found, its cost is queried, the pair becomes exact, and its cut removes mass at least β from μ. The round ends.
- If all candidates are raised without a find, the phase ends.

**Lemma 1 (raises).** Every raise increases the integer l_a by at least 1, and l_a ≤ C throughout. Hence every pair is raised at most C times, and there are at most n²C raises in the whole run.

*Proof.* On a candidate, μ(y_u + y_v > l_a) > 2β > β = μ(y_u + y_v > τ_a), so τ_a > l_a, and ⌈τ_a⌉ ≥ l_a + 1 since l_a is an integer. Every point of the body satisfies y_u + y_v ≤ C and the law of y_u + y_v is continuous, so τ_a < C and ⌈τ_a⌉ ≤ C. The NO answer gives c_a ≥ τ_a, so ⌈τ_a⌉ ≤ c_a. □

The bound of Lemma 1 holds for every search order and every state of the method. It is the reason for the integrality of the costs in both theorems.

**Lemma 2 (feasibility at a phase end).** At the end of a phase, the mean p satisfies p_u + p_v ≤ l_a ≤ c_a for every non-exact pair, and p_u + p_v ≤ c_a for every exact pair. So p is feasible for the dual.

*Proof.* Exact and capped pairs: p is the mean of a measure on the convex body. A non-exact pair is not a candidate, so μ(y_u + y_v > l_a) ≤ 2β < 1/e. If p_u + p_v > l_a, the halfspace {y_u + y_v ≥ p_u + p_v} contains the mean of the log-concave measure μ, so it has mass at least 1/e [5], and it lies inside {y_u + y_v > l_a}, a contradiction. □

**Lemma 3 (cuts).** The whole run makes O(n log(nC)) cuts.

*Proof.* Let OPT_x = 2nB − OPT be the primal optimum in x coordinates and G(λ, K) = log Z_λ(K) + λ·OPT_x + d log λ, with Z_λ(K) the integral of exp(−λ Σ x) over Up(K).
- G ≥ 0 at all times. An optimal integral dual y* can be chosen with |y*_w| ≤ B: take the potentials given by shortest-path distances in the residual graph of an optimal matching, along paths of fewer than 2n arcs of absolute weight at most C. So x* = B·1 − y* ≥ 0, and Up(K) contains the orthant x* + R^d_{≥0}, whose integral is exp(−λ OPT_x) λ^{−d}.
- G ≤ 1 at the start, since Z_{λ_0} ≤ λ_0^{−d} and λ_0 OPT_x ≤ 1.
- Every cut multiplies Z by at most 1 − β, so lowers G by at least log(1/(1 − β)).
- At a phase change from λ' to 2λ', the mean of the old phase is feasible (Lemma 2), so OPT_x ≤ E_{λ'}[Σ x] ≤ m_K + d/λ' [6], where m_K is the minimum of Σ x over Up(K). On [λ', 2λ'] the derivative of G is OPT_x + d/λ − E_λ[Σ x] ≤ OPT_x − m_K + d/λ ≤ 2d/λ', so G rises by at most 2d.

There are J = O(log(nC)) phases, so the number of cuts is at most (1 + 2dJ)/log(1/(1 − β)) = O(n log(nC)). □

**Lemma 4 (output).** After the last phase, the known values determine an optimal integral dual and a minimum-cost perfect matching, with no further queries.

*Proof.* After the last phase, p is feasible and Σ p > OPT − 1/4, because the mean of μ is within d/λ < 1/4 of the minimum over Up(K) [6], and that minimum is at most OPT_x. *Dual:* for θ ∈ [0, 1), set y'_u = ⌊p_u + θ⌋ on U and y'_v = ⌈p_v − θ⌉ on V. Every such y' is feasible, since c_a is an integer, and for uniform θ the expectation of Σ y' is Σ p. As Σ y' is an integer at most OPT, some θ among the at most 2n + 1 breakpoints gives Σ y' = OPT. *Matching:* m_K is the optimum of a covering linear program with integral data over the incidence matrix of a bipartite graph, so it is an integer, and OPT_x − 1/4 < m_K ≤ OPT_x gives m_K = OPT_x. By duality there is a matching N with Σ_{a ∈ N} (2B − κ_a) = 2nB − OPT. A matching with at most n − 1 pairs has weight at most 2B(n − 1) < 2nB − OPT, so N is perfect, κ(N) = OPT, and since κ_a ≥ c_a for all pairs, N is a minimum-cost perfect matching with κ = c on N. □

**Proof of Theorem 1.** By Lemmas 1 and 3 there are at most n²C/k full NO blocks, at most T = O(n log(nC)) blocks with a find and at most J partial blocks at phase ends. Each costs O(√k log n) queries, plus one query per found pair. With k = max(1, min(n², ⌊nC/log(nC)⌋)) the total is O(n^{3/2} √(C log(nC)) log n). There are poly(n) block searches, each wrong with probability at most n^{−10}, so a union bound gives success probability at least 2/3. Lemma 4 gives the output. □

## General costs: scaling, truncation and completion

**Scaling.** Let b = ⌈log₂(W + 1)⌉ and c^{(i)} = ⌊c / 2^{b−i}⌋ for i = 1, ..., b. Given an optimal integral dual y^{(i−1)} for c^{(i−1)} (with y^{(0)} = 0), the reduced costs r = c^{(i)} − 2y^{(i−1)} are non-negative integers, because c^{(i)} ≥ 2c^{(i−1)}, and the minimum of r over perfect matchings is at most n, because c^{(i)} ≤ 2c^{(i−1)} + 1. A query to r is one query to c.

**Truncation.** For one scale, run CP(C) on the truncated costs min(r_a, C) with C = ⌈n^{2/3} log n⌉. By Lemma 4 the result is an integral dual y', feasible for r because min(r_a, C) ≤ r_a, and a minimum-cost perfect matching N of the truncated costs. Every pair of N is either exact with r_a < C, or capped with truncated cost C. The truncated optimum is at most the optimum of r, which is at most n, so at most n/C pairs of N are capped.

**Completion (Lemma 5).** Remove the capped pairs from N. The remaining pairs are tight for y', and y' is feasible for r. Then f ≤ n/C rounds of the primal-dual shortest augmenting path method give a minimum-cost perfect matching and an optimal integral dual for r. Each round is one single-source shortest path computation in a digraph on 2n + 1 vertices with non-negative weights: the arc u → v of an unmatched pair has weight r_a − y'_u − y'_v (one query), the arc v → u of a matched pair has weight 0 (known), and a source is joined to the free vertices of U. This costs O(n^{3/2} log² n) queries in the matrix model [3]; repeating it O(log(n log W)) times and taking the most frequent distance vector makes the error at most (n log W)^{−10}.

**Proof of Theorem 2.** Repeat the searches of CP(C) O(log(n log W)) times instead of O(log n). Per scale, CP(C) costs O(n^{3/2} √(C log(nC)) log(n log W)) = O(n^{11/6} log n · log(n log W)) by the proof of Theorem 1, and the completion costs O((n/C) · n^{3/2} log² n · log(n log W)) = O(n^{11/6} log n · log(n log W)). Over the b scales the total is O(n^{11/6} log n · log(n log W) · log W). The optimal dual of the last scale is optimal for c. All searches together are poly(n) · log W, each wrong with probability at most (n log W)^{−10}, so the union bound gives success probability at least 2/3. □

## Facts used

- [5] For a log-concave probability measure on R^d, every halfspace that contains the mean has mass at least 1/e.
- [6] For a probability density proportional to exp(−λ ⟨g, x⟩) on a convex set in R^d, E⟨g, x⟩ ≤ min_x ⟨g, x⟩ + d/λ.
- [7] Quantum search decides whether a list of k items contains a marked item with O(√k) queries, and quantum minimum finding finds a smallest item with O(√k) queries.
- [3] Single-source shortest paths in a directed graph with non-negative weights, given by its weight matrix, with O(n^{3/2} log² n) quantum queries.

The method uses exact means and quantiles of μ, so the theorems bound queries, not running time.

## Scripts

- `sim/scale_check.py` checks the skeleton of Theorem 2 with asserts on 144 instances (n = 6, 13, 24, 40; random, additive and chain-shaped costs; W up to 10^6): per scale, the reduced costs are non-negative with optimum at most n, the θ-rounding of a near-optimal fractional dual is feasible for every θ and reaches the optimum, at most n/C pairs of the truncated optimum are capped, and the completion needs exactly that many augmentations and ends at the optimum. Here the output of CP(C) is replaced by an exact optimum. Output: `sim/out_scale_check.txt`.
- `sim/pipeline_check.py` runs the whole pipeline for n = 2, 3, 4 and W = 1, 7, 100, with the measure μ sampled by hit-and-run, on three cost families and two candidate orders. It asserts Lemma 1 (every raise lands in [l_a + 1, C]), the cut bound of Lemma 3, the output of Lemma 4 and the completion. Means and quantiles are Monte Carlo estimates here. Output: `sim/out_pipeline_check.txt`.

## Lean

The folder `lean/` holds the library `AssignQ` (Lean 4, Mathlib revision d875a8de). `axioms.txt` lists only the standard axioms for every theorem.

- `AssignQ/Basic.lean`:
  - `raise_step` and `raises_le`: Lemma 1, a raise lands in [l_a + 1, C] and below c_a, so a pair is raised at most C times.
  - `round_feasible`: the θ-rounding of Lemma 4 keeps every integer constraint.
  - `scale_lower`, `scale_upper`, `reduced_nonneg` and `reduced_opt_le`: the scaling step, reduced costs are non-negative and the reduced optimum is at most n.
  - `capped_card_le`: at most n/C capped pairs.
  - `balance_cp` and `balance_completion`: both cost terms are n^{11/6} at C = n^{2/3}.
- `AssignQ/NonVacuity.lean`: the hypotheses of each lemma hold on a concrete instance and the bounds are attained (a raise from 0 to 1, a sequence with exactly C raises, a tight rounding, both scaling bounds, two capped pairs with n = 2, and the value 2048 < 64² of the balance at n = 64). `round_needs_integer` shows that the rounding fails for a non-integer bound.

## Not formalized

The log-concave measure, the cutting plane and its cut count (Lemmas 2 and 3), the linear programming step of Lemma 4, the completion (Lemma 5) and the query accounting of Theorems 1 and 2 (Claim, written proofs, checked by script). The facts [3], [5], [6] and [7] are taken from the literature.

## References

1. J. Blikstad, J. van den Brand, Y. Efron, S. Mukhopadhyay, D. Nanongkai. Nearly optimal communication and query complexity of bipartite matching. FOCS 2022, arXiv:2208.02526.
2. S. Zhang. On the power of Ambainis's lower bounds. ICALP 2004, LNCS 3142, pp. 1238–1250.
3. C. Dürr, M. Heiligman, P. Høyer, M. Mhalla. Quantum query complexity of some graph problems. SIAM J. Comput. 35(6), 2006. arXiv:quant-ph/0401091.
4. S. Dörn. Quantum algorithms for matching problems. Theory Comput. Syst. 45, 2009.
5. L. Lovász, S. Vempala. The geometry of logconcave functions and sampling algorithms. Random Structures Algorithms 30(3), 2007.
6. A. T. Kalai, S. Vempala. Simulated annealing for convex optimization. Math. Oper. Res. 31(2), 2006.
7. C. Dürr, P. Høyer. A quantum algorithm for finding the minimum. arXiv:quant-ph/9607014.
8. K. Mirsohi, S. Irani, M. T. Goodrich. A quantum scaling algorithm for maximum-weight perfect matching in general graphs. arXiv:2609.39457 (2026).

## Use of AI

Claude Opus 5.5 and Claude Fable 5.2 (Anthropic) were used to develop the algorithm and the proofs, to check them, to write the scripts and to draft the text.
