# Exact minimum cut with adjacency array queries, by the edge connectivity

Written 1 Dec 2026.

**Setting.** G is a simple undirected graph with n vertices, m edges and minimum degree δ ≥ 1, given in the adjacency array model: a query returns the degree of a vertex, or the j-th entry of the neighbour list of a vertex, in an arbitrary fixed order. Only queries are counted, not time. Write λ for the edge connectivity of G (the least number of edges across a nonempty proper vertex set, so λ ≤ δ), and λ_st for the least number of edges whose removal separates two given vertices s and t.

| | Problem | Previous best bound | This folder | Status |
|---|---|---|---|---|
| Thm 1 | λ and a minimum cut, simple graphs | Õ(√(mn)) [2]; O(n(λ+1)^{3/2} log n) [6]; lower bounds Ω(n) [1], and Ω(n^{3/2}) on dense graphs with λ = Θ(n) [3] | Õ(n + √(mn(λ+1)/δ)) queries, with no knowledge of λ | Claim; checked by script |
| Thm 2 | λ_st and a minimum s-t cut, when λ_st ≤ δ/16 | Õ(n + min{m, n^{3/2}}) [3]; Õ(n + √(mn(λ_st+1))) [6] | Õ(n + √(mn(λ_st+1)/δ)) queries | Claim; checked by script |
| Thm 3 | lower bound for graphs with λ ≤ Λ | Ω(n) [1]; Ω(n^{3/2}) at Λ = Θ(n) [3] | Ω(n√(Λ+1)) on graphs with δ ≥ n/5 − 1, for every Λ ≤ n/10 | Claim; checked by script; cut values of the core in Lean |
| Cor 4 | graphs with m = O(nδ), in particular graphs with δ = Ω(n) | as above | Θ̃(n√(Λ+1)) in the worst case over graphs with λ ≤ Λ, for each Λ ≤ n/10 | Claim |
| Thm 5 | minimum multicut C for any set of demand pairs, when C ≤ δ/16 | Õ(n + min{m, n^{3/2}√k}) for k demands [3] | Õ(n + √(mn(C+1)/δ)) queries, independent of k | Claim; checked by script; certificate step in Lean |

Up to logarithmic factors, Theorem 1 uses fewer queries than [2] by a factor of √(δ/(λ+1)), and fewer than the O(n(λ+1)^{3/2} log n) of [6] unless m > nδ(λ+1)². On graphs with δ = Ω(n), the bound Θ̃(n^{3/2}) of [3] is the case Λ = Θ(n) of Corollary 4.

## 1. Random 2-out contraction

Every vertex v reads two entries of its neighbour list at independent uniformly random positions. The 2n sampled edges form a graph on V, and P = {C_1, …, C_t} is the partition of V into its connected components (the *parts*). This takes 2n queries after the degrees. The following is shown in [4, Theorem 2.4].

**Fact A.** With high probability t = O(n/δ). Every fixed minimum cut whose two sides both have at least two vertices has, with probability at least a constant p₀ > 0, no sampled edge across it, so that both its sides are unions of parts.

For s-t cuts, which need not be minimum cuts of G, a union bound is enough.

**Lemma 1.** For a fixed vertex set S with c edges across it, the probability that some sampled edge crosses S is at most 4c/δ.

*Proof.* Let c_v be the number of edges across S at v, so Σ_v c_v = 2c. One sample of v crosses with probability c_v/d(v) ≤ c_v/δ, and each vertex takes two samples, so a union bound gives Σ_v 2c_v/δ = 4c/δ. ∎

## 2. The scan on the quotient

Let Q be the multigraph on the parts with one edge C_i C_j, i ≠ j, for each edge of G between C_i and C_j; edges inside a part are dropped. Every cut of Q is a cut of G with the same number of edges. The forests F_1, …, F_k of the scan with labels capped at k ([6], Section 4) can be built for Q from the arrays of G. To scan a part C_i, find all entries in the lists of the vertices of C_i that lead to a vertex w of an unscanned part C_j with r(C_j) < k. Each found entry puts one edge C_i C_j into F_{r(C_j)+1} and raises r(C_j) by one.

**Lemma 2.** For i ≤ k, F_i is a forest, and every edge of Q outside F_1 ∪ … ∪ F_{i−1} joins two parts connected in F_i. All forests are found with O(t + √(2mtk) + √(2mt) log n) queries in expectation, with bounded error.

*Proof.* The proof of Lemma 4 of [6] uses only that each node receives at most one edge of F_i, when its counter rises from i − 1 to i, and that edges point forward in the scan order. Both hold for parallel edges. In Q the counter of a part may rise several times during the scan of a single part, so the counter values in that proof are read at the moment an edge is handled rather than when its scanned end is scanned; with this reading the proof applies to Q. For the cost, write N_i = Σ_{v ∈ C_i} d(v). For each part, an entry that leads to C_j stops being a solution only when r(C_j) reaches k, and never becomes one again. So while j solutions remain, at most j more entries are found, and finding them one at a time with the search of [7] costs O(Σ_{l ≤ t_i} √(N_i/l)) = O(√(N_i t_i)), where t_i is the number found at C_i. A final search that finds nothing costs O(√N_i log n), with the cut-off of [6]. Each counter rises at most k times, so Σ_i t_i ≤ kt, and Cauchy-Schwarz with Σ_i N_i = 2m gives Σ_i √(N_i t_i) ≤ √(2m kt) and Σ_i √N_i ≤ √(2mt). ∎

By the certificate lemma [5] (Lemma 1 of [6], which holds for multigraphs with the same proof), H_k = F_1 ∪ … ∪ F_k has at least min{k, c} edges across every set with c edges across it in Q, and exactly c if fewer than k. Hence λ(H_k) < k implies λ(H_k) = λ(Q), and a minimum cut of H_k with fewer than k edges is a minimum cut of Q.

## 3. The algorithm

**Theorem 1.** With bounded error, λ and a minimum cut can be computed with Õ(n + √(mn(λ+1)/δ)) queries, with no knowledge of λ.

*Proof.* Query all degrees; a vertex of degree δ gives a cut with δ edges. Run stages with cap T = 1, 2, 4, … while T ≤ 2δ. In a stage, repeat ⌈c log₂ n⌉ times: sample the parts (Section 1), build F_1, …, F_T for Q (Lemma 2), and compute λ(H_T) offline (no value if t = 1). Stop at the first stage in which some repetition has λ(H_T) < T, and output the smallest of these values and δ, with its cut. If no stage stops, output δ and a vertex of least degree.

Every output is the size of a real cut of G, so it is at least λ. If λ = δ, the output is δ. Otherwise every minimum cut has two sides with at least two vertices each, since a side {v} has d(v) ≥ δ > λ edges across it. Fix one minimum cut. If λ < T, then by Fact A a repetition keeps it with probability at least p₀, and then λ(Q) = λ < T and the repetition gives λ(H_T) = λ. Over ⌈c log₂ n⌉ repetitions this fails with probability at most n^{−c} for a suitable c. If λ ≥ T, no repetition gives a value below T. So the first stage that stops has T ≤ 2λ + 2, and the output is λ with high probability.

By Fact A, t = O(n/δ) in every repetition with high probability. A stage with cap T costs O(n) for sampling and, by Lemma 2, O(t + √(2mtT) + √(2mt) log n) for the scan, times O(log n) repetitions. With t = O(n/δ), √(2mtT) = O(√(mnT/δ)) and √(2mt) = O(√(mn/δ)). The stage costs grow geometrically in T and the last one has T ≤ 2λ + 2. The scan cost is bounded in expectation; cut-offs at twice its expectation, as in Theorem 5 of [6], give bounded error at the cost of further logarithmic factors. ∎

**Theorem 2.** If λ_st ≤ δ/16, then λ_st and a minimum s-t cut can be computed with Õ(n + √(mn(λ_st+1)/δ)) queries, with bounded error. Otherwise, after Õ(n + √(mn)) queries, the algorithm outputs λ_st or reports λ_st > δ/16, correctly with high probability.

*Proof.* As for Theorem 1, with s-t cuts and stages up to T_max = max{1, δ/8}. A repetition in which s and t lie in the same part gives no value. Otherwise λ_st(H_T) < T implies λ_st(H_T) = λ_st(Q) by the certificate lemma, which is the size of a real s-t cut of G. If λ_st < T ≤ T_max, Lemma 1 keeps a fixed minimum s-t cut with probability at least 1 − 4λ_st/δ ≥ 1/2. If no stage stops, then with high probability λ_st ≥ T for the last cap T > T_max/2 ≥ δ/16, and the algorithm reports λ_st > δ/16. ∎

## 4. Lower bound

**Theorem 3.** For integers q ≥ 8 and 1 ≤ r ≤ q/2 there is a family of simple graphs on n = 5q vertices with minimum degree q − 1 and Θ(q²) edges, with λ ∈ {2⌈r/2⌉ − 2, r}, on which computing λ, deciding whether λ < r, or outputting a minimum cut shore requires Ω(q√r) quantum queries. The same holds for λ_st with s and t fixed. Hence for every Λ ≤ n/10, computing λ on graphs with λ ≤ Λ and δ ≥ n/5 − 1 requires Ω(n√(Λ+1)) queries.

*Proof.* The construction is the one of [3, Section 5] with the threshold r as a parameter and the vertex z replaced by a clique. Take four cliques A, B, C, D of size q, and for x ∈ {0, 1}^{q×q} add, for each (i, j), the edges a_i b_j and c_i d_j if x_{ij} = 1, and a_i d_j and c_i b_j if x_{ij} = 0. Add a fifth clique Z = {z_1, …, z_q} and the edges z_i a_i for i ≤ r. Every degree is independent of x: 2q − 1 in the core (2q for a_1, …, a_r), and q − 1 or q in Z. Let p = ⌈r/2⌉ and promise that x has Hamming weight p − 1 or p + 1, so 2(p − 1) < r < 2(p + 1).

A cut that splits one of the five cliques has at least q − 1 > r edges. Among the cuts that keep every clique whole, Z alone has r edges and the shore A ∪ D ∪ Z has 2|x| edges, since every switch with x_{ij} = 1 joins A ∪ D to B ∪ C twice and every other switch adds no crossing edge. Every such cut costs its core part (the cut it induces on A ∪ B ∪ C ∪ D) plus r if it separates Z from A. The core parts are q² for one core clique alone, 2q² for A ∪ C, 2(q² − |x|) for A ∪ B and 2|x| for A ∪ D, as in Lemma 4.2 of [3], and the first three exceed r. So the minimum cut is unique: A ∪ D ∪ Z with 2(p − 1) < r edges at weight p − 1, and Z with r edges at weight p + 1. The same holds for λ_st with s = z_q and t = b_1.

Each degree or neighbour query is answered with two queries to x, as in Lemma 4.3 of [3]: the arrays of Z are fixed, and a_1, …, a_r get z_i in a fixed last slot. Distinguishing Hamming weight p − 1 from p + 1 on q² bits needs Ω(√((q² − p + 1)(p + 1))) = Ω(q√r) queries [3, Lemma 4.1], since 1 ≤ p ≤ q² − 1. For the last sentence take r = max{1, ⌊Λ⌋}. ∎

**Corollary 4.** On graphs with m = O(nδ), in particular on graphs with δ = Ω(n), the worst case over graphs with λ ≤ Λ is Θ̃(n√(Λ+1)) for each Λ ≤ n/10. The upper bound is Theorem 1, since √(mn(λ+1)/δ) = O(n√(λ+1)) there, and the lower bound is Theorem 3, whose graphs have δ ≥ n/5 − 1. On a fixed λ the two shores of Theorem 3 do not depend on x; the bound concerns the worst case up to Λ.

## 5. Multicut

**Theorem 5 (multicut).** Let R be a set of demand pairs of any size, and C the least number of edges whose removal separates every pair of R. If C ≤ δ/16, then C and an optimal partition can be computed with Õ(n + √(mn(C+1)/δ)) queries, with bounded error, independently of |R|.

*Proof.* A partition of V is feasible if no part contains both ends of a demand, and its cost is the number of edges between different parts. Run the stages of Theorem 2 up to T_max = max{1, δ/8}. In a repetition with cap T in which no demand has both ends in one part of P, compute offline the least cost of a feasible partition of the parts in H = F_1 ∪ … ∪ F_{T+1}, and stop if it is at most T.

Let g be a feasible partition of the parts with cost_H(g) ≤ T. Every class X of g has at most cost_H(g) ≤ T edges of H across it, so by the certificate lemma with T + 1 forests, H and Q have the same edges across X. The cost is half the sum of these numbers over the classes, so cost_Q(g) = cost_H(g), which is the cost of a feasible partition of G. Let f* be an optimal partition. By Lemma 1 applied to the C edges of f*, with probability at least 1 − 4C/δ ≥ 1/2 no sampled edge joins two classes of f*, and then f* is a partition of the parts with cost_H(f*) ≤ cost_Q(f*) = C. If C ≤ T, the least cost in H is then at most C, and by the first step at least C. So the first stage that stops returns C, and the cost is that of Theorem 2. ∎

Theorem 5 compares with Õ(n + min{m, n^{3/2}√|R|}) of [3], which is tight on dense graphs in the worst case over all optima.

## Scripts

`sim/dense_cut.py` runs the 2-out contraction with an exact quotient on dense random graphs with planted cuts (two or three blocks, 200 to 400 vertices, λ ≤ 3), asserts that every quotient value is the size of a real cut of G and that the output equals λ, and reports t δ/n and the fraction of repetitions that keep a minimum cut. It also builds the graphs of Theorem 3 for q ∈ {8, 10, 12} and every r ≤ q/2 at both weights, and asserts the minimum degree, λ = min{2|x|, r}, that λ < r exactly at weight p − 1, and that the minimum cut is unique among the cuts that keep the five cliques whole.

`sim/quotient_scan.py` adds the capped scan on the quotient multigraph. It asserts that every level F_i is a forest, the certificate bound λ(H_k) ≥ min{k, λ(Q)}, λ(H_k) = λ(Q) when λ(H_k) < k, and the output λ, and reports the scan cost Σ_i √(N_i (t_i + 1)) against √(2mtk). Its test graphs have 150 to 350 vertices and λ ≤ 6. In both scripts λ lies far below δ.

`sim/multicut_check.py` takes 2-out quotients with three to eight parts of random graphs with 60 or 90 vertices, random demands between parts and caps T ∈ {1, 2, 4, 8}. Over all feasible partitions of the parts it asserts cost_H(g) ≤ cost_Q(g), equality whenever cost_H(g) ≤ T, and that the least cost in H equals the least cost in Q whenever the latter is at most T.

## Lean

`lean/MinCutLambda` (Lean 4, Mathlib revision pinned in `lean/lakefile.toml`) checks the cut values of the switch core in Theorem 3 and the step of Theorem 5 that turns a cheap partition of the certificate into one of the multigraph.

`LBFamily.lean` models the four cliques A, B, C, D of size q with the switch edges of an input x, and counts the edges across a shore that keeps every clique whole.

- `cut_AD`, `cut_AB`, `cut_AC`, `cut_A`: the shores A ∪ D, A ∪ B, A ∪ C and A have 2|x|, 2(q² − |x|), 2q² and q² crossing edges, for every q and x.
- `deg_A`: every vertex of A has 2q − 1 neighbours in the core, for every x; `adj_symm`: the adjacency is symmetric.

`Multicut.lean`: A multigraph is a finite set of edge indices with endpoints; `IsCert ends E H k` says that `H ⊆ E` and that every vertex set has at least min{k, c} edges of H across it when it has c edges of E across it.

- `cost_eq_of_lt`: if H is a k-certificate of E and fewer than k edges of H join different labels of a labelling g, then H and E have the same edges between different labels.
- `min_cost_eq`: if some labelling in a finite family costs less than k in E, a labelling of least cost in H has the same cost in E and is of least cost in E.
- Non-vacuity (`NonVacuity.lean`): `cut_AD_content` evaluates the shore A ∪ D on two inputs with q = 2 (0 and 2 edges) and the shore A (4 edges); `isCert_self` shows that the hypothesis holds for E itself; `cost_eq_of_lt_sat` applies the theorem to one edge with two labels; `cert_needed` shows that without the certificate hypothesis the conclusion fails on one edge.

`lean/axioms.txt` lists the axioms of all fourteen theorems: only `propext`, `Classical.choice` and `Quot.sound`.

**Not formalized:** all theorems and lemmas above except the cut values and degrees of the switch core in Theorem 3 and the certificate step of Theorem 5; the cuts that split a clique, the clique Z and the query simulation; Fact A [4], the search of [7], and the certificate lemma for multigraphs [5].

## Use of AI

Claude Opus 5.5 (Anthropic) was used to develop the algorithm and proofs, to write the check scripts and the Lean files, and to draft the text.

## References

[1] C. Dürr, M. Heiligman, P. Høyer, M. Mhalla. Quantum query complexity of some graph problems. SIAM J. Comput. 35(6), 2006. arXiv:quant-ph/0401091.

[2] S. Apers, T. Lee. Quantum complexity of minimum cut. CCC 2021. arXiv:2011.09823.

[3] T. Lu, R. Ren, S. Liu. Tight quantum query bounds for minimum cut and multicut on dense graphs. arXiv:2611.17845.

[4] M. Ghaffari, K. Nowicki, M. Thorup. Faster algorithms for edge connectivity via random 2-out contractions. SODA 2020. arXiv:1909.00844.

[5] H. Nagamochi, T. Ibaraki. A linear-time algorithm for finding a sparse k-connected spanning subgraph of a k-connected graph. Algorithmica 7, 1992.

[6] Small cuts and flows with adjacency array queries, [`laif/small-cuts-array-queries`](../small-cuts-array-queries/) in this repository.

[7] M. Boyer, G. Brassard, P. Høyer, A. Tapp. Tight bounds on quantum searching. Fortschr. Phys. 46(4-5), 1998. arXiv:quant-ph/9605034.
