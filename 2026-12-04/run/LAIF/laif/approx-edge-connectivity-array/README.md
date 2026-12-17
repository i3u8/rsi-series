# Approximate edge connectivity with adjacency array queries

Written 1 Dec 2026.

**Setting.** G is a simple undirected graph with n vertices and m edges, given in the adjacency array model: a query returns the degree of a vertex, or the j-th entry of the neighbour list of a vertex, in an arbitrary fixed order. Only queries are counted. Write λ for the edge connectivity of G and δ for its minimum degree. The algorithms take 0 < ε ≤ 1/4.

| | Problem | Previous best bound | This folder | Status |
|---|---|---|---|---|
| Thm 1 | (1 ± ε)-approximation of λ, simple graphs | Õ(√(mn)/ε) by quantum cut sparsification [3]; λ exactly in Õ(√(mn)) [2] and in O(n(λ+1)^{3/2} log n) [5] | O(n ε^{−2} log⁵ n + n ε^{−3} log^{5/2} n) queries | Claim; counting inequalities in Lean |
| Thm 3 | (1 ± ε)-approximation of the weight λ of a minimum cut, weights in {1, …, τ} | Õ(√(mn)/ε) [3]; exactly in Õ(√(mnτ)) [2] | O(n√τ ε^{−2} log⁵ n + n ε^{−3} log^{11/2} n) queries | Claim |
| Thm 2 | lower bound for the (1 ± ε)-approximation of λ | Ω(n) from connectivity [1] | Ω(n/(ε√L)) on simple graphs with λ ∈ [L, 4L], 2/ε ≤ L ≤ n/16; Ω(n/√ε) for ε ≥ 32/n | Claim |

With the Ω(n) lower bound for connectivity [1], which any approximation of λ decides, the approximate edge connectivity of a simple graph is Θ̃(n) queries for constant ε. Computing λ exactly needs Ω(n^{3/2}) queries on dense graphs [4, 6], so on dense simple graphs approximation is cheaper than exact computation by a factor of about √n. The question whether a minimum cut of an unweighted graph can be approximated with fewer than √(mn) queries is Open Problem 3 of [2].

## Algorithm

1. Query all degrees. If δ = 0, output 0. If δ < k₀ = 24 ln n/ε², compute λ exactly with the algorithm of [5] (then λ ≤ δ < k₀) and stop.
2. Repeat O(log n) times:
   - **Contraction.** Each vertex reads two entries of its own array at independent uniformly random positions, with replacement (2n queries). Contract the components of these 2n edges, the random 2-out contraction of [7]. Call the contracted multigraph G′, its vertices super-vertices, and N′ their number.
   - **Sampling.** For λ̂ = 1, 2, 4, …, while λ̂ < 2δ, set p = min{1, k₀/λ̂} and k = ⌈(1 + ε)k₀⌉ + 1. Let H keep each edge of G′ independently with probability p, decided by a hash of the edge.
   - **Forests.** Build k successive maximal spanning forests F₁, …, F_k of H with Borůvka phases. Components start as super-vertices. In each phase, every component C that is not yet final runs one Grover search over the concatenated arrays of its original vertices. The search looks for an entry whose neighbour lies outside C, whose edge is sampled and whose edge is in no earlier forest. A found entry merges two components. If no entry is found, C is final for this forest.
   - **Stopping.** Compute λ(H_k) of H_k = F₁ ∪ … ∪ F_k offline. Stop with the estimate λ(H_k)/p at the first λ̂ with λ(H_k) < k. If λ̂ reaches 2δ before that, the estimate is +∞.
3. Output the minimum of δ and all estimates.

## Proof

Four classical facts are used.

- **(K)** If a multigraph with at most n vertices has minimum cut λ′ and every edge is kept independently with probability p ≥ 3(d + 2) ln n/(ε²λ′), then with probability 1 − O(n^{−d}) every cut keeps between (1 − ε)p and (1 + ε)p times its value. This is [8, Theorem 2.1] with n in place of the number of vertices, which its proof gives: there are at most n^{2α} cuts of value at most α times the minimum, and each obeys a Chernoff bound.
- **(C)** A random 2-out contraction of a simple graph has O(n/δ) vertices with high probability. It keeps any fixed non-singleton minimum cut with probability at least a constant p₀ > 0 [7, Theorem 2.4].
- **(NI)** For successive maximal spanning forests of a multigraph H, every cut of H_k has value at least min{c_H, k}, where c_H is its value in H [9]. So λ(H_k) = λ(H) when λ(H) < k, and λ(H_k) ≥ k otherwise.
- **(G)** Grover search with an unknown number r of solutions among N entries returns a uniformly random solution with O(√(N/r)) expected queries [10]. With O(√N log(1/η)) queries it reports that there is none, with error at most η.

Since the hash is evaluated inside the queries, a 2q-wise independent hash can stand in for independent coins in an algorithm with q queries [11].

**Correctness.** Let λ′ = λ(G′). Contraction removes cuts and adds none, so λ′ ≥ λ. Whenever λ̂ ≤ 2λ′, we have p ≥ k₀/(2λ′), and (K) applies with d = 2.

Let j* be the first stage with λ̂ > λ′/2, so that λ̂ ≤ λ′ at stage j*. While p = 1, H = G′, so a stop gives λ′ exactly. Before j* and with p < 1, λ(H) ≥ (1 − ε) · 2k₀ ≥ k, and the run goes on. At j*, λ(H) is within (1 ± ε)pλ′. At j* + 1, if that stage is reached, pλ′ < k₀ and λ(H) < (1 + ε)k₀ < k, so the run stops there. In both cases (NI) makes the estimate λ(H)/p lie within (1 ± ε)λ′. If the cap ends the run first, the stopping stage was not reached below 2δ, so λ′ ≥ δ, and the estimate is +∞.

Each repetition therefore yields at least (1 − ε)min{δ, λ′} ≥ (1 − ε)λ. If λ < δ, every minimum cut is non-singleton. By (C), some repetition keeps one with high probability, and that repetition yields at most (1 + ε)λ. If λ = δ, the output is at most δ.

**Cost.** Every stage that runs has λ̂ ≤ 2λ′ and λ̂ < 2δ. Since δ ≥ k₀, this gives 1/p = max{1, λ̂/k₀} ≤ 2δ/k₀. Fix forest i and a Borůvka phase. Let C be a non-final component, C₀ its original vertices and c(C) its cut in G′. The array length is D_C = 2e(C₀) + c(C) ≤ |C₀|² + c(C), because G is simple. By (K), C has s_C ≥ (1 − ε)p c(C) sampled leaving entries. Let u_C be the number of those that lie in F₁, …, F_{i−1}.

- If u_C ≤ s_C/2, the search has at least p c(C)/3 solutions. It costs O(|C₀| + √(1/p)), since p c(C) ≥ pλ′ ≥ k₀/2 ≥ 3.
- If u_C > s_C/2, then c(C) ≤ 3u_C/p, and even a failed search costs O((|C₀| + √(u_C/p)) log n).

Now Σ|C₀| ≤ n, there are at most N′ components, and Σu_C ≤ 2(i − 1)N′. By Cauchy-Schwarz, Σ√(u_C/p) ≤ N′√(2i/p). So a phase costs O((n + N′√(i/p)) log n) = O((n + (n/δ)√(kδ/k₀)) log n) = O(n log n), as i ≤ k = O(k₀) and δ ≥ 1.

A forest takes O(log n) phases. With k = O(log n/ε²) forests, O(log n) stages and O(log n) repetitions, the total is O(n k log⁴ n) = O(n ε^{−2} log⁵ n). The exact branch for δ < k₀ costs O(n(δ+1)^{3/2} log n) = O(n ε^{−3} log^{5/2} n) [5]. A cut-off at a constant multiple of the expected cost turns this into a worst-case bound, at the price of a small constant in the error. ∎

A minimum cut of H_k at the accepting stage is a (1 + 3ε)-approximate minimum cut of G, or the star of a minimum-degree vertex is.

## Lower bound in ε

**Theorem 2.** Let n be a multiple of 4 with n ≥ 80, ε ≤ 1/3 and 2/ε ≤ L ≤ n/16. On simple graphs with n vertices and λ ∈ [L, 4L], a bounded-error quantum algorithm that outputs a (1 ± ε)-approximation of λ makes Ω(n/(ε√L)) adjacency array queries. In particular it makes Ω(n/√ε) queries for ε ≥ 32/n.

*Proof.* Take the graphs of [6, Theorem 1] with weight τ = 1. There are four cliques A, B, D, C of t = n/4 vertices each, indexed by Z_t. For each cell (i, j) ∈ Z_t², a bit x_ij chooses one of the two perfect matchings of the 4-cycle A_i, B_{i+j}, D_i, C_j. Degrees do not depend on x, and each array entry depends on at most one bit. So a T-query algorithm gives a polynomial of degree at most 2T in x that approximates its acceptance probability [12]. If 2|x| ≤ t − 1, then λ = 2|x| [6].

Let w = ⌈L/2⌉, so εw ≥ 1, and let Δ = ⌈3εw⌉ + 1 ≤ 5εw. Then Δ(1 − ε) > 2εw, so (1 + ε)2w < (1 − ε)2(w + Δ). An approximation of λ within 1 ± ε therefore separates |x| = w from |x| = w + Δ. Since w ≤ t/8 + 1 and Δ ≤ 5w/3, we get 2(w + Δ) ≤ 16w/3 ≤ t − 1 for t ≥ 20. So both weights give λ = 2|x|, which lies in [L, 4L], as 16w/3 ≤ 8L/3 + 16/3 ≤ 4L.

Let N = t². The weight w lies farther from N/2 than w + Δ. By [13, Theorem 1.1], the degree is Ω(√(w(N − w))/Δ) = Ω(t√w/(εw)) = Ω(t/(ε√w)). Hence T = Ω(n/(ε√L)). For L = 2/ε this is Ω(n/√ε), and L ≤ n/16 holds when ε ≥ 32/n. ∎

Up to logarithmic factors, Theorems 1 and 2 differ by a factor of at most ε^{−5/2}. The graphs of Theorem 2 have δ = 2t − 1, and on them the factor is ε^{−3/2} when δ ≥ k₀, that is, when ε is at least about √(48 ln n/n).

## Weighted graphs

Now G is a simple graph in which each edge has an integer weight in {1, …, τ}, and an array entry returns the neighbour and the weight. Write w(v) for the weighted degree of v, δ_w = min_v w(v), and λ for the weight of a minimum cut.

**Theorem 3.** With bounded error, a (1 ± ε)-approximation of λ takes O(n√τ ε^{−2} log⁵ n + n ε^{−3} log^{11/2} n) queries.

This is fewer than the Õ(√(mn)/ε) of [3] when m is larger than about nτ/ε², and it is below the Õ(√(mnτ)) of [2] for exact computation.

The algorithm is the one of Theorem 1, with three changes.

1. **Weighted degrees.** Amplitude estimation of the mean of w_j/τ over the array of v gives w(v) within 1 ± ε with O(√τ/ε · log n) queries [14], since w(v) ≥ deg(v). The minimum of these is δ̃_w ∈ (1 ± ε)δ_w, and it replaces δ, and the cap of the stages becomes λ̂ < 4δ̃_w, so that a stage with λ̂ ≤ 2λ′ is never cut off when λ′ < δ_w. The exact branch is dropped.
2. **Weighted 2-out.** Each vertex picks two neighbours independently, each with probability proportional to the weight of its edge. A pick is rejection sampling (a uniform entry j, accepted with probability w_j/τ, which succeeds with probability w(v)/(τ deg(v)) ≥ 1/τ) under amplitude amplification, so it takes O(√τ) expected queries [10].
3. **Sampling.** G′ is treated as a multigraph with w_e copies of each edge e, and each copy is kept with probability p. An entry is a solution of a search if its edge has a kept copy that is in no earlier forest. A forest uses one copy of each of its edges.

**Lemma 3 (weighted 2-out).**

(a) Fix a non-singleton minimum cut (S, V ∖ S). It survives the contraction with probability at least 4^{−4}.

(b) If δ_w ≥ τ, the contraction has O(nτ/δ_w) vertices with high probability.

*Proof.* (a) Let c_v be the weight of the edges from v to the other side. If c_v > w(v)/2 for some v ∈ S, then S ∖ {v} is non-empty and has cut weight λ − c_v + (w(v) − c_v) < λ, a contradiction. The same holds on the other side. So x_v = c_v/w(v) ≤ 1/2 for every v, and Σ_v x_v ≤ 2λ/δ_w ≤ 2. All picks stay on their own side with probability Π_v (1 − x_v)² ≥ Π_v 4^{−2x_v} ≥ 4^{−4}, using 1 − x ≥ 4^{−x} on [0, 1/2].

(b) The proof of [7, Lemma 2.5] uses only one property of a pick: it lands in a fixed set of x − 1 vertices with probability at most (x − 1)/δ. For weighted picks this probability is at most τ(x − 1)/δ_w. So the same proof applies with δ_w/τ in place of δ. ∎

*Proof of Theorem 3.* Correctness is as for Theorem 1. Lemma 3(a) replaces (C), and (K) applies to the multigraph G′.

For the cost, kept copies per edge are at most b = 2pτ + 4 ln n with high probability, by a Chernoff bound. Let C be a component, D_C the number of entries in the arrays of C₀, and c(C) the weight of its cut in G′. Since G is simple and weights are at least 1, D_C ≤ |C₀|² + c(C).

- **Fresh case.** If the used copies are at most half of the s_C ≥ (1 − ε)p c(C) kept copies that leave C, then at least p c(C)/(3b) entries are solutions. Hence D_C/r ≤ 3b|C₀|²/(p c(C)) + 3b/p. Also b/(p c(C)) ≤ 2τ/λ′ + 1, as p c(C) ≥ pλ′ ≥ k₀/2. So the search costs O(|C₀|√τ + √τ + √(log n/p)).
- **Exhausted case.** Otherwise c(C) ≤ 3u_C/p, as before, and the search costs O((|C₀| + √(u_C/p)) log n).

Now λ̂ < 4δ̃_w ≤ 5δ_w, so 1/p ≤ max{1, 5δ_w/k₀}. If δ_w ≥ τ, then N′ = O(nτ/δ_w) by Lemma 3(b), and N′√(δ_w/k₀) · √(log n) = O(n√τ). Otherwise N′ ≤ n and δ_w < τ, with the same bound. With Cauchy-Schwarz for Σ√(u_C/p) as in Theorem 1, a phase costs O((n√τ + n√k) log n).

Multiplying by k forests, O(log n) phases, O(log(nτ)) stages and O(log n) repetitions gives the bound, for τ ≤ n^{O(1)}; for larger τ one factor log n becomes log(nτ). The degrees take O(n√τ ε^{−1} log n), and the picks take O(n√τ log n). ∎

## Lean

The library `ApproxCut` in `lean/` (Lean 4, Mathlib at the revision pinned in `lean/lakefile.toml`) proves, with only the standard axioms (`lean/axioms.txt`):

- `ApproxCut.degSum_le`: in a simple graph, the degrees over a vertex set S sum to at most |S|² plus the number of edges leaving S, counted from inside S (the bound D_C ≤ |C₀|² + c(C));
- `ApproxCut.fresh_cost`: if D ≤ a² + c, p c ≥ 3 and r ≥ p c/3, then √(D/r) ≤ a + √(3/p) (the first case);
- `ApproxCut.exhausted_cost`: if D ≤ a² + c and c ≤ 3u/p, then √D ≤ a + √(3u/p) (the second case);
- `ApproxCut.sum_sqrt_le_card`: Σ√x_C ≤ √(N Σx_C) for N terms;
- `ApproxCut.phase_bound`: if each component costs at most a_C + √(3/p) + √(3u_C/p), with Σa_C ≤ n, at most N components and Σu_C ≤ 2iN, then a phase costs at most n + N√(3/p) + √(6iN²/p);
- `ApproxCut.degSum_needs_cross`, `ApproxCut.fresh_cost_sat`, `ApproxCut.exhausted_cost_sat` (content of the statements, in `lean/ApproxCut/NonVacuity.lean`): in the triangle the degrees over one vertex exceed |S|², so the term for the leaving edges is needed; the hypotheses of the two cost lemmas hold on concrete numbers, where the search cost exceeds a, so the second term of each bound is needed.

`lean/SmallCut/Certificate.lean` is the module of the same name from `laif/small-cuts-array-queries`, which supplies the sum of square roots used here.

**Not formalized:** Theorems 2 and 3, Lemma 3, the algorithm and its query count, correctness, the link from the Grover costs to the hypotheses of `phase_bound`, and the facts (K), (C), (NI), (G) and [11]. Of these, (C), (NI), (G) and [11] are classical and used as stated in the sources, and (K) in the form above.

## Scripts

`sim/approx_cut.py` runs the algorithm classically with ε = 0.5 on families with non-trivial minimum cuts and on families with trivial ones, for n up to 324:

- `ring`: a ring of cliques;
- `ringsq`: about √n cliques of size √n in a ring;
- `twocl`: two cliques joined by n/8 edges;
- `gnp`: G(n, 1/2);
- `lowdeg`: a dense clique with attached vertices of degree √n.

It uses the constant k₀ = ln n/ε² and k = 2k₀, smaller than in the proof. It charges each search √(D/max(r, 1)) and asserts that the estimate lies within 1 ± 2ε of λ. It reports the cost divided by n · k · stages · log₂ n, which stays at most 0.11 on these families. The output is in `sim/out_approx_cut.txt`.

`sim/approx_cut_w.py` runs the weighted variant with ε = 0.3 and τ ∈ {4, 16} on three families, with n up to 120:

- a ring of cliques with random weights;
- two halves, each with a heavy perfect matching and light random edges;
- two weighted cliques joined by heavy edges.

It asserts the estimate within 1 ± ε. It reports the number N′ of super-vertices, which stays below nτ/δ_w, and the cost divided by n√τ · k · stages · log₂ n, which stays below 0.07. The output is in `sim/out_approx_cut_w.txt`.

## Use of AI

Claude Opus 5.5 (Anthropic) was used throughout this research: to explore approaches, to develop and check the proof, to write the script, and to draft the text.

## References

[1] C. Dürr, M. Heiligman, P. Høyer, M. Mhalla. Quantum query complexity of some graph problems. SIAM J. Comput. 35(6), 2006. arXiv:quant-ph/0401091.

[2] S. Apers, T. Lee. Quantum complexity of minimum cut. CCC 2021. arXiv:2011.09823.

[3] S. Apers, R. de Wolf. Quantum speedup for graph sparsification, cut approximation and Laplacian solving. FOCS 2020. arXiv:1911.07306.

[4] T. Lu, R. Ren, S. Liu. Tight quantum query bounds for minimum cut and multicut on dense graphs. arXiv:2611.17845.

[5] Small cuts and flows with adjacency array queries. This repository, `laif/small-cuts-array-queries`.

[6] Quantum query complexity of minimum cut in the adjacency array model. This repository, `laif/minimum-cut-array-queries`.

[7] M. Ghaffari, K. Nowicki, M. Thorup. Faster algorithms for edge connectivity via random 2-out contractions. SODA 2020. arXiv:1909.00844.

[8] D. R. Karger. Random sampling in cut, flow, and network design problems. Mathematics of Operations Research 24(2), 1999.

[9] H. Nagamochi, T. Ibaraki. A linear-time algorithm for finding a sparse k-connected spanning subgraph of a k-connected graph. Algorithmica 7, 1992.

[10] M. Boyer, G. Brassard, P. Høyer, A. Tapp. Tight bounds on quantum searching. Fortschritte der Physik 46, 1998. arXiv:quant-ph/9605034.

[11] M. Zhandry. Secure identity-based encryption in the quantum random oracle model. CRYPTO 2012. arXiv:1111.1286.

[12] R. Beals, H. Buhrman, R. Cleve, M. Mosca, R. de Wolf. Quantum lower bounds by polynomials. Journal of the ACM 48(4), 2001. arXiv:quant-ph/9802049.

[13] A. Nayak, F. Wu. The quantum query complexity of approximating the median and related statistics. STOC 1999. arXiv:quant-ph/9804066.

[14] G. Brassard, P. Høyer, M. Mosca, A. Tapp. Quantum amplitude amplification and estimation. Contemporary Mathematics 305, 2002. arXiv:quant-ph/0005055.
