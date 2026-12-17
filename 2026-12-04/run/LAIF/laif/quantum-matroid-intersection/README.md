# Quantum query complexity of matroid intersection

Written 1 Dec 2026.

Two matroids M1 = (E, I1) and M2 = (E, I2) share a ground set E of n elements. The task is to find a largest common independent set; its size is denoted r. Classically, with independence queries, the best bounds are O(nr log r) [1, 6], Õ(n r^{3/4}) [2] and, for large r, Õ(n^{6/5} r^{3/5}) [3]; with rank queries the best bound is O(n √r log n) [1]. Every deterministic independence-query algorithm needs Ω(n log n) queries [4]. Quantum query algorithms are known for matroid property problems such as girth, uniformity and connectivity [12, 13]. To our knowledge, no quantum bounds for matroid intersection have been stated.

**Model.** Matroid M_i is accessed through the independence oracle |S⟩|b⟩ ↦ |S⟩|b ⊕ [S ∈ I_i]⟩ for S ⊆ E, at unit cost per query (to either matroid). With a rank oracle |S⟩|b⟩ ↦ |S⟩|b ⊕ rank_i(S)⟩, one independence bit costs two rank queries (compute, compare, uncompute), so every upper bound below holds for both oracles up to a factor 2. An algorithm must output a largest common independent set with probability at least 2/3. The bounds count queries only.

## Results

| Problem | Oracle | Previous best bound (classical) | Quantum bound |
|---|---|---|---|
| Exact | independence | Õ(n r^{3/4}) [2], Õ(n^{6/5} r^{3/5}) [3] | O(r^{3/2} √n log² r) (Theorem 2) |
| Exact | rank | O(n √r log n) [1] | O(r^{3/2} √n log² r) (Theorem 2) |
| (1 − ε)-approximation | independence | Õ(n/ε + r/ε⁵) [5] | O(r √n log r log(r/ε) / ε) (Corollary 3) |
| Exact, r = O(1) | independence | Θ(n) | Θ(√n) (Theorems 2 and 4) |
| Lower bound | independence | Ω(n log n) deterministic [4] | Ω(√(n − r)) (Theorem 4) |

The quantum bound is below the classical bounds for r ≤ n^{2/3}/polylog n with independence queries, for r ≤ n^{1/2}/polylog n with rank queries, and below n for r ≤ n^{1/3}/polylog n.

### Preliminaries

For S ∈ I1 ∩ I2 the exchange graph G(S) has the vertices E ∪ {s, t} and the arcs s → b if S + b ∈ I1, b → t if S + b ∈ I2, a → b if S − a + b ∈ I1, and b → a if S − a + b ∈ I2, for a ∈ S and b ∉ S. Write d_S(v) for the distance from s to v and e_S(v) for the distance from v to t. Elements outside S have odd distance from s and elements of S have even distance, so d_S(s, t) is even. An s-t path s, a_1, ..., a_{d−1}, t is augmenting, and S Δ {a_1, ..., a_{d−1}} has size |S| + 1. The following facts are classical.

- **F1** [1, Lemma 6]. If the path is a shortest s-t path, then S Δ {a_1, ..., a_{d−1}} ∈ I1 ∩ I2.
- **F2** [7], [1, Lemma 7]. If |S| < r, then G(S) has an augmenting path with at most 1 + 2|S|/(r − |S|) elements.
- **F3** [1, Lemma 9]. Let S' be obtained from S by augmenting along a shortest s-t path, and D = d_S(s, t). Then d_{S'}(v) ≥ min(d_S(v), D) and e_{S'}(v) ≥ min(e_S(v), D) for every element v, and d_{S'}(s, t) ≥ D.
- **F4** [1, Lemma 5]. If S ∈ I and S + b ∉ I, the unique circuit of S + b is {a ∈ S + b : S + b − a ∈ I}.

**Lemma A** [1, Lemma 11]. Let S ∈ I, b ∉ S and ∅ ≠ L ⊆ S. Then some c ∈ L has S − c + b ∈ I if and only if S − L + b ∈ I.

*Proof.* If S − c + b ∈ I, its subset S − L + b is independent. Conversely, if S + b ∈ I, every c ∈ L works. Otherwise S + b has a unique circuit C, which contains b. As S − L + b is independent, C is not contained in it, so C meets L in some c, and S + b − c ∈ I by F4. ∎

**Lemma B** [1, Algorithm 6], [6]. Let Y_{≤2k} = {y ∈ S : d_S(y) ≤ 2k}. For b ∉ S, d_S(b) ≤ 2k + 1 if and only if S − Y_{≤2k} + b ∈ I1.

*Proof.* d_S(b) ≤ 2k + 1 holds if and only if S + b ∈ I1 or some y ∈ Y_{≤2k} has S − y + b ∈ I1. If Y_{≤2k} is empty, both sides say S + b ∈ I1. Otherwise Lemma A applies in M1 with L = Y_{≤2k}, and a b with S + b ∈ I1 satisfies both sides. ∎

So whether an element outside S lies within distance 2k + 1 is decided with one query, against the set S − Y_{≤2k}, which has at most r elements and is stored classically. The algorithms below never list the elements outside S. In quantum search over E, only the element b is in superposition.

**Search primitive.** Let a predicate on a domain of N elements be computed with q queries. Quantum search with an unknown number of solutions [9, 10] returns a solution, or reports that there is none, with O(q √N log(1/δ)) queries. It errs with probability at most δ, and only by wrongly reporting none, since a returned element is checked. The j-th search of an algorithm is run with δ_j = 1/(10 j²). The total error is then below 0.2, and J searches over domains of size at most n cost O(√n · J log(J + 1)) queries. Every predicate below uses at most four queries, plus the same number to uncompute.

**Group testing.** Let T(U') be an "or" over a set U' that is computed by one search. Recursive halving finds all k positive elements of a set of size m ≥ 1 with at most 1 + 2k⌈log₂ m⌉ tests. Every tested part other than the whole set is a child of a positive part, and the positive parts lie on the at most k root-to-leaf paths of depth at most ⌈log₂ m⌉.

**Layered search.** Given S, the following procedure computes d_S(s, t) and the layers D_{2k} = {y ∈ S : d_S(y) = 2k}. Start with Y = ∅ and k = 0. Let X_k = {b ∉ S : S − Y + b ∈ I1}, the elements at distance at most 2k + 1 (Lemma B).

1. Search for b ∈ X_k with S + b ∈ I2. If one exists, d_S(s, t) = 2k + 2; stop.
2. Let U = S − Y. Find all y ∈ U with an arc from X_k by group testing with T(U') = [some b ∈ X_k has S − U' + b ∈ I2]. By Lemma A in M2, T(U') holds if and only if some y ∈ U' and b ∈ X_k have S − y + b ∈ I2. If there is none, G(S) has no s-t path. Otherwise the elements found form D_{2k+2}, since an element of U with an arc from X_k has distance exactly 2k + 2. Add them to Y, increase k and repeat.

With d = d_S(s, t), this takes at most d + 2|S|⌈log₂ r⌉ + 1 searches over E.

### Theorem 1

A largest common independent set can be found with O(r² √n log² r) independence queries.

*Proof.* Start from S = ∅ and augment until no s-t path exists. Each round runs the layered search. Then it extracts a shortest path backwards. First it searches for a sink b with d_S(b) = d − 1: by Lemma B, b ∈ X_{(d−2)/2} and S + b ∈ I2. Then it searches D_{d−2} for c with S − c + b ∈ I1. Then it searches E for b' with d_S(b') ≤ d − 3 and S − c + b' ∈ I2, and continues in the same way. An in-arc of c comes from distance at least d_S(c) − 1, so every element found has the required exact distance, and the path is a shortest path. By F1 the augmentation keeps S in I1 ∩ I2. When |S| = r − i, F2 gives d ≤ 2 + 2r/i. A round therefore makes at most (3/2)d + 2r⌈log₂ r⌉ + 1 searches, and the sum over i = 1, ..., r is J = O(r² log r). The same abort rule (a), and an abort when a search of the path extraction reports none, keep J = O(r² log r) in every run, and with probability at least 0.8 no search errs. The search primitive gives O(r² √n log² r) queries. ∎

### Theorem 2

A largest common independent set can be found with O(r^{3/2} √n log² r) independence queries. For r = O(1) this is O(√n).

The algorithm runs in phases, following the blocking-flow phases of [1, Algorithm 5] and, for bipartite matching, the quantum phases of [8]. A phase starts at S_0 with d = d_{S_0}(s, t). It runs the layered search, which gives the even layers L_{2k} = D_{2k} explicitly. The odd layers L_{2k+1} = {b ∉ S_0 : S_0 − Y_{≤2k} + b ∈ I1 and, for k ≥ 1, S_0 − Y_{≤2k−2} + b ∉ I1} are tested with two queries (Lemma B). The phase keeps a list R of removed elements and a stack s, a_1, a_2, ..., and S denotes the current set.

- *The top is s or c ∈ S, and the stack has length ℓ (even).* Search E for b ∈ L_{ℓ+1} \ R with an arc from the top in G(S) and a forward arc. A forward arc means S + b ∈ I2 if ℓ + 1 = d − 1, and otherwise that L_{ℓ+2} \ R is not empty and S − (L_{ℓ+2} \ R) + b ∈ I2; by Lemma A, the latter holds exactly when b has an arc into L_{ℓ+2} \ R. If b exists, push it. If moreover ℓ + 1 = d − 1, augment along the stack, add the path to R and empty the stack. If no b exists, remove the top into R; if the top is s, the phase ends.
- *The top is b ∉ S.* Search L_{ℓ+1} \ R, which has at most r elements, for c with S − c + b ∈ I2. Push c, or remove b into R if there is none.

Elements of the odd layers that are not in R are outside the current S, and elements of the even layers that are not in R are inside it. Every completed stack is an s-t path of length d in G(S) whose i-th element lies in L_i. By F3, d_S(s, t) ≥ d, so the path is a shortest path, and F1 applies.

**Lemma 3.** Every phase ends with d_S(s, t) ≥ d + 2.

*Proof.* Write S_τ for the set after τ augmentations of the phase, d_τ and e_τ for its distances, and d_0, e_0 for those of S_0. Call v *hopeless at τ* if d_τ(v) + e_τ(v) > d.

(i) Applying F3 to each augmentation gives d_τ(v) ≥ min(d_0(v), d), e_τ(v) ≥ min(e_0(v), d) and d_τ(s, t) ≥ d. Hence a vertex that is hopeless at τ is hopeless at every later τ'. If d_τ(v) ≥ d or e_τ(v) ≥ d, then after the next augmentation that term is still at least d and the other is at least 1. Otherwise d_{τ+1}(v) ≥ d_τ(v) and e_{τ+1}(v) ≥ e_τ(v). Induction on τ' gives the claim.

(ii) The i-th element v of an s-t path of length d in G(S_τ) is not hopeless, and it lies in L_i. Indeed d_0(v) ≤ d_τ(v) = i, e_0(v) ≤ e_τ(v) = d − i, and d_0(v) + e_0(v) ≥ d.

(iii) Let v ∈ L_i with i ≤ d − 2, and suppose every arc (v, w) of G(S_τ) with w ∈ L_{i+1} ends in a vertex w that is hopeless at τ. Then v is hopeless at τ. If d_τ(v) > i, this follows from e_τ(v) ≥ min(e_0(v), d) ≥ d − i. Otherwise d_τ(v) = i. If v were not hopeless, then e_τ(v) = d − i. The first arc (v, w) of a shortest v-t path then has e_τ(w) = d − i − 1 and d_τ(w) ≤ i + 1, while d_τ(w) ≥ d − e_τ(w) = i + 1. So w is not hopeless. By (i), d_0(w) ≤ d_τ(w) = i + 1 and e_0(w) ≤ e_τ(w), so d_0(w) ≥ d − e_0(w) ≥ i + 1, and w ∈ L_{i+1}. This contradicts the assumption. For i = d − 1, an element without an arc to t has e_τ(v) ≥ 2 and is hopeless.

Every element of R is hopeless from the time it is added, and so is every element b that a search passes over because it has an arc from the top but no forward arc. Let v be the i-th element of a path augmented at τ. Then e_{τ+1}(v) ≥ min(e_τ(v), d) = d − i by F3, and d_{τ+1}(v) ≥ i by F3; as v changed sides, d_{τ+1}(v) has the other parity, so d_{τ+1}(v) ≥ i + 1 and v is hopeless. A b without a forward arc has all its arcs into L_{ℓ+2} going to R, so (iii) applies. An element removed from an even layer has all its arcs into the next layer going to R or to elements passed over at the same time, so (iii) applies again. When the phase ends, every element of L_1 with an arc from s is in R or passed over, so it is hopeless. By (ii), no s-t path of length d remains, and parity gives d_S(s, t) ≥ d + 2. ∎

*Proof of Theorem 2.* **Searches per phase.** Every element of an even layer is pushed at most once, since afterwards it lies on an augmented path or in R. When b is pushed, its forward arc was tested against the same S and the same layer, so the next step pushes an element of the even layer, unless b completes a path. Hence the pushes from odd layers number at most |S_0| plus the number of paths. The searches over E number at most these pushes, plus the removals from even layers, plus one, which is at most 3r + 1. Together with the layered search, a phase makes O(r log r) searches.

**Abort rule.** A run stops and outputs failure if (a) after an augmentation S ∉ I1 ∩ I2 (two queries), (b) a phase makes no augmentation, or an odd element is removed before any element was pushed from it, or (c) the index of the current phase exceeds 2⌈√(2|S|)⌉ + 2. A run without a search error never aborts: (a) holds by F1, (b) by Lemma 3 and the forward test, and for (c), phase j ≥ 3 starts with d ≥ 6, so F2 gives |S| ≥ 2r/3 and the at most 2⌈√r⌉ + 1 phases stay below 2⌈√(2|S|)⌉ + 2. With the rule, |S| ≤ r at all times, a phase makes at most 3r + 1 searches over E in its second part and at most |S| + 1 rounds of layered search, and there are O(√r) phases, whatever the outcomes of the searches.

**Number of phases** (as in [1, Theorem 16]). Phase j starts with d ≥ 2j by Lemma 3. F2 gives r − |S| ≤ 2|S|/(d − 2) ≤ r/(j − 1). At the start of phase ⌈√r⌉ + 1 at most √r augmentations remain, and every phase augments at least once. So there are at most 2⌈√r⌉ + 1 phases, and J = O(r^{3/2} log r).

So every run makes J = O(r^{3/2} log r) searches, and log(1/δ_j) = O(log r) for j ≤ J. The search primitive gives O(r^{3/2} √n log² r) queries in every run. With probability at least 0.8 no search errs, and then the run outputs a largest common independent set. A run that aborts is repeated, so the expected number of runs is at most 1.25. If r = 0, there is one search and one empty test. ∎

### Corollary 3

A common independent set of size at least (1 − ε)r can be found with O(r √n log r log(r/ε) / ε) independence queries.

*Proof.* Stop Theorem 2 after O(1/ε) phases. Then d_S(s, t) = Ω(1/ε), and [1, Corollary 8] gives |S| ≥ (1 − ε)r. The number of searches is J = O(r log r / ε). ∎

### Theorem 4

Let 0 ≤ q < n. Deciding whether r ≥ q + 1 needs Ω(√(n − q)) quantum independence queries and Ω(n − q) classical randomized queries. The same holds for finding a largest common independent set. Hence, for r = O(1), the quantum query complexity with independence queries is Θ(√n).

*Proof.* Split E = C ∪ D with |C| = q and |D| = m = n − q. Take x ∈ {0, 1}^D with at most one 1, and A = {e ∈ D : x_e = 1}. Let M1 have the elements of C ∪ A free and the elements of D \ A as loops, and let M2 be the free matroid. The largest common independent set is C ∪ A, of size q + |A|. A query S to M1 returns 1 if S ∩ D = ∅, returns x_e if S ∩ D = {e}, and returns 0 if |S ∩ D| ≥ 2. Queries to M2 are constant. So each query is answered with at most one query to x, and an algorithm for the matroid problem decides OR(x) under the promise |x| ≤ 1. That needs Ω(√m) quantum queries [11] and Ω(m) classical randomized queries. The upper bound for r = O(1) is Theorem 2. ∎

## Scope

- With independence queries, the bounds are Ω(√(n − r)) and O(r^{3/2} √n log² r). They meet for r = O(1), and they meet up to polylogarithmic factors for r = polylog n. The complexity for larger r is open.
- With rank queries, no quantum lower bound beyond the trivial one is known. Rank queries can be much stronger than independence queries: if M has the elements of A free and all others as loops, then rank(S) = |S ∩ A|, and a single query with a phase recovers A. A rank query to a direct sum of matroids also acts as one parallel query to every summand.
- The bounds count queries. Writing a set S − Y + b as an n-bit vector takes Θ(n) gates, so the theorems make no claim about running time.
- The algorithms need neither r nor a bound on it.

## Checks

- [sim/check_qblockflow.py](sim/check_qblockflow.py) simulates the algorithms of Theorem 2 classically, with every quantum search replaced by an exact search that is counted with its domain. It uses 1500 random pairs of linear GF(2), partition and graphic matroids with n ≤ 9, and 160 instances with r between 8 and 20: bipartite matching as two partition matroids, bipartite paths, pairs of linear matroids, and a linear and a partition matroid. Searches choose a random solution. It asserts:
  - Lemmas A and B, against exact breadth-first distances;
  - that the output is a common independent set of maximum size, compared with brute force or an independent augmenting-path solver;
  - d_S(s, t) ≥ d + 2 after every phase (Lemma 3);
  - the per-phase search counts;
  - at most 2⌈√r⌉ + 2 phases, with the largest observed ratio of phases to √r being 0.95.
- [sim/check_lb.py](sim/check_lb.py) checks for the instance of Theorem 4 with |C| ≤ 2 and |D| ≤ 4: the matroid axioms, the value of r, and that every independence query depends on at most one bit of x.

## Lean

The library `MatroidIntersect` in `lean/` (Lean v4.36.0-rc1, Mathlib d875a8de) uses only the axioms propext, Classical.choice and Quot.sound (`lean/axioms.txt`).

- Lemmas A and B: `exchange_or_iff` proves Lemma A for Mathlib's `Matroid`; `layer_test` proves the matroid part of Lemma B for every `Y ⊆ S`, empty or not.
- Distances: `Walk` and `dist` give distances in a directed graph with values in ℕ ∪ {∞}; `dist_triangle`, `dist_le_of_adj_right`, `dist_le_of_adj_left` and `exists_adj_of_dist_succ` are the facts about them used below.
- Lemma 3: `Phase` holds the exchange graphs `G τ` after `τ` augmentations of a phase, the source, the sink and the phase distance `d`. `hopeless_mono` is part (i), `on_path` is part (ii), and `hopeless_of_forall_next` and `hopeless_last` are part (iii). `hopeless_after_change` covers the elements of an augmented path, and `phase_end` and `phase_end_even` give `d_S(s, t) > d`, and `≥ d + 2` when all `s`-`t` walks have even length.
- Group testing: `gtFind_eq_filter` shows that recursive halving reports exactly the positive elements, and `gtTests_le` shows that it makes at most `1 + 2k⌈log₂ m⌉` tests.
- Phases, abort rule and errors: `phase_bound` shows that there are at most `2⌈√r⌉ + 1` phases, given F2 in the form `(d_j − 2)(r − |S|) ≤ 2|S|` and a growth of `d` by `2` per phase. With `f2_late`, `abort_c_ok` shows that rule (c) never fires. `error_sum_lt` shows `Σ_j 1/(10 j²) < 1/5`.
- Theorem 4: for the instance of the proof, `lb_query_empty`, `lb_query_single` and `lb_query_many` show that every query answers `1`, `x_e` or `0`, and `lb_max` shows that `C ∪ A` is a largest common independent set, of size `|C| + |A|`.
- Assuming: `Phase.F3`, the monotonicity of distances under augmentation along a shortest path, F3 = [1, Lemma 9] with `D = d`; and F2 = [1, Lemma 7], as a hypothesis of `phase_bound`.
- Non-vacuity:
  - `exchange_or_iff_holds` and `exchange_or_iff_fails` give matroids in which the hypotheses of Lemma A hold and its two sides are both true or both false.
  - `examplePhase_end_hyps` gives a phase on three vertices that satisfies all hypotheses of `phase_end`, with a finite `d`.
  - `hopeless_can_fail` gives an element that is not hopeless.
  - `phase_bound_example` satisfies the hypotheses of `phase_bound` with `r = 4`.
  - `lb_example` shows that the instance of Theorem 4 has queries answering both `0` and `1`.

**Not formalized:** Theorems 1, 2 and 4 and Corollary 3 are Claims. For Lemma 3, Lean checks the persistence argument (i) to (iii) and the end of a phase. That the removed and passed-over elements of the phase satisfy the hypotheses of (iii) is proved on paper only. Also on paper only: the count of searches per phase, the assembly of the query bounds, the search primitive, and the OR lower bound of [11].

## References

1. D. Chakrabarty, Y. T. Lee, A. Sidford, S. Singla, S. C. Wong. Faster matroid intersection. FOCS 2019. arXiv:1911.10765.
2. J. Blikstad. Breaking O(nr) for matroid intersection. arXiv:2105.05673.
3. J. Blikstad, J. van den Brand, S. Mukhopadhyay, D. Nanongkai. Breaking the quadratic barrier for matroid intersection. STOC 2021. arXiv:2102.05548.
4. J. Blikstad, S. Mukhopadhyay, D. Nanongkai, T.-W. Tu. Fast algorithms via dynamic-oracle matroids. arXiv:2302.09796.
5. J. Blikstad, T.-W. Tu. Efficient matroid intersection via a batch-update auction algorithm. arXiv:2410.14901.
6. H. L. Nguyen. A note on Cunningham's algorithm for matroid intersection. arXiv:1904.04129.
7. W. H. Cunningham. Improved bounds for matroid partition and intersection algorithms. SIAM Journal on Computing 15 (1986).
8. A. Ambainis, R. Špalek. Quantum algorithms for matching and network flows. STACS 2006. arXiv:quant-ph/0508205.
9. L. K. Grover. A fast quantum mechanical algorithm for database search. STOC 1996.
10. M. Boyer, G. Brassard, P. Høyer, A. Tapp. Tight bounds on quantum searching. Fortschritte der Physik 46 (1998).
11. C. H. Bennett, E. Bernstein, G. Brassard, U. Vazirani. Strengths and weaknesses of quantum computing. SIAM Journal on Computing 26 (1997).
12. X. Huang, J. Luo, L. Li. Quantum speedup and limitations on matroid property problems. arXiv:2111.12900.
13. X. Huang, S. Feng, L. Li. Quantum and classical query complexities for determining connectedness of matroids. arXiv:2306.12103.
