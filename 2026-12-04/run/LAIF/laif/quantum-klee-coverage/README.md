# Quantum time complexity of Klee's coverage

Written 1 Dec 2026.

Klee's coverage problem asks, for n axis-parallel boxes B_1, ..., B_n in R^d and a base box Γ, whether Γ ⊆ B_1 ∪ ... ∪ B_n. It is the decision version of Klee's measure problem [6]. Classically, both problems are solved in time O(n log n) for d ≤ 2 [1, 6] and O(n^{d/2}) for d ≥ 3 [2]. Under the 3-uniform hyperclique hypothesis, coverage in R^d has no O(n^{γ_d − ε}) algorithm, with γ_3 = 3/2, γ_4 ≥ 40/21, γ_5 ≥ 20/9, γ_6 ≥ 18/7 and γ_7 ≥ 3 [3, 7]. A quantum divide and conquer algorithm in [1] solves coverage in time O(n^{d/4+ε}·QW) for d ≥ 8 and O(n²·QW) for 5 ≤ d ≤ 7, and gives no speedup for d ≤ 4. The quadratic term comes from the slab simplification step, in which removing one slab can turn further boxes into slabs; a linear-time version of this step is left open in [1].

This folder gives a linear-time slab simplification. With it, the algorithm of [1] runs in time Õ(n) for d = 3, n·2^{O(√log n)} for d = 4 and n^{d/4}·2^{O(√log n)} for d ≥ 5. A matching Ω(n) query lower bound holds in every dimension, so the bound for d = 3 is tight up to polylogarithmic factors. Under hypotheses stated here, coverage needs superlinear quantum time for 5 ≤ d ≤ 7, and exact Klee's measure in R^3 needs quantum time n^{3/2 − o(1)}, the classical bound.

**Model.** Time bounds are in the QRAG model of [1]: a quantum computer with a quantum memory of N registers that can be read and written by memory gates in superposition, with the memory itself possibly in superposition. A memory gate costs QW_N, all other one- and two-qubit gates cost 1. For N polynomial in n, [1] takes QW_N = O(log² n). The boxes are written in memory at the start. Lower bounds are in the query model, with the box oracle |i⟩|z⟩ ↦ |i⟩|z ⊕ B_i⟩. Algorithms err with probability at most 1/10.

## Results

| d | Previous best bound (quantum) [1] | Classical [2, 6] | Quantum bound (this folder) | Quantum lower bound |
|---|---|---|---|---|
| 2 | none below classical | O(n log n) | O(n log n·QW) | Ω(n) (Theorem 5) |
| 3 | none below classical | O(n^{3/2}) | O(n log n·QW) (Theorem 3) | Ω(n) (Theorem 5) |
| 4 | none below classical | O(n²) | n·2^{O(√log n)}·QW (Theorem 7) | Ω(n) (Theorem 5) |
| 5 | O(n²·QW) | O(n^{5/2}) | n^{5/4}·2^{O(√log n)}·QW (Theorem 7) | Ω(n); n^{10/9 − o(1)} under Hypothesis 6 or 8 |
| 6 | O(n²·QW) | O(n³) | n^{3/2}·2^{O(√log n)}·QW (Theorem 7) | Ω(n); n^{9/7 − o(1)} under Hypothesis 6 or 8 |
| 7 | O(n²·QW) | O(n^{7/2}) | n^{7/4}·2^{O(√log n)}·QW (Theorem 7) | Ω(n); n^{3/2 − o(1)} under Hypothesis 6 or 8 |
| ≥ 8 | O(n^{d/4+ε}·QW) | O(n^{d/2}) | n^{d/4}·2^{O(√log n)}·QW (Remark 4 and Theorem 7) | Ω(n) |

With QW = O(log² n), the bound for d = 3 is O(n log³ n). Theorem 3 gives O(n^{d/4+ε}·QW) for every constant ε > 0 with a constant h; Theorem 7 lets h grow slowly with the instance.

| d | Klee's measure: classical [2] | Quantum lower bound |
|---|---|---|
| 1, 2 | O(n log n) [1, 6] | Ω(n) (Theorem 5) |
| 3 | O(n^{3/2}) | n^{3/2 − o(1)} under Hypothesis 9 (Proposition 9) |
| 4 | O(n²) | n^{40/21 − o(1)} under Hypothesis 9 |
| 5 | O(n^{5/2}) | n^{20/9 − o(1)} under Hypothesis 9 |

### Notation

All boxes are half-open products of intervals. Since coverage depends only on the order of the coordinates in each dimension, an instance can be stored in **rank space**: the base box is ∏_k [0, G_k) with integer G_k ≤ 2n + 1, every box is a product of integer intervals [lo_k, hi_k), and the unit cells c ∈ ∏_k {0, ..., G_k − 1} are either inside a box or disjoint from it. The first conversion to rank space sorts the coordinates in time O(n log n·QW) [1]; later conversions use counting sort in time O(n + ΣG_k).

A box is a **k-slab** if it contains the base box in every dimension except k. Eliminating a k-slab with k-th interval [a, b) removes the cells with c_k ∈ [a, b) from the base box and glues the remaining parts together. An instance is **simplified** if it has no slab.

### Theorem 1 (linear-time slab closure)

Given a rank-space instance with n boxes, one can in O(d(n + ΣG_k)) = O(dn) time either decide that the base box is covered, or compute a simplified rank-space instance that is covered if and only if the original one is.

*Proof.* For each dimension k let A_k ⊆ {0, ..., G_k − 1} be the set of alive cells, initially all of them, and keep the invariant that every uncovered cell lies in ∏_k A_k. A box b **covers dimension k** if [lo_k, hi_k) contains all of A_k; since the interval is convex, this holds if and only if lo_k ≤ L_k and hi_k ≥ R_k + 1, where L_k and R_k are the least and largest alive cells. If b covers every dimension except j, it contains every cell of ∏_k A_k whose j-th coordinate lies in [lo_j, hi_j), so these cells may be removed from A_j and the invariant is kept. Removing cells only moves L_k up and R_k down, so a box that covers dimension k keeps doing so. Hence the set of eliminations is monotone, and the process has a unique result, independent of the order.

The algorithm keeps, per dimension, the box lists sorted by lo_k ascending and by hi_k descending (counting sort), and two list pointers. When L_k or R_k moves, the pointers advance over the boxes that now satisfy lo_k ≤ L_k or hi_k ≥ R_k + 1. Every box keeps a count of covered dimensions; at count d − 1 it is put in a queue as a slab in its remaining dimension j, and at count d the base box is covered. To eliminate [a, b) in dimension k: if a ≤ L_k, set reach_k ← max(reach_k, b), otherwise store maxR_k[a] ← max(maxR_k[a], b). Then, while reach_k > L_k, increase L_k by one and set reach_k ← max(reach_k, maxR_k[L_k]). Every interval that starts at or before L_k has thus been folded into reach_k, so all cells below L_k are dead and L_k is alive. R_k is maintained symmetrically with minL_k[b − 1]. If L_k > R_k for some k, every cell is covered. Each pointer moves at most G_k or n times, each box enters the queue at most 2d times, and each elimination costs O(1) besides pointer moves, which gives O(d(n + ΣG_k)).

If the base box is not found to be covered, compute the dead cells of each dimension from a difference array over the at most n eliminated intervals, the prefix sums P_k(c) = |A_k ∩ [0, c)|, and map every box that is not a slab to ∏_k [P_k(lo_k), P_k(hi_k)), dropping boxes that become empty. The map sends ∏_k A_k cell by cell onto the new base box ∏_k [0, |A_k|), and b ∩ ∏_k A_k onto the image of b, so coverage is preserved. P_k(lo_k) = 0 holds if and only if lo_k ≤ L_k, so no slab is left. A final counting sort returns to rank space. ∎

In a simplified instance every box fails to cover at least two dimensions, so it has a (d − 2)-face that meets the interior of the base box.

### Lemma 2 (linear create step)

Fix a constant h ≥ 2. For a simplified instance a, let F(a) be the (d − 2)-faces of its boxes that meet the interior of the base box, counted with multiplicity per box, and give a face orthogonal to the axes i and j the weight h^{(i+j)/d}; w(a) is the total weight [1, 2]. Given a simplified rank-space instance a with n boxes, one can in O(hdn) time compute h' ≤ h simplified rank-space instances a^{(1)}, ..., a^{(h')} such that a is covered if and only if all a^{(k)} are covered, and w(a^{(k)}) ≤ w(a)/h^{2/d} for every k.

*Proof.* Let W be the weight of the faces orthogonal to axis 1. Bucket these faces by their first coordinate and cut the base box by at most h − 1 hyperplanes x_1 = v so that the faces orthogonal to axis 1 inside each open piece Γ_k weigh at most W/h (greedy over the buckets; a face on a cut lies inside no piece). The instance a^{(k)} consists of the boxes meeting the interior of Γ_k, clipped to Γ_k, followed by Theorem 1, and its axes are renamed cyclically, (1, 2, ..., d) to (d, 1, ..., d − 1), by permuting the coordinates of each box. The base box is covered if and only if every closed piece is covered. Renaming multiplies the weight of a face orthogonal to axis 1 by h^{(d−2)/d} and the weight of every other face by at most h^{−2/d}; faces orthogonal to axis 1 inside Γ_k weigh at most W/h before renaming. Hence the faces of a^{(k)} before simplification weigh at most (W/h)·h^{(d−2)/d} + (w(a) − W)·h^{−2/d} ≤ w(a)/h^{2/d} [1, 2]. Clipping, slab elimination and gluing only delete faces from the interior and never change the axes of a face, so the bound survives Theorem 1. Each piece costs O(dn) time. ∎

Every face weighs at least h^{3/d} ≥ 1, so a simplified instance has at most w(a) boxes.

### Theorem 3 (quantum time)

For every constant ε > 0, Klee's coverage in R^d can be decided in quantum time O(n log n·QW) for 2 ≤ d ≤ 3 and O(n^{d/4+ε}·QW) for d ≥ 4, where QW = QW_{N(n)} for a memory of polynomial size N(n).

*Proof.* Theorem 23 of [1] applies to a constructible-instance (h, m)-disjunctive problem: if the h constitutive strings of every instance of length ℓ are computed classically in time S(ℓ), and the problem is the OR of the problem on these strings of length ⌈ℓ/m⌉, then the problem is solved in a QRAG with memory of polynomial size N in time T(ℓ) with

  T(ℓ) ≤ c√h (T(ℓ/m) + log h) + O(S(ℓ)·QW),

where c is the constant of Corollary 3 of [1] (search with a bounded-error oracle [5] in time O(√J (log J + τ)) for J indices), which does not depend on h.

Encode an instance as a simplified rank-space instance a together with a **weight budget** ℓ ≥ w(a), written as a string of length ℓ: the boxes of a followed by ℓ − |a| null boxes (empty boxes, weight 0). This is possible since |a| ≤ w(a). The create step drops the null boxes, applies Lemma 2, and writes each a^{(k)} with budget ⌈ℓ/h^{2/d}⌉ ≥ w(a^{(k)}), padded with null boxes; if fewer than h pieces arise, the last one is repeated. It runs in time S(ℓ) = O(hdℓ), so m = h^{2/d}. The problem "not covered" is the OR over the pieces, with trivial completion. Instances of constant budget are solved directly. Preprocessing sorts into rank space and applies Theorem 1, in time O(n log n·QW), and sets ℓ_0 = ⌈w(a)⌉ ≤ 2d(d − 1)h² n = O(n) for constant h.

The recurrence T(ℓ) ≤ c√h T(ℓ/h^{2/d}) + O(ℓ·QW) has the exponent α(h) = log(c√h)/log(h^{2/d}) = d/4 + (d/2)·log c/log h. For 2 ≤ d ≤ 3 and h > c^{2d/(4−d)}, α(h) < 1 and T(ℓ) = O(ℓ·QW). For d ≥ 4 and h ≥ c^{d/(2ε)}, T(ℓ) = O(ℓ^{d/4+ε}·QW). The memory of Theorem 23 is polynomial in n since h and m are constants. ∎

### Remark 4 (on Theorem 41 of [1])

The proof of Theorem 41 of [1] bounds the weight of an instance by w(a) ≤ κ|a| with a constant κ that depends on d, and pads every sub-instance to length κ|a|/h^{2/d} by repeating one of its boxes. A face orthogonal to the axes d − 1 and d has weight h^{(2d−1)/d}, so an instance of n boxes, each with one such face in the interior and the full extent in the other d − 2 axes, has weight of order n·h^{2−1/d}. Then κ grows with h, the shrink factor h^{2/d}/κ is below 1 for every h ≥ 2, and repeated boxes add weight. This hints at a possible gap in the proof of Theorem 41 of [1]; the following repair restores it (including the case d ≥ 8). Measure the length of an instance by its weight budget and pad with null boxes, as in the proof of Theorem 3. The invariant |a| ≤ w(a) ≤ ℓ then holds at every level, the shrink factor is m = h^{2/d}, and the recurrence of [1] with the create cost of [1] gives O(n^{d/4+ε}·QW) for d ≥ 8 as stated there.

### Theorem 5 (query lower bound)

For every d ≥ 1 and n ≥ 2, every quantum algorithm that decides Klee's coverage in R^d for N = 2n − 2 boxes with bounded error makes Ω(N) queries to the box oracle. Hence its time is Ω(N), and the same holds for Klee's measure problem.

*Proof.* For f: {1, ..., 2n − 2} → {1, ..., n}, let B_i = [f(i), f(i) + 1) × [0, 1)^{d−1} and Γ = [1, n + 1) × [0, 1)^{d−1}. Then Γ is covered if and only if f is surjective, and one query to B_i is one query to f. Deciding whether such an f is surjective needs Ω(n) quantum queries [4]. Coverage is the case "volume of the union of the boxes clipped to Γ equals vol(Γ)", and a clipped box costs one query, so the bound carries over to the measure problem. ∎

With Theorems 3 and 7, the quantum time complexity of coverage is Θ̃(n) for d = 2 and d = 3, and lies between Ω(n) and n·2^{O(√log n)}·QW for d = 4.

### Proposition 6 (conditional lower bounds for 5 ≤ d ≤ 7)

**Hypothesis 6 (quantum 3-uniform hyperclique).** For K ≥ 4 and ε > 0, no quantum algorithm with oracle access to the hyperedges of a K-partite 3-uniform hypergraph with n vertices per part decides whether it contains a K-hyperclique in time O(n^{K/2 − ε}).

Brute-force search over K-tuples by amplitude amplification takes time Õ(n^{K/2}). If a (d, K, α) prefix covering design exists [3] and Hypothesis 6 holds for this K, then Klee's coverage in R^d with N boxes has no quantum algorithm with box-oracle access in time O(N^{K/(2α) − ε}). The designs of [3] give exponents 10/9 for d = 5, 9/7 for d = 6 and 3/2 for d = 7.

*Proof.* The reduction of [3, Proposition 17] maps a K-partite 3-uniform hypergraph to N = O(n^α) boxes such that the base box is uncovered if and only if the hypergraph has a K-hyperclique. Each box index determines a triple of parts with an assignment of vertices, or a consistency box; the box is computed with at most one hyperedge query and O(1) arithmetic on indices, and a triple that is a hyperedge gives an empty box. So a coverage algorithm with time T(N) yields a hyperclique algorithm with time Õ(T(O(n^α))), and T(N) = O(N^{K/(2α) − ε}) would contradict Hypothesis 6. The exponents are γ_d/2 with the values of γ_d in [3, Table 1]. ∎

### Theorem 7 (subpolynomial overhead)

For every d ≥ 4, Klee's coverage in R^d can be decided in quantum time n^{d/4}·2^{O(√log n)}·QW, where QW = QW_{N(n)} for a memory of polynomial size N(n). For d = 4 this is n·2^{O(√log n)}·QW.

*Proof.* Run the algorithm of Theorem 3 with h depending on the budget: h(ℓ) = 2^{⌈√(log ℓ)⌉}, logarithms to base 2. Theorem 23 of [1] is stated for functions h(ℓ) and m(ℓ) of the length, and its constant c does not depend on h: Corollary 3 of [1] bounds the time of the search by O(√J (log J + τ) + log² J·τ) with a constant that does not depend on the subroutine, and log² J ≤ C√J for all J ≥ 1 with an absolute constant C.

*Weights.* An instance of budget ℓ uses the weights with base h(ℓ). A child has budget ℓ' = ⌈ℓ/h(ℓ)^{2/d}⌉ ≤ ℓ, so h(ℓ') ≤ h(ℓ), and since every exponent (i + j)/d is positive, its weight with base h(ℓ') is at most its weight with base h(ℓ), which is at most ℓ/h(ℓ)^{2/d} ≤ ℓ' by Lemma 2. So the invariant |a| ≤ w(a) ≤ ℓ of Theorem 3 holds at every level. Since m = h^{2/d} ≥ 2^{2/d}, the budget decreases as long as ℓ exceeds a constant ℓ_d depending only on d; instances with ℓ ≤ ℓ_d have at most ℓ_d boxes and are solved directly. The initial budget is the least ℓ_0 with ℓ_0 ≥ 2d(d − 1)h(ℓ_0)² n, so ℓ_0 = n·2^{O(√log n)}.

*Depth.* Write ℓ_0 > ℓ_1 > ... for the budgets along a branch and h_i = h(ℓ_i). Since ⌈x⌉ ≤ 2x for x ≥ 1, log ℓ_{i+1} ≤ log ℓ_i − (2/d)√(log ℓ_i) + 1. While log ℓ_i ≥ d², the decrease is at least (1/d)√(log ℓ_i), so √(log ℓ_i) drops by at least 1/(2d) per level and this phase has at most 2d√(log ℓ_0) levels. Afterwards h_i ≥ 2 and ℓ_i ≤ 2^{d²}, and O(d³) further levels reach ℓ_d. Hence the depth is D = O(d√log n + d³).

*Time.* From ℓ_{i} ≤ 2^{i} ℓ_0 / ∏_{j<i} h_j^{2/d} we get ∏_{j<i} √h_j ≤ (2^{i} ℓ_0/ℓ_i)^{d/4}. Level i consists of ∏_{j<i} c√h_j nested calls, each with a create step of time O(h_i d ℓ_i·QW), so it costs at most c^i 2^{id/4} ℓ_0^{d/4} ℓ_i^{1−d/4}·O(h_i d·QW) ≤ (2^{d/4}c)^i·O(h_0 d ℓ_0^{d/4}·QW), using ℓ_i^{1−d/4} ≤ 1 for d ≥ 4 and h_i ≤ h_0. The leaves cost at most (2^{d/4}c)^D ℓ_0^{d/4}·O(QW), and the log h terms are smaller. Summing over the D + 1 levels gives O(D (2^{d/4}c)^D h_0 d ℓ_0^{d/4}·QW) = n^{d/4}·2^{O(√log n)}·QW for fixed d. The preprocessing costs O(n log n·QW).

*Memory.* The memory of Theorem 23 satisfies N(ℓ) ≤ 2(h(ℓ) + 1)·max(ℓ, N(ℓ')), so N(ℓ_0) ≤ ℓ_0 ∏_{i ≤ D} 4h_i ≤ 4^{D+1} ℓ_0 (2^{D} ℓ_0)^{d/2}, which is polynomial in n. ∎

### Proposition 8 (a Max-3-SAT form of Hypothesis 6)

**Hypothesis 8 (quantum Max-3-SAT on dense formulas).** For every ε > 0, no quantum algorithm decides, given a 3-CNF formula with n variables and m ≥ n^{3/2} clauses and an integer t, whether some assignment satisfies at least t clauses, in time O(2^{(1/2 − ε)n}·poly(m)).

Amplitude amplification over all assignments takes time 2^{n/2}·poly(m). Hypothesis 8 implies Hypothesis 6 for every K ≥ 4. Hence, under Hypothesis 8, Klee's coverage in R^5, R^6 and R^7 with N boxes needs quantum time N^{10/9 − o(1)}, N^{9/7 − o(1)} and N^{3/2 − o(1)}.

*Proof.* This is the reduction from Max-3-SAT to 3-uniform hyperclique of [8, 9], run with amplitude amplification. Split the variables into K groups of at most ⌈n/K⌉ variables; part g of the hypergraph has as vertices the assignments of group g, so it has N ≤ 2^{⌈n/K⌉} vertices. Assign every clause to a triple T of groups that contains its variables, and let m_T be the number of clauses assigned to T. For every vector (t_T) with 0 ≤ t_T ≤ m_T and Σ_T t_T ≥ t, let the hyperedges on the parts of T be the triples of partial assignments that satisfy exactly t_T of the clauses assigned to T; a hyperedge query takes poly(m) time. Some assignment satisfies at least t clauses if and only if one of these hypergraphs has a K-hyperclique. There are at most (m + 1)^{C(K,3)} vectors. If K-hyperclique could be decided in time O(N^{K/2 − ε}), search over the vectors with a bounded-error oracle [5] would decide the formula in time O((m + 1)^{C(K,3)}·2^{(n/K + 1)(K/2 − ε)}·poly(m)) = O(2^{(1/2 − ε/K)n}·poly(m)), also on formulas with m ≥ n^{3/2}, contrary to Hypothesis 8. The bounds for coverage follow from Proposition 6. ∎

### Proposition 9 (Klee's measure in R^3)

**Hypothesis 9 (quantum hyperclique counting).** For every K ≥ 4 and ε > 0, no quantum algorithm with oracle access to the hyperedges of a K-partite 3-uniform hypergraph with n vertices per part computes the number of its K-hypercliques in time O(n^{K − ε}).

Enumeration of all K-tuples takes time n^K. The classical analogue of Hypothesis 9 follows from the 3-uniform hyperclique hypothesis [3, 8], since a count decides existence.

Under Hypothesis 9, for every ε > 0, Klee's measure problem in R^d with N boxes has no quantum algorithm with box-oracle access in time O(N^{γ_d − ε}). In particular, it needs time N^{3/2 − o(1)} in R^3, which matches the classical O(n^{3/2}) [2], and N^{40/21 − o(1)} in R^4 and N^{20/9 − o(1)} in R^5.

*Proof.* In the reduction of [3, Proposition 17] all sequences of the design may be taken of the same length α [3, Observation 18]; the base box is [0, U)^d with U = n^α, and every box is a union of unit cells. Every element of [K] lies in some triple and so occurs in the design. Hence the unit cells that no consistency box covers correspond one to one to the maps f: [K] → [n], and such a cell is uncovered if and only if f picks a K-hyperclique. So the volume of the union is U^d minus the number of K-hypercliques. Boxes are computed as in the proof of Proposition 6, so a measure algorithm with time T(N) counts K-hypercliques in time Õ(T(O(n^α))), and T(N) = O(N^{K/α − ε}) would contradict Hypothesis 9. Designs with K/α > γ_d − ε exist by the definition of γ_d; for d = 3 the designs (3, 3g, 2g + 1) of [3] give K/α = 3g/(2g + 1) → 3/2. ∎

## Scope

- For d = 4 the upper bound n·2^{O(√log n)}·QW and the lower bound Ω(n) differ by a factor 2^{O(√log n)}.
- For 5 ≤ d ≤ 7 the upper bounds n^{d/4}·2^{O(√log n)} lie above the unconditional lower bound Ω(n), and above the conditional bounds of Propositions 6 and 8 by factors n^{5/36}, n^{3/14} and n^{1/4}, times 2^{O(√log n)}.
- The time bounds hold in the QRAG model of [1] and use quantum writes to memory in superposition. Hypotheses 6, 8 and 9 are stated here; to our knowledge they have not been studied. Propositions 6, 8 and 9 are conditional on them.
- The depth problem (a point covered by the most boxes) is not covered. For Klee's measure problem in R^d with d ≥ 4, the gap between the classical upper bound and the conditional bound of Proposition 9 stays open.

## Checks

- [sim/klee_linear_create.py](sim/klee_linear_create.py) implements Theorem 1 and Lemma 2 in rank space and the full recursion classically. On 4000 random instances in d = 2, 3, 4 it asserts that the slab closure agrees with the naive repeated elimination and with brute-force coverage, that no slab is left, that every simplified instance has at most w(a) boxes, that w(a^{(k)}) ≤ w(a)/h^{2/d} after every cut (h ∈ {2, 4, 9}), and that the recursion decides coverage correctly. On a family in which 2m eliminations must happen one after another (m up to 16000, boxes in random order) it asserts the operation bound of Theorem 1.
- [sim/klee_slab_cascade.py](sim/klee_slab_cascade.py) compares the pointer form of the slab closure with the naive fixpoint on 3000 random instances.
- [sim/klee_bounds.py](sim/klee_bounds.py) computes the exponent α(h) of Theorem 3, the exponents of the table, and checks the reduction of Theorem 5, the reduction from d-clique (one box per pair of coordinates and non-edge) for d = 3, 4, and the prefix covering designs (3, 3g, 2g + 1) and (d, d + 1, 3) of [3] against their definition.

- [sim/klee_followup.py](sim/klee_followup.py) evaluates the recurrence of Theorem 7 with h chosen per level for 4 ≤ d ≤ 7 and n up to 2^{4096} and asserts that the overhead over n^{max(1, d/4)} is at most 2^{K_d √log n} with K_d not growing in n, while a constant h leaves a factor n^ε. It checks the reduction of Proposition 8 by brute force on random formulas (K = 4, thresholds at and above the optimum), and for the prefix covering designs (d, d + 1, 3), d = 3, 4, that the number of uncovered unit cells equals the number of K-hypercliques on random hypergraphs (Proposition 9).

## Lean

The library `KleeCoverage` in `lean/` (Lean v4.36.0-rc1, Mathlib d875a8de) uses only the axioms propext, Classical.choice and Quot.sound (`lean/axioms.txt`).

- Theorem 1: boxes are half-open integer boxes in rank space in any dimension `d`, and `Reach` is any sequence of slab eliminations. `inv_elim` and `reach_inv` keep the invariant that every base cell outside the alive product is covered. `closure_unique` (with `terminal_sub_reach`) shows that the result does not depend on the order of the eliminations, `covered_iff_closure` and `covered_of_empty` give the two outcomes, and `coversDim_iff_minmax` is the test lo_k ≤ L_k, hi_k ≥ R_k + 1. For the gluing map P_k, `mem_glue`, `gcell_surj` and `glue_covered_iff` show that coverage is preserved, `slab_closure_correct` combines the steps, and `no_slab_left` shows that in a terminal state every glued box that is a slab is empty.
- Lemma 2: `rename_axis1` and `rename_other` give the factors h^{(d−2)/d} and h^{−2/d} of the cyclic renaming, and `create_bound_sum` gives w(a^{(k)}) ≤ w(a)/h^{2/d} for every piece whose faces orthogonal to axis 1 weigh at most W/h. `faceWt_ge_one`, `card_le_weight`, `faceWt_le_sq`, `face_count` and `weight_le_init` give |a| ≤ w(a) ≤ 2d(d − 1)h²n.
- Theorem 3: `alpha_eq`, `alpha_lt_one` and `alpha_le` give α(h) = d/4 + (d/2)·log c/log h and its two bounds. `rec_unroll`, `rec_linear` and `rec_super` solve T(k + 1) ≤ a·T(k) + B·m^{k+1} on the levels ℓ = m^k: O(ℓ) for a < m and O(ℓ^{log a/log m}) for a > m.
- Theorem 7: `budget_log_step` gives log ℓ' ≤ log ℓ − (2/d)√(log ℓ) + 1, and `sqrt_drop`, `depth_bound` and `depth_count` bound the first phase by 2d√(log ℓ_0) levels. `budget_prod` and `prod_sqrt_bound` give ∏_{j<i} √h_j ≤ (2^i ℓ_0/ℓ_i)^{d/4}, `level_cost` bounds the cost of a level for d ≥ 4, `overhead_shape` gives q^D ≤ 2^{log q·(a√L + b)} for D ≤ a√L + b, and `weight_base_mono` is the change of base.
- Remark 4: `heavy_face` gives the weight h^{2−1/d}, `kappa_ge` forces κ ≥ h^{2−1/d}, and `shrink_lt_one` shows h^{2/d}/κ < 1 for d ≥ 2 and h > 1. For the repair, `child_budget` passes w ≤ ℓ to the child budget ⌈ℓ/m⌉, and `budget_lt` shows ⌈ℓ/m⌉ < ℓ for m > 1 and ℓ > m/(m − 1).
- Theorem 5: `covered_iff_surjective` shows in ℝ^d that the base box is covered if and only if f is surjective, and `coverage_query_lb` derives Ω(N) box queries.
- Assuming: `SurjectivityLB`, the Ω(n) quantum query bound for Surjectivity of [4], and `SimulationPrinciple`, the simulation of one query to σ ∘ f by two queries to f, both as hypotheses of `coverage_query_lb`.
- Non-vacuity:
  - `example_reach` runs an elimination into a terminal state with an empty alive set, and `example_covered` and `example_not_covered` give a covered and an uncovered instance.
  - `embed_example` and `embed_example_covered` give an uncovered and a covered embedded instance.
  - `query_hyps_satisfiable` shows that the two query hypotheses hold together.

**Not formalized:** Theorems 1, 3, 5 and 7, Lemma 2, Remark 4 and Propositions 6, 8 and 9 are Claims. Lean checks the correctness of the slab closure and the arithmetic listed above. On paper only: the pointer algorithm and its time O(d(n + ΣG_k)), the conversion to rank space, the geometry of the create step (the greedy cut, and that clipping, slab elimination and gluing only delete faces), the framework of Theorem 23 of [1] and the assembly of the time bounds, the initial budget and the memory bound of Theorem 7, the transfer of Theorem 5 to Klee's measure problem, and Propositions 6, 8 and 9.

## References

1. J. Allcock, J. Bao, A. Belovs, T. Lee, M. Santha. On the quantum time complexity of divide and conquer. ICALP 2025. arXiv:2311.16401.
2. T. M. Chan. Klee's measure problem made easy. FOCS 2013.
3. E. Gorbachev, M. Künnemann. Combinatorial designs meet hypercliques: higher lower bounds for Klee's measure problem and related problems in dimensions d ≥ 4. arXiv:2303.08612.
4. P. Beame, W. Machmouchi. The quantum query complexity of AC0. Quantum Information and Computation (2012). arXiv:1008.2422.
5. P. Høyer, M. Mosca, R. de Wolf. Quantum search on bounded-error inputs. ICALP 2003.
6. V. Klee. Can the measure of ∪[a_i, b_i] be computed in less than O(n log n) steps? American Mathematical Monthly 84(4) (1977).
7. M. Künnemann. A tight (non-combinatorial) conditional lower bound for Klee's measure problem in 3D. FOCS 2022.
8. A. Lincoln, V. Vassilevska Williams, R. Williams. Tight hardness for shortest cycles and paths in sparse graphs. SODA 2018.
9. A. Abboud, K. Bringmann, H. Dell, J. Nederlof. More consequences of falsifying SETH and the orthogonal vectors conjecture. STOC 2018.
