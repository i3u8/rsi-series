# Quantum cut queries on directed graphs

Written 1 Dec 2026.

An unknown simple directed graph G = (V, A) has n vertices and m arcs; pairs of opposite arcs are allowed, loops are not. A cut query on S ⊆ V returns c(S), the number of arcs from S to V ∖ S. Classically, s-t reachability needs Ω(n) cut queries [1]. It can be decided with O(n^{9/5} log n) deterministic queries, which also give single-source reachability, the strongly connected components and a minimum s-t cut [2], and with Õ(n^{5/3}) randomized queries [3]. On acyclic graphs, single-source reachability and a topological order take O(n log³ n) queries, and so does deciding whether any directed graph has a cycle [1]. Reconstruction of the whole graph takes O(n²/log n) queries [2]. For undirected graphs, quantum algorithms find the connected components with O(log⁶ n) cut queries and learn a graph with Õ(√m) cut queries, and any graph exactly with O(n) [4]; a spanning forest takes O(log⁵ n) [5]. Cut queries determine a directed graph only up to the reversal of directed cycles, and graphs with the same underlying undirected graph and the same imbalances are the starting point of [3]. To our knowledge, no quantum bounds for cut queries on directed graphs have been stated.

**Model.** The quantum oracle is |S⟩|b⟩ ↦ |S⟩|b + c(S) mod K⟩ with K > n², at unit cost per query. Write U = A + Aᵀ for the symmetric matrix with entries in {0, 1, 2}, cut_U(S) = Σ_{u∈S, v∉S} U_uv, U(X, Y) = Σ_{x∈X, y∈Y} U_xy, δ(v) = out(v) − in(v) and δ(S) = Σ_{v∈S} δ(v). Δ is the largest total degree out(v) + in(v). The bounds count queries only.

## Results

| Problem | Classical | Quantum |
|---|---|---|
| s-t reachability, SCCs, minimum s-t cut | Ω(n) [1]; O(n^{9/5} log n) [2], Õ(n^{5/3}) [3] | O(min{√m log³ n, n}), exact (Corollary 3) |
| s-t reachability, Δ = O(1) | Ω(n/log n) (Theorem 5) | O(log³ n) (Corollary 3) |
| s-t reachability, m = O(n) | Ω(n/log n) (Theorem 5) | O(√n log³ n) (Corollary 3) |
| Topological order of an acyclic graph, cycle detection | O(n log³ n) [1] | O(min{√m log³ n, n}) (Corollary 3) |
| All-pairs reachability | Ω(m/log m) (Theorem 4), O(n²/log n) [2] | O(min{√m log³ n, n}), and Ω(√m) for log² n ≤ m ≤ n²/4; Θ(n) on dense graphs (Theorem 4) |

### Theorem 1 (what cut queries determine)

Theorem 1 is the starting point of [3]; a short proof is included for completeness.

(a) 2c(S) = cut_U(S) + δ(S) for every S ⊆ V.

(b) Two directed graphs G₁, G₂ on V have the same cut function if and only if they have the same pair (U, δ), and then G₂ arises from G₁ by reversing a set of arc-disjoint directed cycles of G₁ that use no pair of opposite arcs.

(c) The reachability relation, the strongly connected components, acyclicity and the minimum directed s-t cut and global cut values are the same for G₁ and G₂. An acyclic graph is the only graph with its cut function.

*Proof.* (a) Arcs inside S or inside V ∖ S contribute to neither side. An arc from S to V ∖ S contributes 1 to cut_U(S) and +1 to δ(S); an arc from V ∖ S to S contributes 1 and −1. So cut_U(S) = c(S) + c(V ∖ S) and δ(S) = c(S) − c(V ∖ S), and adding gives (a).

(b) By the two identities in (a), the cut function determines cut_U and δ(S) for all S, hence δ(v) = δ({v}) and U_uv = (cut_U({u}) + cut_U({v}) − cut_U({u, v}))/2. Conversely (U, δ) determines c by (a). Now let G₁ and G₂ have the same (U, δ). Entries U_uv = 2 are pairs of opposite arcs in both graphs, and entries U_uv = 1 are single arcs whose direction may differ. Let D be the set of single arcs of G₁ whose direction differs in G₂. At every vertex v, the arcs outside D are the same in both graphs, and reversing the arcs of D changes δ(v) by 2(in_D(v) − out_D(v)). Since δ is the same, in_D(v) = out_D(v) at every vertex, so D is balanced and splits into arc-disjoint directed cycles of G₁. Reversing them gives G₂. Reversing a set of such cycles keeps U and δ, which gives the converse.

(c) Reversing one directed cycle C keeps its vertex set strongly connected through the reversed arcs. Any walk in the old graph that uses an arc of C can be rerouted around the reversed cycle, so every vertex keeps the set of vertices it reaches, and the claim follows by reversing the cycles of (b) one at a time. The cut values are functions of c. An acyclic graph has no directed cycle to reverse, so by (b) no other graph has its cut function. ∎

### Theorem 2 (exact learning of the cut function)

There is an exact quantum algorithm that learns U and δ, and hence the cut function, with at most

⌈log₂ n⌉ (2 + 2t₀)(2 + 8L) + 4L = O(√m log³ n)

cut queries, where t₀ = ⌈2(⌊√m⌋ + 1) log₂(5n)⌉ + 1 and L = ⌈log₂(2n + 1)⌉. With t₀ = ⌈2Δ log₂(5n)⌉ + 1, the same procedure without its second phase needs O(Δ log³ n) queries.

The learning of U follows [4], where graphs with weights in {0, ..., M − 1} are learned from cut queries: exactly with 3n⌈log₂ M⌉ queries (Theorem 28 of [4]), and with Õ(√m) queries and bounded error (Theorem 30 of [4]). With M = 3, each undirected value cut_U(S) = c(S) + c(V ∖ S) accumulated from two directed queries, and Step 2 below for δ, this learns the cut function exactly with 12n + 4L = O(n) directed queries, and with Õ(√m log² n) queries and bounded error. The proof below gives an exact version at Õ(√m).

*Proof.* **Step 1 (learning a modular function).** Let B ⊆ V and let f(X) = Σ_{x∈X} a_x for X ⊆ B with integers a_x ∈ [0, M], where f(X) can be computed from k cut queries. Suppose a mod 2^ℓ is known, call it r. Then g(X) = ((f(X) − Σ_{x∈X} r_x)/2^ℓ) mod 2 = Σ_{x∈X} bit_ℓ(a_x) mod 2 is linear over GF(2) in the indicator vector of X. The phase oracle (−1)^{g(X)} costs 2k cut queries (compute the k values, apply the phase, uncompute), and the algorithm of [6] returns all bits bit_ℓ(a_x) with certainty from one such phase query. Repeating for ℓ = 0, ..., ⌈log₂(M + 1)⌉ − 1 learns a exactly.

**Step 2 (δ).** f(X) = c(X) − c(V ∖ X) + (n − 1)|X| = Σ_{x∈X} (δ(x) + n − 1) has coefficients in [0, 2n − 2] and k = 2, so δ costs at most 4L queries.

**Step 3 (neighbour counts).** For disjoint A, B ⊆ V and X ⊆ B, U(X, A) = (cut_U(X) + cut_U(A) − cut_U(X ∪ A))/2. Compute cut_U(A) once with 2 classical queries. Then f(X) = U(X, A) = Σ_{x∈X} U(x, A) needs 4 queries, and its coefficients lie in [0, 2|A|] ⊆ [0, 2n]. So the vector (U(x, A))_{x∈B} costs at most 2 + 8L queries. Call this a count run.

**Step 4 (bipartite pieces).** For i = 1, ..., ⌈log₂ n⌉ let P_i be the vertices whose index has bit i equal to 0 and Q_i the others. Every pair of distinct vertices is split by some i, so U is known once every bipartite piece H_i = U[P_i, Q_i] is known.

**Step 5 (one piece).** Fix H = U[P, Q]. Two count runs give deg_H(q) = U(q, P) for q ∈ Q and deg_H(p) for p ∈ P. Let m_H = Σ_q deg_H(q) ≤ m and d = ⌈√m_H⌉ ≤ ⌊√m⌋ + 1.

*Coin weighing.* Let z ∈ {−2, ..., 2}^P be nonzero with at most 2d nonzero entries, and let R ⊆ P be uniformly random. Fix a coordinate p with z_p ≠ 0 and condition on R ∖ {p}: at most one of the two choices for p makes Σ_{p'∈R} z_{p'} = 0, so this has probability at most 1/2. There are fewer than (5n)^{2d} such z, so t₀ independent sets fail for some z with probability below (5n)^{2d} 2^{−t₀} < 1. Hence there is a fixed family R_1, ..., R_{t₀} ⊆ P such that w ↦ (Σ_{p∈R_j} w_p)_j is injective on vectors w ∈ {0, 1, 2}^P with at most d nonzero entries. The algorithm fixes such a family in advance; this needs no queries.

*Low degrees.* One count run with A = R_j and B = Q gives U(q, R_j) for all q ∈ Q at once, so t₀ runs give the full measurement vector of every row (U_qp)_{p∈P}. For q with deg_H(q) ≤ d the row has at most d nonzero entries and is decoded uniquely.

*High degrees.* Let Q' = {q : deg_H(q) > d}. Then |Q'| d < m_H, so |Q'| < √m_H ≤ d, and every p ∈ P has at most d neighbours in Q'. A family as above on Q' and t₀ count runs with A ⊆ Q' and B = P decode every row (U_pq)_{q∈Q'}.

**Count.** Each piece costs at most 2 + 2t₀ count runs, so the total is at most ⌈log₂ n⌉ (2 + 2t₀)(2 + 8L) + 4L. With d = max_q deg_H(q) ≤ Δ in place of ⌈√m_H⌉, every q is in the low case and the second phase is empty. ∎

### Corollary 3 (directed problems)

s-t, single-source and all-pairs reachability, the strongly connected components, strong connectivity, acyclicity, a topological order and the whole graph when it is acyclic, and the minimum directed s-t cut and the minimum directed cut (values and a minimizing set) can all be computed exactly with O(min{√m log³ n, Δ log³ n, n}) quantum cut queries.

*Proof.* Theorem 2, or the O(n) exact learner of [4] described after it, gives (U, δ), hence c. A graph with this pair is found by one flow computation: orient the entries U_uv = 1 arbitrarily, and reverse the arcs that carry flow in a flow from the vertices whose imbalance is too large to those whose imbalance is too small, along the current arcs with unit capacities. Such a flow exists because the true graph is one solution. By Theorem 1(c) the listed quantities of this graph are those of G, and the cut values are read off c directly. ∎

**Remark.** If U is known in advance, for example for tournaments, where U_uv = 1 for all u ≠ v, every quantity of Theorem 1(c) depends only on δ and costs 4⌈log₂(2n − 1)⌉ = O(log n) queries by Step 2.

### Theorem 4 (all-pairs reachability)

For all n ≥ 2 and log² n ≤ m ≤ n²/4, every bounded-error quantum algorithm that outputs the reachability relation of directed graphs on n vertices with at most m arcs needs Ω(√m) cut queries in the worst case. Every classical randomized algorithm needs Ω(m/log m). So the quantum complexity of all-pairs reachability is Θ̃(√m) in the worst case for m ≥ log² n, and Θ(n) for m = Θ(n²).

*Proof.* Let k = ⌊√m⌋ ≤ n/2, fix disjoint L, R ⊆ V with |L| = |R| = k, and for y ∈ {0, 1}^{L×R} let G_y have the arcs ℓ → r with y_{ℓr} = 1 and no other arcs. G_y has at most m arcs, and its reachability relation contains ℓ → r exactly when y_{ℓr} = 1, so the output determines y.

*Quantum.* Take inputs x, y ∈ {0, 1}^{k²} of the inner product function IP(x, y) = Σ x_i y_i mod 2, Alice holding x and Bob holding y. Alice runs a T-query algorithm on G_y. The value c(S) depends only on S ∩ (L ∪ R) and lies in [0, k²], so for each query Alice sends Bob the 2k qubits of S on L ∪ R and the answer register of ⌈log₂ K⌉ = O(log n) qubits, Bob applies the oracle of G_y and sends them back. Alice learns y with probability at least 2/3 and outputs IP(x, y), using 2T(2k + ⌈log₂ K⌉) qubits of communication. The bounded-error quantum communication complexity of IP on k² bits is Ω(k²) [7], so T = Ω(k²/(k + log n)), which is Ω(k) = Ω(√m) since k ≥ log n.

*Classical.* Each answer is one of k² + 1 values, so a T-query randomized algorithm that outputs y with probability at least 2/3 gives, by Fano's inequality, T log₂(k² + 1) ≥ (2/3)k² − 1. Hence T = Ω(k²/log k) = Ω(m/log m).

The upper bounds are Corollary 3 and [2]; for m = Θ(n²) the quantum bounds are Ω(n) and O(n). ∎

The same family shows that learning the cut function needs Ω(√m) quantum queries, as for undirected graphs in [4].

### Theorem 5 (bounded degree)

Every classical randomized algorithm that decides s-t reachability with error at most 1/3 needs Ω(n/log n) cut queries, already on acyclic graphs with Δ ≤ 3 and fewer than 3n arcs. By Corollary 3, O(log³ n) quantum queries suffice on all graphs with Δ = O(1).

*Proof.* Let N be a power of 2. Take a complete binary out-tree from s with leaves l_1, ..., l_N (arcs directed away from s), a complete binary in-tree into t with leaves r_1, ..., r_N (arcs directed towards t), and vertices v_1, ..., v_N; so n = 5N − 2. For X, Y ⊆ [N] add the arcs l_i → v_i for i ∈ X and v_i → r_i for i ∈ Y. The graph is acyclic, every vertex has total degree at most 3, and s reaches t if and only if X ∩ Y ≠ ∅, since every path from s to t passes through some l_i → v_i → r_i. Every cut value splits as c(S) = c_T(S) + c_X(S) + c_Y(S) over the fixed tree arcs, the arcs of X and the arcs of Y. If Alice holds X and Bob holds Y, a query costs O(log n) bits of communication (each sends their part of the value), so a T-query randomized algorithm gives a public-coin protocol for set disjointness on N bits with O(T log n) bits. Disjointness needs Ω(N) bits [8, 9], so T = Ω(N/log n) = Ω(n/log n). ∎

## Scope

- For s-t reachability, strong connectivity and the strongly connected components of dense graphs, the exact quantum bound O(n) is below the classical upper bounds, but it is open whether o(n) quantum queries suffice, and no quantum lower bound beyond the trivial one is known for these problems. The lower bound of Theorem 4 is for the all-pairs relation.
- Cut queries determine a directed graph only up to the reversal of directed cycles (Theorem 1), so learning means learning (U, δ), and a graph is recovered exactly only when it is acyclic.
- The algorithms of Theorem 2 and Corollary 3 are exact. They are not efficient in time: decoding and the choice of the families R_j are done by exhaustive search, and the bounds count queries only.

## Checks

[sim/dircut_check.py](sim/dircut_check.py) asserts:
- the identity of Theorem 1(a) on 300 random directed graphs with n ≤ 9;
- over all 2²⁰ directed graphs on 5 vertices, that the cut function and (U, δ) determine each other, that the reachability relation is constant on each of the 882 819 classes, and that each of the 29 281 acyclic graphs is alone in its class;
- the learner of Theorem 2 on 40 random graphs with n ≤ 12, with the algorithm of [6] simulated as a state vector: every outcome has probability 1, U and δ are recovered exactly, the coin-weighing families are injective, and the number of queries is at most the bound of Theorem 2;
- for the graph built from (U, δ) by a flow as in Corollary 3, the same reachability relation and strongly connected components as the original graph;
- the gadget of Theorem 5: acyclic, Δ ≤ 3, s reaches t if and only if X ∩ Y ≠ ∅, and the cut values split into the three parts.

**Not formalized:** Theorems 1, 2, 4 and 5 and Corollary 3 are Claims.

## References

1. S. Khanna, A. Putterman, J. Song. Reachability in directed acyclic graphs with near-linear cut queries. arXiv:2607.21390.
2. B. Bals, M. Tinca, Y. Nazari. Reachability with subquadratic cut queries on directed graphs. arXiv:2607.26630.
3. H. Fleischmann, S. Mukhopadhyay, S. Sanyal. A simple subquadratic cut query protocol for directed reachability. arXiv:2611.06906.
4. T. Lee, M. Santha, S. Zhang. Quantum algorithms for graph problems with cut queries. arXiv:2007.08285.
5. A. Auza, T. Lee. On the query complexity of connectivity with global queries. arXiv:2109.02115.
6. E. Bernstein, U. Vazirani. Quantum complexity theory. SIAM Journal on Computing 26 (1997).
7. I. Kremer. Quantum communication. Master's thesis, The Hebrew University of Jerusalem, 1995.
8. B. Kalyanasundaram, G. Schnitger. The probabilistic communication complexity of set intersection. SIAM Journal on Discrete Mathematics 5 (1992).
9. A. A. Razborov. On the distributional complexity of disjointness. Theoretical Computer Science 106 (1992).
