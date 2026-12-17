# Quantum exact Bin Packing below 2^n

Written 1 Dec 2026.

Bin Packing gets n items with integer sizes 1 ≤ s_i ≤ C and asks for the least number of bins of capacity C that hold all items, or whether k bins suffice. Classically it can be solved in O*(2^n) time by inclusion and exclusion over set partitions [1], and to our knowledge no algorithm in time O((2 − ε)^n) is known for the general problem. For a fixed number m of bins, randomized time O(2^{(1 − σ_m)n}) with a very small σ_m > 0 is known [2]. Quantum dynamic programming over subsets with precomputed tables gives O*(1.817^n) for vertex ordering problems and paths in the hypercube [3]. In Bin Packing the cost of an item depends on the load of the open bin, that is, on the whole history, so the problem does not have that form directly. A next-fit dynamic program with a lexicographic state removes this obstacle.

**Model.** Time counts quantum gates and classical operations, and an algorithm must answer correctly with probability at least 2/3. Theorem 1 uses quantum random access to classical memory (QRACM): a classical table is written once by a classical computation and then read in superposition, each read costing polylog of the table size. Corollary 2 and Theorem 3 use the stronger writable QRAM (QRAQM) of [4, 8], whose cells serve as reversible quantum workspace, with unit cost per access up to polynomial factors. Polynomial factors in n and log C are hidden in O*.

## Results

| Problem | Previous best bound | Quantum bound |
|---|---|---|
| Bin Packing, QRACM | O*(2^n) classical [1] | O(1.78659^n poly(n, log C)) time, table of 1.78657^n entries (Theorem 1) |
| Bin Packing, writable QRAM | O*(2^n) classical [1] | O*(1.74685^n) time, table of 1.74681^n entries, O*(1.40155^n) writable QRAM (Theorem 3) |
| Bin Packing, writable QRAM, total space O(1.430^n) | O*(2^n) classical [1] | O(1.784^n) time, O(1.430^n) QRAM, implied by [4] (Corollary 2) |
| Bin Packing, QRACM, small capacity C | O*(2^n) classical [1] | O*(C · 1.7274^n) time, implied by [11] (Theorem 3.6 and Observation 3.7 there, with junction state (bin, load) of Lemma 1) |
| Q‖C_max, R‖C_max and restricted assignment with m machines in the input; Multiple Knapsack with K knapsacks; packing into K bins of given capacities; QRACM | O*(2^n) classical [1]; O*(m^{n/2}) quantum for R‖C_max [12] | O(1.78659^n poly(n, K, log C_max)) time, table of 2(K + 1) · 1.78657^n entries (Theorem 4, Corollary 6) |
| The same problems, writable QRAM | O*(2^n) classical [1]; O*(m^{n/2}) quantum for R‖C_max [12] | O*(1.74685^n · poly(K)) time, table of 2(K + 1) · 1.74681^n entries, O*(1.40155^n) writable QRAM (Theorem 5, Corollary 6) |
| Bin Packing with at most k items per bin, QRACM | O*(2^n) classical [1] | O(1.78659^n poly(n, log C)) time (Theorem 7) |
| Vector Bin Packing in fixed dimension d, capacities C_2, ..., C_d of all coordinates but the first at most poly(n), QRACM | O*(2^n) classical [1] | O(1.78659^n poly(n, log C_1)) time (Theorem 7) |
| Problems of Theorems 4 and 5, QRACM, N = Σ_j (C_j + 1) bin states | O*(2^n) classical [1] | O*(N · 1.7274^n) time, implied by [11] (Properties 3.1 and 3.3, Theorem 3.6 and Observation 3.7 there, with junction state (bin, load) of Lemma 8) |

Theorems 1 and 3 are the fastest known for large capacities: Theorem 1 for C ≥ 1.079^n and Theorem 3 for C ≥ 1.022^n, up to polynomial factors. For smaller C the bound implied by [11] is faster.

Theorems 4 and 5 are the fastest known for large capacities: Theorem 4 for N ≥ 1.079^n and Theorem 5 for N ≥ 1.022^n, up to polynomial factors. For smaller N the bound implied by [11] is faster. P‖C_max with m machines is Bin Packing with m bins of capacity T, so Theorems 1 and 3 apply to it directly by binary search on T.

Theorem 1 is the bound with read-only classical memory. With writable QRAM, Theorem 3 is faster, and Corollary 2 uses less total space.

### The next-fit dynamic program

A state is a pair (b, l): b bins are open so far and the last one holds load l. The start state is (0, C), meaning that no bin is open. States are compared lexicographically, and one item of size s acts by

  ext((b, l), s) = (b, l + s) if l + s ≤ C, and (b + 1, s) otherwise.

For a set W of items and a state σ, let Ext_W(σ) be the lexicographic minimum of the final state of next fit from σ over all orders of W, and dp(X) = Ext_X((0, C)). Let OPT(X) be the least number of bins for X, and m_X the least load of a bin over all packings of X into OPT(X) bins.

**Lemma 1.** (a) σ ≤ σ′ implies ext(σ, s) ≤ ext(σ′, s). (b) dp(X) = min_{i ∈ X} ext(dp(X − i), s_i), and for every 0 ≤ p ≤ |X|, Ext_X(σ) = min_{Y ⊆ X, |Y| = p} Ext_{X∖Y}(Ext_Y(σ)). (c) dp(X) = (OPT(X), m_X) for nonempty X.

*Proof.* (a) If b = b′ then l ≤ l′, and an item that fits after l′ also fits after l. If b < b′, the image of σ has first entry at most b + 1 ≤ b′; when b + 1 = b′ it is (b′, s), which is at most both (b′, l′ + s) and (b′ + 1, s). (b) Split each order after p items. By (a), next fit is monotone in its start state, so the minimum over the first part may be taken first. (c) Every run of next fit is a packing whose open bin is one of its bins, so dp(X) ≥ (OPT(X), m_X). Conversely, take an optimal packing B_1, ..., B_m with a lightest bin last and list its items bin by bin. By induction and (a), the state after B_1, ..., B_i is at most (i, s(B_i)): the first item x of B_{i+1} gives at most ext((i, C), x) = (i + 1, x), and the remaining items of B_{i+1} fit. ∎

**Lemma 2 (merge).** For every 0 ≤ k ≤ |X|, with dp(S) = (b_S, l_S), dp(X ∖ S) = (b_T, l_T),

  OPT(X) = min_{S ⊆ X, |S| = k} b_S + b_T − [b_S, b_T ≥ 1 and l_S + l_T ≤ C].

*Proof.* Each term counts the bins of a real packing: pack both parts optimally and merge their lightest bins when they fit. Conversely, list an optimal packing B_1, ..., B_m bin by bin and let S be its first k items. The bin B_j that is cut splits into P ⊆ S and Q ⊆ X ∖ S. Then dp(S) ≤ (j, s(P)), and reading the list backwards gives dp(X ∖ S) ≤ (m − j + 1, s(Q)). If both first entries are attained, l_S + l_T ≤ s(B_j) ≤ C and the term is m; otherwise the term is at most m anyway. ∎

**Lemma 3 (segment).** For every state (b, l) and set W, Ext_W((b, l)) is the minimum over F ⊆ W with l + s(F) ≤ C (and F = ∅ when b = 0) of (b + b_Z, l_Z), where (b_Z, l_Z) = dp(W ∖ F), and of (b, l + s(F)) when F = W.

*Proof.* Each candidate bounds a run of next fit from above: take the items of F first, which fit into the open bin and leave a state at most (b, C), then the items of W ∖ F in the order that attains dp(W ∖ F). Next fit from (b, C) is next fit from (0, C) shifted by b, so by Lemma 1(a) this run ends at most at (b + b_Z, l_Z). Conversely, in an optimal run from (b, l) the open bin receives some set F*, and the rest is a packing of W ∖ F* into new bins, which with a lightest bin last ends at or above (b + b_Z, l_Z) by Lemma 1(c). ∎

Lemma 3 extends a known state across a segment W with one quantum minimum finding over the 2^|W| subsets F, provided every dp(W ∖ F) is available.

### Theorem 1

There is a bounded-error quantum algorithm in the QRACM model that solves Bin Packing in time O(1.78659^n · poly(n, log C)). It uses a classical table of at most 1.78657^n entries of O(log n + log C) bits, computed classically in O*(1.78657^n) time, and poly(n, log C) qubits.

*Algorithm.* Fix k_0 = 0.26704, k_1 = 0.26739, k_2 = 0.27156, k_3 = 0.30683 and k_4 = 1/2. Every gap k_i − k_{i−1} is at most k_0. Sizes below are ⌊k_i n⌋.
1. Classically compute dp(Y) for all |Y| ≤ k_0 n by Lemma 1(b), in O*(Σ_{j ≤ k_0 n} C(n, j)) ≤ O*(2^{H(k_0)n}) time, and store it in QRACM. A set Y of size j sits at offset Σ_{i<j} C(n, i) + rank(Y), where rank is the combinatorial number system; ranking is a reversible poly(n) circuit.
2. For a set X of size k_i n with i ≥ 1, compute dp(X) as the minimum over Y ⊆ X with |Y| = k_{i−1} n of Ext_{X∖Y}(dp(Y)) (Lemma 1(b)). Here dp(Y) comes from level i − 1 (a table lookup at level 0), and Ext_{X∖Y} from Lemma 3 with one quantum minimum finding over F ⊆ X ∖ Y. Every dp((X ∖ Y) ∖ F) is a table lookup, because |X ∖ Y| ≤ k_0 n.
3. Output the minimum over S with |S| = ⌊n/2⌋ of the merge of dp(S) and dp([n] ∖ S) (Lemma 2). For odd n, the chain has one more level ⌈n/2⌉ with a gap of one item.

All minima use quantum minimum finding [7]. A state is encoded as the integer b(C + 1) + l, so the lexicographic order is the integer order, and an infeasible candidate in Lemma 3 gets a value above every state code.

*Errors.* An outer minimum finding calls an inner routine up to 2^{O(n)} times. Each inner call is therefore repeated O(n) times, the returned values are combined by a coherent majority vote (the minimum value is unique), and the garbage is uncomputed. This brings the error of each call to 2^{−Ω(n)}. The recursion has constant depth, so the overhead is a factor n^{O(1)}.

*Cost.* Let T_i be the time for one dp(X) at level i. Then T_0 = polylog, a segment at level i costs O*(2^{(k_i − k_{i−1})n/2}), and

  T_i = O*(C(k_i n, k_{i−1} n)^{1/2} (T_{i−1} + 2^{(k_i − k_{i−1})n/2})),  total O*(2^{H(k_0)n} + C(n, n/2)^{1/2} T_4).

With C(a, b) ≤ 2^{a H(b/a)} the exponent is max(H(k_0), 1/2 + e_4), where e_0 = 0 and e_i = (k_i/2) H(k_{i−1}/k_i) + max(e_{i−1}, (k_i − k_{i−1})/2). The values are 2^{H(k_0)} = 1.786561 for the table and 2^{1/2 + e_4} = 1.786588 for the quantum part. ∎

### Corollary 2

**Lemma 4 (restricted program).** Let F be a family of subsets of [n] with ∅ ∈ F. Set dp_F(∅) = (0, C) and, for X ∈ F, let dp_F(X) be the minimum of ext(dp_F(X − i), s_i) over all i ∈ X with X − i ∈ F and dp_F(X − i) finite, or +∞ if there is no such i. Then dp_F(X) is the minimum of the next-fit state over all orders of X whose prefix sets all lie in F, and +∞ if there is none.

*Proof.* Induction on |X|. Such an order of X is such an order of X − i followed by its last item i, with X − i ∈ F. By Lemma 1(a), ext(·, s_i) is monotone, so the minimum over the prefixes can be taken first, and it equals dp_F(X − i). ∎

dp_F([n]) takes |F| · poly(n, log C) time and space. If F_1, ..., F_q together support every order of [n], then min_j dp_{F_j}([n]) = (OPT, m_[n]) by Lemma 1(c): every finite value is a next-fit state, and an optimal order is supported by some F_j.

**Corollary 2.** With writable QRAM, Bin Packing can be solved with bounded error in time 2^{(0.515617 + 0.638624/2)n + o(n)} ≤ O(1.784^n), using 2^{0.515617n + o(n)} ≤ O(1.430^n) QRAM.

*Proof.* The time bound of [4] for permutation problems runs quantum minimum finding over a family F_1, ..., F_q of set systems that together support all permutations, with q ≤ P_S^{n+o(n)} and |F_j| ≤ S^{n+o(n)} [5]. Each value A(j) is computed by a dynamic program restricted to F_j, evaluated reversibly in writable QRAM. That proof uses only two facts: the restricted program returns the minimum over the supported orders, and the minimum over j is the optimum. For Bin Packing, Lemma 4 gives the first and Lemma 1(c) the second, with A(j) = dp_{F_j}([n]) encoded as an integer. With the bound P_S ≤ 2^{0.638624} at S = 2^{0.515617} from [6], the time is S^n P_S^{n/2} 2^{o(n)} and the space S^{n+o(n)}, up to factors poly(n, log C). ∎

### Theorem 3

The decomposition into four consecutive pieces and the colouring family are from [8], where pieces are paths with fixed endpoints. Here the junction between the two halves is the merge of Lemma 2, and each of the two middle pieces costs one quantum search by Lemma 3.

*Pieces and colouring.* Fix sizes a, b, c, d with a + b + c + d = n. A colouring is an r-set R ⊆ [n] of red items. For allowed pairs D = {(i, j) : C(r, i) C(n − r, j) ≤ 2^{ln}}, the family is F_R = {S : (|S ∩ R|, |S ∖ R|) ∈ D}. It has at most (n + 1)² 2^{ln} members, listed pair by pair through ranks within R and within [n] ∖ R. For a set X with |X| = a + b and |X ∩ R| = r_X, and Y = [n] ∖ X, let

  σ_X = min over A ⊆ X with |A| = a, |A ∩ R| = r_A, A ∈ F_R, of Ext_{X∖A}(dp_{F_R}(A)),
  τ_Y = min over C ⊆ Y with |C| = c of Ext_C(dp(Y ∖ C)),
  V(R) = min over such X of the merge of σ_X and τ_Y as in Lemma 2.

So the piece A comes from the restricted program of Lemma 4, B = X ∖ A continues it, the suffix Y is read backwards from D = Y ∖ C, and C continues D.

**Lemma 5.** (a) Every candidate value in σ_X, τ_Y and V(R) is the state, or the bin count, of a packing whose last bin has the stated load, so V(R) ≥ OPT, also when a search returns a candidate that is not minimal. (b) Let π* list an optimal packing bin by bin, with pieces A*, B*, C*, D* of sizes a, b, c, d and X* = A* ∪ B*. If |X* ∩ R| = r_X, |A* ∩ R| = r_A and F_R contains every prefix set of π* on A*, then V(R) = OPT.

*Proof.* (a) dp_{F_R}(A) is a next-fit state by Lemma 4. A candidate of Lemma 3 is the packing made of the bins of the start state, the set F added to the open bin, and the packing of dp(W ∖ F). Merging the last bins of packings of X and Y when they fit gives a packing of [n]. (b) Let B_j be the bin of π* cut after a + b items, with P its part in X* and Q the rest. Next fit along π* on X* ends at most at (j, s(P)) (proof of Lemma 1(c)). By Lemma 4, dp_{F_R}(A*) is at most next fit along π* on A*, so by Lemma 1(a) and Lemma 3, σ_{X*} ≤ (j, s(P)). Read backwards, Y* is packed as B_m, ..., B_{j+1}, Q, and the same argument gives τ_{Y*} ≤ (m − j + 1, s(Q)). The case analysis of Lemma 2 bounds the merge by m. ∎

**Lemma 6 (colouring probability).** Split the first a positions of π* into intervals of lengths L_t n with R_t n red positions each, and let (I_t, J_t) be the red and blue counts up to the end of interval t. Let g(i, j) = r H(i/r) + (1 − r) H(j/(1 − r)). If g is at most a constant η < l on every segment from (I_{t−1}, J_{t−1}) to (I_t, J_t), then for all large n at least half of the Π_t C(L_t n, R_t n) colourings of A* with these interval counts have every prefix pair in D.

*Proof.* At position k of interval t the red count is I_{t−1} n plus a hypergeometric variable with mean k R_t/L_t. The tail bound for sampling without replacement [9] gives a deviation above n^{2/3} with probability at most 2 exp(−2n^{1/3}), and a union bound over at most n prefixes leaves less than 1/2. Otherwise the prefix pair lies within n^{2/3} of the segment in each coordinate. Since H is concave, symmetric and H(0) = 0, |H(x) − H(y)| ≤ H(|x − y|) for |x − y| ≤ 1/2, so (1/n) log₂ C(rn, i) C((1 − r)n, j) ≤ η + H(n^{−1/3}/r) + H(n^{−1/3}/(1 − r)) < l. ∎

With R uniform among r-sets, the conditions of Lemma 5(b) hold with probability at least

  p = (1/2) Π_t C(L_t n, R_t n) · C(b, r_X − r_A) · C(c + d, r − r_X) / C(n, r),

by choosing the colours of A* first, then r_X − r_A red items in B* and r − r_X in Y*.

**Theorem 3.** With writable QRAM, Bin Packing can be solved with bounded error in time O*(1.74685^n). It uses a classical table of 1.74681^n entries read through QRACM and O*(1.40155^n) words of writable QRAM.

*Algorithm.* Classically compute dp(S) for all |S| ≤ max(b, c, d) and store it in QRACM. To decide OPT ≤ K, one trial prepares a uniform superposition of colourings R, builds the table dp_{F_R} of Lemma 4 in writable QRAM (entries in order of size, garbage uncomputed), and runs amplitude amplification over X of a check that computes σ_X and τ_Y and accepts if their merge is at most K. Here σ_X is a minimum finding over A, each candidate with an inner minimum finding over F ⊆ X ∖ A by Lemma 3, and τ_Y is a minimum finding over C with an inner one over F ⊆ C. Every value read from the table has size at most max(b, c, d). Trials are amplified over R with O(1/√p) rounds, and a binary search over K with O(log n) repetitions per decision gives OPT. Inner calls run with error 2^{−Ω(n)} as in Theorem 1. Errors are one-sided by Lemma 5(a), and Lemma 5(b) gives acceptance for every R satisfying its conditions.

*Cost.* With N_X = C(rn, r_X n) C((1 − r)n, (a + b − r_X)n), N_A = C(r_X n, r_A n) C((a + b − r_X)n, (a − r_A)n) and N_C = C((c + d)n, cn), the time is

  O*( Σ_{j ≤ max(b,c,d)} C(n, j) + [ 2^{ln} + √N_X (√N_A 2^{bn/2} + √N_C 2^{cn/2}) ] / √p ).

*Parameters,* in units of n/100000 (for other n, add items of size C, each of which raises OPT by exactly 1):

| a | b | c | d | r | r_X | r_A | l |
|---|---|---|---|---|---|---|---|
| 54421 | 11610 | 9379 | 24590 | 55125 | 21936 | 10948 | 0.487016 |

| Interval t | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|
| L_t | 26269 | 5292 | 6113 | 6382 | 6388 | 3977 |
| R_t | 514 | 535 | 1370 | 2373 | 3408 | 2748 |

The segment maxima of g are at most η = 0.487014 < l. With C(m, k) ≤ 2^{m H(k/m)} for the costs, log₂ p / n = −0.635475, and the four terms have bases 1.746801 (table), 1.746847 (building dp_{F_R}), 1.746783 (search over A) and 1.746752 (search over C). The writable QRAM holds (n + 1)² 2^{ln} = O*(1.40155^n) words. ∎

The condition "all large n" in Lemma 6 sets in at a constant size, since the margin l − η is a fixed constant; smaller n are solved by brute force.

## Related problems

The method carries over to problems in which items go to bins, machines or knapsacks with additive loads, also when the bins differ and the size of an item depends on its bin.

### The load model

There are n items and bins 1, ..., K in a fixed order. Bin j has a main capacity C_j and side capacities c_j ∈ ℤ^e_{≥0}, for some e ≥ 0. In bin j, item i has a main size s_ij ∈ {1, 2, ...} ∪ {∞}, where ∞ means that i may not go into bin j, and side sizes t_ij ∈ ℤ^e_{≥0}. An assignment of a set X of items to bins is feasible if every item is allowed in its bin and every bin keeps its main and side loads within its capacities. The question is whether all items have a feasible assignment. Let C_max = max_j C_j. Main sizes 0 are no restriction: s′ = (n + 1)s + 1 and C′ = (n + 1)C + n keep exactly the sets that fit, since |F| ≤ n. Classically the load model is decided in O*(2^n · K) time by inclusion and exclusion as in [1]: all items fit exactly when Σ_{X ⊆ [n]} (−1)^{n−|X|} Π_j a_j(X) > 0, where a_j(X) counts the subsets of X that fit into bin j, since the sets that fit into a bin are closed under taking subsets.

The following problems are instances.
- Bin Packing into K bins: C_j = C and s_ij = s_i. P‖C_max at makespan T: K = m machines, C_j = T, s_ij = p_i.
- Q‖C_max (machine j has speed v_j) at makespan T: C_j = ⌊T v_j⌋ and s_ij = p_i, since machine j finishes by time T exactly when its total processing requirement is at most T v_j. R‖C_max: C_j = T and s_ij = p_ij. Restricted assignment (job i may run only on the machines in M_i): s_ij = p_i for j ∈ M_i and ∞ otherwise. The optimal makespan follows by binary search over the candidate values Σ_{i∈F} s_ij / v_j, with poly(n, log p_max, log v_max) decisions.
- Packing into K given bins of capacities C_1, ..., C_K.
- Multiple Knapsack with weights w_i, profits p_i ≥ 1 and capacities W_1, ..., W_K, asking for profit at least P*: bins 1, ..., K with s_ij = w_i and C_j = W_j, and one more bin K + 1 with s_{i,K+1} = p_i and capacity Σ_i p_i − P*. The items in bin K + 1 are exactly the unpacked ones. The optimum follows by binary search over P*.
- Bin Packing with at most k items per bin: e = 1, t_ij = 1 and c_j = k. Vector Bin Packing: the first coordinate is the main size, the others are side sizes.

A state is a triple (j, l, u): the highest bin opened so far, its main load and its side load. The start state is z = (0, 0, 0), and bin 0 has capacity 0. With item i, a state (j, l, u) can **join**, which gives (j, l + s_ij, u + t_ij) if the item fits into bin j, or **open** any later bin j′ > j that holds i alone, which gives (j′, s_ij′, t_ij′). Reach(X from σ) is the set of states at the end of these moves over all orders of X and all choices. A state σ = (j, l, u) dominates σ′ = (j′, l′, u′), written σ ≼ σ′, if j < j′, or j = j′, l ≤ l′ and u ≤ u′. For a finite set S of states, min S is the set of its minimal elements under ≼.

**Lemma 7.** (a) If σ ≼ σ′ and σ′ moves to τ′ with item i, then σ moves to some τ ≼ τ′ with item i. Hence every state of Reach(W from σ′) is dominated by a state of Reach(W from σ). (b) For nonempty X, Reach(X from z) is the set of triples (h, main load of h, side load of h) over the feasible assignments of X, where h is the highest bin used.

*Proof.* (a) If j = j′ and σ′ joins, σ has smaller loads and joins too; if σ′ opens j″, so does σ, with the same result. If j < j′ and σ′ joins bin j′, then i alone fits into j′ because sizes are nonnegative, so σ opens j′ and τ = (j′, s_ij′, t_ij′) ≼ τ′. If σ′ opens j″ > j′, σ opens j″ too. The second claim follows by induction over the order. (b) A run assigns each item to the bin it joins or opens. Bins are used in increasing order and never revisited, and every move checks the full load of the current bin, so the assignment is feasible and the final state belongs to its highest bin. Conversely, list X bin by bin in increasing order of the bins; at the first item of each used bin open that bin (the item fits alone, since the whole bin fits), and join with the others. ∎

**Lemma 8.** (a) All points of min Reach(X from σ) lie in the same bin. (b) If e = 0, ≼ is the lexicographic order on (j, l), so min Reach(X from σ) is a single state, and it is the lexicographic minimum over the orders of X of next fit with skips: join if the item fits, otherwise open the first later bin that holds it alone. (c) For every 0 ≤ p ≤ |X|,

  min Reach(X from σ) = min ⋃_{Y ⊆ X, |Y| = p} ⋃_{τ ∈ min Reach(Y from σ)} Reach(X ∖ Y from τ).

*Proof.* (a) A state in a lower bin dominates every state in a higher bin. (b) The move of next fit with skips gives the least successor of a state, and by Lemma 7(a) the least successor is monotone in the state, so along any order next fit with skips is at most every run. (c) Splitting every run after p items shows that Reach(X from σ) is the union over Y and over τ ∈ Reach(Y from σ). Keeping only the minimal τ gives a subset that, by Lemma 7(a), dominates every element of the whole set, and two such sets have the same minimal elements. ∎

For e = 0, write g(X | σ) for the single state of min Reach(X from σ) and g(X) = g(X | z). By Lemma 8(b) and (c) with p = |X| − 1, g(X) = min_{i ∈ X} ext(g(X − i), i) with ext the move of next fit with skips, as in Lemma 1(b), and Lemma 4 holds word for word for the load model with e = 0, since its proof uses only the monotonicity of ext.

**Lemma 9 (segment).** For a state σ = (j, l, u) and a set W, Reach(W from σ) is the union, over the sets F ⊆ W that fit into bin j on top of the loads (l, u) (only F = ∅ if j = 0), of {(j, l + s_j(F), u + t_j(F))} if F = W (with s_j(F) = Σ_{i∈F} s_ij and t_j(F) = Σ_{i∈F} t_ij), and of Reach(W ∖ F from (j, C_j, c_j)) if F ≠ W.

*Proof.* In a run from σ, the items that join bin j come before the first opening; call them F. If F = W, the run ends in the joined state. Otherwise the rest of the run starts with an opening. From (j, C_j, c_j) no item can join, since main sizes are positive, and the same openings are available, so after the first move both runs coincide. Every such combination is a run. ∎

So one segment W costs one quantum minimum finding over its 2^{|W|} subsets F, provided min Reach(Z from (j, C_j, c_j)) is available for every Z ⊆ W and every bin j. This replaces the shift by b in Lemma 3, which needs identical bins.

**Lemma 10 (merge).** Let Reach′ denote reach sets of the reversed instance, with bins in the order K, ..., 1, and for a state τ = (j′, l′, u′) of it let f = K + 1 − j′ be its bin in the original order. Say that σ = (j, l, u) and τ merge if j < f, or j = f and l + l′ ≤ C_j and u + u′ ≤ c_j. Then for every 0 ≤ k ≤ n, all items have a feasible assignment if and only if some S with |S| = k has σ ∈ min Reach(S from z) and τ ∈ min Reach′([n] ∖ S from z) that merge.

*Proof.* If σ and τ merge, Lemma 7(b) gives a feasible assignment of S whose highest bin is j and one of [n] ∖ S whose lowest bin is f. They use disjoint bins, or share only bin j, whose joint loads fit. (For S = ∅, σ = z with j = 0; for S = [n], f = K + 1.) Conversely, list a feasible assignment bin by bin, let S be its first k items and let j be the bin that is cut, with part P in S and part Q in [n] ∖ S. By Lemma 7(b) and Lemma 8(a), min Reach(S from z) has a point in bin j or lower, with loads at most those of P if it is in bin j (in a lower bin if P = ∅), and the same holds for Q on the reversed side. In every case the two points merge. ∎

**Lemma 11 (thresholds).** Let Θ = Π_d [0, max_j c_jd] and let M be a set of minimal states, all in bin h. Let E(M) be the set of pseudo-states (h, e_c, c) for c ∈ Θ, where e_c is the least main load of a point of M with side load at most c (if there is one). Then every point of M is dominated by a point of E(M), and every point of E(M) dominates a point of M. If two finite sets of states dominate each other in this sense, they have the same minimal elements. So in Lemmas 8(c), 9 and 10 the sets min Reach may be replaced by E(min Reach), which has at most |Θ| points, and the results are unchanged.

*Proof.* Take c = u for a point (h, l, u) of M; the point (h, e_u, u) dominates it. A pseudo-state (h, e_c, c) dominates the point of M that attains e_c. If a is minimal in A, b ∈ B and a′ ∈ A with a′ ≼ b ≼ a, then a′ = a = b, and b is minimal in B. By Lemma 7(a) domination carries through the moves, so the sets in Lemmas 8(c), 9 and 10 computed from E(min Reach) and from min Reach dominate each other. ∎

### Theorem 4

**Theorem 4.** For e = 0 there is a bounded-error quantum algorithm in the QRACM model that decides the load model in time O(1.78659^n · poly(n, K, log C_max)). It uses a classical table of at most 2(K + 1) · 1.78657^n entries.

*Proof.* Run the algorithm of Theorem 1 with the same schedule k_0, ..., k_4 and these changes. The table holds g(Z | (j, C_j)) for all |Z| ≤ k_0 n and j = 0, ..., K, for the instance and for the reversed instance. Level i computes g(X) as the minimum over Y ⊆ X with |Y| = k_{i−1} n of g(X ∖ Y | g(Y)) (Lemma 8(c)), and g(X ∖ Y | g(Y)) by Lemma 9 with one minimum finding over F ⊆ X ∖ Y and table lookups. The same chain on the reversed instance gives the states of the sets [n] ∖ S. The last step looks for a set S with |S| = ⌊n/2⌋ whose two states merge (Lemma 10), by quantum minimum finding over S. A state is encoded as the integer j(C_max + 1) + l, so the lexicographic order is the integer order. Error reduction and odd n are handled as in Theorem 1. Every count is that of Theorem 1 times a factor polynomial in K, so the bases 1.786588 (quantum part) and 1.786561 (table) are unchanged. ∎

### Theorem 5

**Theorem 5.** For e = 0, with writable QRAM, the load model can be decided with bounded error in time O*(1.74685^n · poly(K)). It uses a classical table of 2(K + 1) · 1.74681^n entries read through QRACM and O*(1.40155^n) words of writable QRAM.

*Proof.* Run the algorithm of Theorem 3 with its parameters and the decision form V(R) = [some X with |X| = a + b and |X ∩ R| = r_X has σ_X and τ_Y that merge], where σ_X is the minimum over A of g(X ∖ A | g_{F_R}(A)), with g_{F_R} the program of Lemma 4 for the load model and the segment from Lemma 9, and τ_Y is the minimum over C of g′(C | g′(Y ∖ C)) on the reversed instance. Every value that a search returns is a state of a real run, so a merging pair gives a feasible assignment by the first part of the proof of Lemma 10, even when a search returns a candidate that is not minimal. Conversely, let π* list a feasible assignment bin by bin, with pieces A*, B*, C*, D*, and let R satisfy the conditions of Lemma 5(b). Then g_{F_R}(A*) is at most next fit with skips along π* on A* (Lemma 4), so by Lemmas 7(a), 8(b) and 9 the value σ_{X*} is at most the state of π* after X*, which lies in the cut bin j with the loads of its part P. The reversed side gives the same for τ_{Y*} with the part Q, and the second part of the proof of Lemma 10 shows that they merge. The cost formula of Theorem 3 holds with the table larger by the factor 2(K + 1), so the time base 1.746847 is unchanged. ∎

**Corollary 6.** Q‖C_max, R‖C_max and restricted assignment with m machines in the input can be solved in time O(1.78659^n · poly(n, m, log p_max, log v_max)) with QRACM and O*(1.74685^n · poly(m)) with writable QRAM. Packing into K given bins of different capacities and Multiple Knapsack with K knapsacks have the same bounds with K in place of m.

*Proof.* The instances of the load model listed above, with Theorems 4 and 5 and binary search. ∎

### Theorem 7

**Theorem 7.** There is a bounded-error quantum algorithm in the QRACM model that decides the load model with e side dimensions in time O(1.78659^n · poly(n, K, log C_max) · |Θ|^{O(1)}), with |Θ| = Π_d (max_j c_jd + 1) and a table of 2(K + 1)|Θ| · 1.78657^n entries. In particular, Bin Packing with at most k items per bin takes O(1.78659^n poly(n, log C)) time, and Vector Bin Packing in fixed dimension with capacities C_2, ..., C_d at most poly(n) takes O(1.78659^n poly(n, log C_1)) time.

*Proof.* As Theorem 4, with the set E(min Reach) of Lemma 11 in place of the single state g. For a set X at level i, first the bin h of its minimal states is found by minimum finding over the candidates (Y, c′, F, c″): c′ selects the pseudo-state (h(Y), e_{c′}(Y), c′) of Y from the level below (two recursive values), F ⊆ X ∖ Y fits on top of it in bin h(Y), and c″ selects a table point for X ∖ Y ∖ F, or the joined state if F = X ∖ Y. Then each e_c(X) is a minimum finding over the same candidates that end in bin h and have side load at most c. Lemmas 8(c), 9 and 11 show that these values are exact. Each level multiplies the number of candidates by |Θ|² and makes two recursive calls per candidate. The depth is a constant, so the overhead is |Θ|^{O(1)}. The last step checks the |Θ|² pairs of pseudo-states of S and [n] ∖ S for a merge (Lemma 10). For at most k items per bin, |Θ| ≤ n + 1. ∎

## Scope

- Theorem 1 needs QRACM of 1.78657^n entries; without random access memory the scheme gives no speedup. The table is written classically before any quantum step.
- Corollary 2 holds at the single point S = 2^{0.515617} of [4]. Other points of the space and time tradeoff there are not covered. It rests on [4], [5] and [6] as stated there.
- Theorem 3 uses more total space than Corollary 2: its classical table has 1.74681^n entries, against O(1.430^n) for Corollary 2. It rests on Lemmas 1 to 6 and on quantum minimum finding, amplitude amplification [10] and a tail bound [9].
- The constant of Theorem 1 is the optimum of the stated family of schedules up to 10^{−5}, not a lower bound for Bin Packing.
- The comparison with the bound implied by [11] balances the classical precomputation of its schedule against its factor C. The thresholds 1.079^n and 1.022^n are rounded up.
- Sizes are integers in [1, C]. Items of size 0 can be removed, and an item larger than C makes the instance infeasible.
- Theorems 4, 5 and 7 have factors polynomial in log C_max. The comparison with the bound implied by [11] counts all bin states, N = Σ_j (C_j + 1), and for Multiple Knapsack this includes the capacity Σ_i p_i − P* of the extra bin. The thresholds 1.079^n and 1.022^n balance the classical precomputation of the schedule of [3] against its factor N, and are rounded up.
- Theorems 4 and 5 count the number m of machines as part of the input. For m ≤ 3 machines, the O*(m^{n/2}) bound of [12] is faster (3^{1/2} < 1.7321), and so is Grover search over the (K + 1)^n assignments for Multiple Knapsack with K ≤ 2.
- Theorem 7 needs side capacities polynomial in n, and it is stated for QRACM only. For it, no comparison with a bound for small main capacities is stated.
- The binary search of Corollary 6 runs over the candidate makespans or profits, with a number of decisions polynomial in n, log p_max and log v_max; each decision is repeated O(log n) times.

## Checks

- [sim/check_identities.py](sim/check_identities.py) tests Lemma 1(c) against brute force over bin assignments, and Lemma 2 for every split size, Lemma 3 from random start states and the chain identity of Lemma 1(b) for every p. It runs the whole algorithm of Theorem 1 with each quantum minimum finding replaced by an exhaustive minimum, for odd and even n, and tests Lemma 4 against all supported orders for random families and unions of random chains. It covers 600 random instances with n ≤ 8 and C from 1 to 64, including all-equal sizes and large items.
- [sim/constants.py](sim/constants.py) recomputes both exponents of Theorem 1 from the fixed schedule and asserts the stated bases 1.78659 and 1.78657. It re-optimizes the schedule over depths 1 to 5, and recomputes the space and time bases of Corollary 2.
- [sim/sharp_check.py](sim/sharp_check.py) tests Lemma 5 against brute force: for random instances with n ≤ 8, C from 1 to 64, random piece sizes, random allowed pairs D and random colourings, it computes V(R) with exhaustive minima and asserts V(R) ≥ OPT always and V(R) = OPT for every colouring that satisfies the conditions of Lemma 5(b).
- [sim/sharp_verify.py](sim/sharp_verify.py) recomputes the four exponents of Theorem 3 and the segment maxima of g from the integer parameters, and asserts the bases 1.74685 (time), 1.74681 (table) and 1.40155 (writable QRAM).
- [sim/sharp_opt.py](sim/sharp_opt.py) is the parameter search for Theorem 3 (constrained optimization over the piece sizes, colouring parameters and intervals).
- [sim/check_load.py](sim/check_load.py) tests Lemmas 7 to 10 against brute force on 3000 random instances of the load model with n ≤ 6, K ≤ 4 and up to two side dimensions: identical, uniform, restricted and unrelated bins, item counts and random side sizes. It asserts Lemma 7(b) and Lemma 9 as exact equalities of reach sets, Lemma 8(c) for every split size, Lemma 8(b) against next fit with skips over all orders, and Lemma 10 for every k, and it runs the whole level chain of Theorems 4 and 7 with exhaustive minima and the pseudo-states of Lemma 11 on 1529 of the instances.
- [sim/mutants.py](sim/mutants.py) breaks one ingredient at a time (the side condition of the merge, the pseudo-states of Lemma 11, the free choice of the bin to open) and asserts that each change is caught.
- [sim/sharp_check_load.py](sim/sharp_check_load.py) tests the decision form of V(R) in Theorem 5 on 5000 pairs of instance and colouring (uniform machines, unrelated machines with forbidden pairs): no false acceptance, and acceptance on all 1384 colourings that satisfy the conditions of Lemma 5(b).
- [sim/check_pp.py](sim/check_pp.py) tests the one-item recurrence and the composition of Lemma 8(c) from start states (j, l) with every 0 ≤ l ≤ C_j, including states that no run reaches, as the bound implied by [11] needs them (1000 cases, every split size).
- [sim/check_reductions.py](sim/check_reductions.py) tests the reductions of Corollary 6 against brute force: Q‖C_max with the capacities ⌊T v_j⌋ at every candidate makespan, R‖C_max with zero and forbidden entries under the transform of the main sizes, and Multiple Knapsack with the extra bin at every target profit.
- [sim/constants_load.py](sim/constants_load.py) recomputes the bases of Theorems 4 and 5, rebalances the schedule of [3] for N = 2^{νn} states and asserts the thresholds 1.079^n and 1.022^n, and checks the comparison with [12] for m ≤ 3.

**Not formalized:** Theorems 1, 3, 4, 5 and 7, Lemmas 1 to 11 and Corollaries 2 and 6 are Claims. Quantum minimum finding [7], amplitude amplification [10], the tail bound [9] and the results of [4], [5], [6], [11] and [12] are used as stated there.

## References

1. A. Björklund, T. Husfeldt, M. Koivisto. Set partitioning via inclusion-exclusion. SIAM Journal on Computing 39 (2009).
2. J. Nederlof, J. Pawlewicz, C. M. F. Swennenhuis, K. Węgrzycki. A faster exponential time algorithm for bin packing with a constant number of bins via additive combinatorics. SODA 2021. arXiv:2007.08204.
3. A. Ambainis, K. Balodis, J. Iraids, M. Kokainis, K. Prūsis, J. Vihrovs. Quantum speedups for exponential-time dynamic programming algorithms. SODA 2019. arXiv:1807.05209.
4. J. Dallant. Quantum space-time tradeoffs for TSP and hypercube path via extremal set systems. arXiv:2607.12374.
5. J. Dallant, L. Kozma. Improved space-time tradeoff for TSP via extremal set systems. arXiv:2604.05645.
6. A. Andoni, J. Dallant, L. Kozma, H. Yu. Optimal chain density, entropy, and space-time tradeoffs for the TSP. arXiv:2607.11311.
7. C. Dürr, P. Høyer. A quantum algorithm for finding the minimum. arXiv:quant-ph/9607014.
8. M. Miyamoto. Faster quantum algorithms for TSP and more. arXiv:2611.33730.
9. W. Hoeffding. Probability inequalities for sums of bounded random variables. Journal of the American Statistical Association 58 (1963).
10. G. Brassard, P. Høyer, M. Mosca, A. Tapp. Quantum amplitude amplification and estimation. Contemporary Mathematics 305 (2002).
11. C. Grange, M. Poss, E. Bourreau, V. T'kindt, O. Ploton. Moderate exponential-time quantum dynamic programming across the subsets for scheduling problems. arXiv:2408.05741.
12. F. Lu, D. C. Marinescu. An R||C_max quantum scheduling algorithm. arXiv:quant-ph/0511028.
