# Quantum exact coalition structure generation below 2^n

Written 1 Dec 2026.

Coalition structure generation, or weighted set partition, gets a value v(B) for every subset B of n agents and asks for a partition of the agents into coalitions with the largest total value. With arbitrary real values the best known worst case bound is O(3^n), by dynamic programming over subsets [1, 2]. For integer values in [−M, M], fast subset convolution gives O*(2^n M) [3]. For integer values of b bits, the min-sum subset convolution of [4] gives O*(2.9987^n poly(b)) expected time, and coalition structure generation follows with ⌈log₂ n⌉ convolutions. Quantum dynamic programming over subsets with a precomputed table [5] gives O*(1.728^n) for Set Cover with polynomially many sets, and the colouring algorithms of [6, 7] use the structure of independent sets. With all 2^n subsets as candidate blocks and arbitrary values, neither applies directly. To our knowledge, the quantum approaches to coalition structure generation so far use QUBO formulations and annealing or variational circuits, with no worst case bound [2, 8].

**Model.** The values are given by a quantum oracle |B⟩|y⟩ ↦ |B⟩|y ⊕ v(B)⟩, or by a polynomial time circuit. Values are reals with unit cost comparison and addition, or integers of b bits with a factor poly(b). Time counts oracle calls, quantum gates and classical operations, and the algorithm must be correct with probability at least 2/3. The algorithm uses quantum random access to classical memory (QRACM): a classical table, read in superposition at a cost polylogarithmic in its size. The table is filled by a quantum algorithm whose output for each entry is measured and then written by the classical controller. No cell is written coherently, so this is QRACM in the usual sense. Polynomial factors in n are hidden in O*.

## Results

| Problem | Previous best bound | Quantum bound |
|---|---|---|
| Coalition structure generation, real values, QRACM | O(3^n) classical [1, 2] | O*(1.95^n) time, QRACM of Σ_{j ≤ n/4} C(n, j) ≤ 1.7548^n entries, quantum precomputation O*(1.9136^n) (Theorem 1) |
| Coalition structure generation, integer values of b bits, QRACM | O*(2.9987^n poly(b)) classical, expected time, implied by [4]; O*(2^n M) classical for values in [−M, M] [3] | O*(1.95^n poly(b)) time, same table (Theorem 1) |
| Lower bound, values in {0, 1} given by an oracle | | Ω(2^{n/2}) oracle calls (Theorem 3) |

The constant 1.95 comes from a computer-assisted certificate (Theorem 2). For this algorithm the analysis cannot go below 1.94661^n: five blocks of size n/5 attain √5 / 2^{1/5} = 1.946610...

## Algorithm and proof

Write f(S) for the largest total value of a partition of S, with f(∅) = 0, and H(x) = −x log₂ x − (1 − x) log₂(1 − x).

### Lemma 1 (the table)

The values f(X) for all |X| ≤ n/4, each with a block T*(X) of an optimal partition of X that contains the least element of X, can be computed in time O*(2^{(H(1/4) + 1/8)n}) = O*(1.9136^n) with failure probability at most 2^{−n}.

*Proof.* Use f(X) = max over T ⊆ X with min X ∈ T of v(T) + f(X ∖ T). Fill the table by increasing |X|. For each X, run quantum maximum finding [9] over the 2^{|X|−1} sets T, reading f(X ∖ T) from the part of the table written so far, measure, and write the value and the maximizer. Every value found is the value of a real partition of X, so repetition can only help: O(n) repetitions bring the failure probability of an entry below 2^{−2n}, and a union bound covers all entries. The cost is Σ_{k ≤ n/4} C(n, k) 2^{k/2} up to polynomial factors. The function H(x) + x/2 increases on [0, √2/(1 + √2)], so the term k = ⌊n/4⌋ dominates. ∎

### Lemma 2 (at most seven units)

For every partition π of [n] there are k ≤ 7 disjoint sets U_1, ..., U_k covering [n], called units, such that each unit is either a single block of π of size larger than n/4 or a union of blocks of π of total size at most n/4.

*Proof.* Call a block big if its size exceeds n/4. Put the other blocks into bins of total size at most n/4 by first fit, then merge two bins while their total is at most n/4. At the end any two bins have total larger than n/4. Let there be b bins and g big blocks. The ⌊b/2⌋ disjoint pairs of bins and the g big blocks are ⌊b/2⌋ + g disjoint groups, each larger than n/4, so ⌊b/2⌋ + g ≤ 3. Hence k = b + g ≤ 2⌊b/2⌋ + 1 + g ≤ 7. ∎

Every unit is cheap to evaluate. A unit larger than n/4 is one block, worth v(U). A unit of size at most n/4 is worth at least the value of π on it, and f(U) is in the table.

### The search over a tree of units

Fix k ≤ 7, sizes a_1, ..., a_k with sum n, and a rooted tree T whose leaves are the labels 1, ..., k and whose inner nodes have at least two children. For a node with children c_1, ..., c_m, let s_j be the total size of the leaves below c_j and s = s_1 + ... + s_m. Eval(node, X) for |X| = s runs quantum maximum finding over all ordered tuples (X_1, ..., X_m) of disjoint sets that cover X with |X_j| = s_j, of the sum of Eval(c_j, X_j). The tuples can be ranked and unranked in polynomial time, and there are s! / (s_1! ⋯ s_m!) ≤ 2^{s H(s_1/s, ..., s_m/s)} of them. A leaf i returns v(X) if a_i > n/4, and the table entry f(X) otherwise.

Each value Eval returns is the value of a real partition of X, so it is at most f(X). If (X_1, ..., X_m) are the unions of the units of Lemma 2 for an optimal partition below each child, the sum equals f(X).

Let the cost of a tree at a point u = (u_1, ..., u_k) with u_i = a_i / n be cost_T(leaf) = 0 and

cost_T(node) = ½ Σ_j s_j log₂(s / s_j) + max_j cost_T(c_j),

with sizes taken as fractions of n. The tree has depth at most k − 1 ≤ 6, so bounded error at every level costs a polynomial factor, and Eval(root, [n]) runs in time O*(2^{n · cost_T(u)}).

### Theorem 2 (certificate)

For k ≤ 7 let φ_k be the largest value, over u_1 ≥ ... ≥ u_k ≥ 0 with sum 1, of the least cost_T(u) over all trees T. Then φ_k ≤ log₂ 1.95 = 0.963474 for every k ≤ 7, and φ_5 ≥ ½ H(2/5) + (3/10) log₂ 3 = 0.960964 at u = (1/5, ..., 1/5).

*Proof (computer-assisted).* For a fixed tree, cost_T is nondecreasing in every coordinate of u on [0, ∞)^k. Each term x log₂((x + r)/x), with r the total size of the other children, is nondecreasing in x because ln(1 + t) ≥ t/(1 + t), and it is nondecreasing in r. Child sizes are sums of coordinates, and sums and maxima keep monotonicity. So on a box of the sorted simplex, the value of one tree at an upper corner bounds that tree on the whole box. [sim/cert.py](sim/cert.py) runs a branch and bound over boxes in (u_1, ..., u_{k−1}), with u_k = 1 − u_1 − ... − u_{k−1}. It tightens the upper corner by the order of the coordinates, the sum constraint and u_j ≤ 1/j. It takes the optimal tree at the centre of each box and accepts the box when that tree's value at the upper corner is at most log₂ 1.95 − 10^{−9}, or else splits the box. Every evaluation involves fewer than 60 floating point operations, so its rounding error is far below the margin. The boxes with slack below 10^{−5} are evaluated again in interval arithmetic. For k = 2, ..., 7 the script accepts 64 881 boxes, the smallest slack is 3.1 · 10^{−7}, and it asserts every step. The lower bound at five equal blocks is exact: the minimum over all trees on five leaves is computed by dynamic programming over subsets. Boxes rejected by the tightening meet the feasible region at most in a face of measure zero, and the cost is continuous, so the bound extends to the closed simplex. ∎

### Theorem 1

Coalition structure generation on n agents can be solved with bounded error in time O*(1.95^n) in the model above, using a QRACM table of Σ_{j ≤ n/4} C(n, j) ≤ 1.7548^n entries computed in time O*(1.9136^n). The algorithm also outputs an optimal partition.

*Proof.* Compute the table of Lemma 1. For k = 1 the only candidate is v([n]). For every 2 ≤ k ≤ 7 and every vector a_1 ≥ ... ≥ a_k of positive integers with sum n (O(n^6) vectors), choose a tree T_a of least cost at a/n (constant time) and run Eval(root, [n]) with failure probability at most n^{−7}. Output the largest value. By Lemma 2, an optimal partition has units with some size vector a, so the run for a returns f([n]) with probability at least 1 − n^{−7}. All other runs return values of real partitions, so they never exceed f([n]). By Theorem 2 each run takes time O*(2^{0.963474 n}). To output the partition, keep the maximizing tuple at the root, repeat the maximum finding below each child to get its maximizing tuple, and expand table leaves through the stored blocks T*(X). ∎

### Theorem 3 (lower bound)

Every quantum algorithm for coalition structure generation needs Ω(2^{n/2}) oracle calls, already for values in {0, 1}. The bound concerns oracle access to v; it does not apply when v is given as a circuit.

*Proof.* Given bits x_A for the 2^{n−1} sets A that contain agent 1, put v(A) = x_A for these sets and v(C) = 0 for the other sets. Every partition has exactly one block containing agent 1, so f([n]) is the OR of the bits. One oracle call to v answers one query to x, and the OR of N bits needs Ω(√N) quantum queries [10]. ∎

## Scope

- The constant 1.95 is certified by computer, with floating point evaluation under a margin of 10^{−9} and interval arithmetic for the boxes with the smallest slack. It is not proved by hand.
- For this algorithm the bound cannot drop below 1.94661^n, which five blocks of size n/5 attain. Theorem 3 leaves a gap between 2^{n/2} and 1.95^n.
- The table has Σ_{j ≤ n/4} C(n, j) ≤ 1.7548^n entries, each a value and a block. It is filled by a quantum precomputation of time O*(1.9136^n), with each entry measured and written classically. Without random access memory the method gives no speedup.
- The integer bound implied by [4] is for values of b bits and is an expected time bound. For real values the classical comparison is O(3^n).

## Checks

- [sim/cert.py](sim/cert.py) proves Theorem 2 by branch and bound (k = 2, ..., 7, about 8 minutes on one core) and asserts the tight value at five equal blocks.
- [sim/csg_check.py](sim/csg_check.py) runs the algorithm of Theorem 1 with exhaustive maxima on random instances with n ≤ 8. It includes instances whose optimum has many small blocks, so the table leaves are exercised. It asserts the 3^n dynamic program, the size of every search space, that no returned value exceeds f, Lemma 2 on an optimal partition, the table recurrence with its stored blocks, and the identity f(S) = max over disjoint P, B, R covering S with |P|, |R| ≤ |S|/2 of f(P) + v(B) + f(R).
- [sim/regress.py](sim/regress.py) checks profiles with many blocks. Up to 80 equal blocks are evaluated with optimal trees, and the worst is five blocks. Lemma 2 is checked on 3000 random profiles with up to 80 blocks, asserting at most seven units, valid units and a unit cost at most log₂ 1.95. For profiles with at most 8 blocks it also asserts that the optimal tree over all blocks costs at most the tree over units.
- [sim/lam_explore.py](sim/lam_explore.py) and [sim/cont_search.py](sim/cont_search.py) compute optimal trees over all profiles on a grid of n/G and over up to eight real blocks, with the equal block family up to 80 blocks.

## Lean

The library `CoalitionCert` in `lean/` (Lean v4.36.0-rc1, Mathlib d875a8de) checks the exponents, Lemma 2 and the monotonicity behind the certificate.

- Lemma 1: `table_exponent_eq`, `table_exponent_le` and `table_exponent_lt` give H(1/4) + 1/8 = (1/8) log₂(2¹⁷/3⁶) ≤ log₂ 1.9136 < log₂ 1.95. `table_size_eq` and `table_size_le` give H(1/4) = (1/4) log₂(256/27) ≤ log₂ 1.7548. `top_term_dominates` (with `choose_mono_left`) shows that for 2K ≤ n the sum Σ_{k ≤ K} C(n, k) 2^{k/2} is at most K + 1 times its last term, so the term k = ⌊n/4⌋ dominates.
- Lemma 2: `merge_bins` shows that bins of total at most n/4 can be merged until any two bins total more than n/4, keeping the blocks. `pairs_count` and `at_most_seven_units` show that for block sizes with total n there are big blocks (each larger than n/4) and bins (each of total at most n/4), together exactly the given blocks, with ⌊b/2⌋ + g ≤ 3 and b + g ≤ 7.
- Theorem 2, the certificate: `nodeTerm_mono_x` and `nodeTerm_mono_r` (with `natTerm_mono`, from ln y ≥ 1 − 1/y) show that x log₂((x + r)/x) is nondecreasing in x and in r on [0, ∞), and `nodeSum_mono` shows that the node cost Σ_j s_j log₂(s/s_j) is nondecreasing in every child size. At x = 0 the term is 0, its limit as x → 0⁺.
- Theorem 2, the lower value: `exponent_five_blocks` gives ½ H(2/5) + (3/10) log₂ 3 = (1/10) log₂(5⁵/4), the logarithm of √5/2^{1/5}, and `five_blocks_gt` and `five_blocks_lt` place it strictly between log₂ 1.946 and log₂ 1.95.
- Non-vacuity:
  - `seven_attained`: for seven blocks of size 1 (n = 7), every split as in `at_most_seven_units` has at least seven units, so the bound 7 is attained.
  - `nodeTerm_instance`: the node term at x = r = 1 equals 1.

lean/axioms.txt lists only propext, Classical.choice and Quot.sound.

**Not formalized:** Theorems 1 to 3 and Lemma 1 are Claims, and Lemma 2 is machine-checked on block sizes. Lean checks the arithmetic and the monotonicity listed above. The bound φ_k ≤ log₂ 1.95 of Theorem 2 is certified by computer in [sim/cert.py](sim/cert.py), not in Lean; how the node costs combine over a tree (sums and maxima), the optimality of the tree at five equal blocks, the binomial bound Σ_{j ≤ n/4} C(n, j) ≤ 2^{H(1/4)n}, the quantum precomputation and its error bound, and Theorems 1 and 3 are on paper only. Quantum maximum finding [9] and the lower bound for OR [10] are used as stated there.

## References

1. S. M. Venkatesh, A. Macaluso, M. Klusch. BILP-Q: Quantum coalition structure generation. arXiv:2204.13802.
2. N. Mohseni, T. Morstyn, C. O'Meara, D. Bucher, J. Nüßlein, G. Cortiana. Demonstrating quantum scaling advantage in approximate optimization for energy coalition formation with 100+ agents. arXiv:2405.11917.
3. A. Björklund, T. Husfeldt, P. Kaski, M. Koivisto. Fourier meets Möbius: fast subset convolution. STOC 2007. arXiv:cs/0611101.
4. M. Stoian. Truly sub-3^n min-sum subset convolution and join ordering. arXiv:2610.10282.
5. A. Ambainis, K. Balodis, J. Iraids, M. Kokainis, K. Prūsis, J. Vihrovs. Quantum speedups for exponential-time dynamic programming algorithms. SODA 2019. arXiv:1807.05209.
6. K. Shimizu, R. Mori. Exponential-time quantum algorithms for graph coloring problems. Algorithmica (2022). arXiv:1907.00529.
7. S. Gaspers, J. Z. Li. Quantum algorithms for graph coloring and other partitioning, covering, and packing problems. ICALP 2024. arXiv:2311.08042.
8. S. M. Venkatesh, A. Macaluso, M. Klusch. GCS-Q: Quantum graph coalition structure generation. arXiv:2212.11372.
9. C. Dürr, P. Høyer. A quantum algorithm for finding the minimum. arXiv:quant-ph/9607014.
10. C. H. Bennett, E. Bernstein, G. Brassard, U. Vazirani. Strengths and weaknesses of quantum computing. arXiv:quant-ph/9701001.
