# Quantum online SetDisjointness: an unconditional preprocessing and query tradeoff

Written 29 Nov 2026.

In online SetDisjointness, a family F of sets over a universe U is given, of total size N = Σ_i |F_i|. After preprocessing, the algorithm answers queries (i, j): is F_i ∩ F_j empty? An algorithm has preprocessing time O(N^p) and time O(N^q) per query, and every answer is correct with bounded error.

The problem connects 3SUM to conditional lower bounds for data structures and graph problems. In [1, Theorem 1.1] it is shown that, unless the quantum 3SUM conjecture fails (or 3XOR has a quantum algorithm in time O(n^{1−δ})), every quantum algorithm with p ∈ [1/2, 1) and q ∈ [0, 1/4] satisfies p + 2q ≥ 1.

The bound below needs no hypothesis. It is a query lower bound, so it holds for time as well.

## Results

**Model.** The input is given by oracles for the number of sets, the size of each set and the elements of each set by index, as in [1]; every set is nonempty. Theorem 1 uses only inputs in which every set is listed in increasing order, which are legal inputs of this model. Theorem 3 assumes that every set is listed in increasing order (sorted access). The preprocessing writes a data structure (classical or quantum). The query phase is a quantum algorithm with oracle access to the input and to the data structure. Preprocessing time O(N^p) allows at most O(N^p) input queries, and query time O(N^q) allows at most O(N^q) input queries per query.

**Theorem 1 (lower bound).** Every quantum algorithm for online SetDisjointness with preprocessing time O(N^p) and query time O(N^q) satisfies

- q ≥ 1 − p − o(1) for p ∈ [1/2, 1], and
- q ≥ 1/2 for p < 1/2.

The bound is already needed for N/m fixed queries that are known in advance, where m = Θ(N^{2(1−p)}/log² N).

**Corollary 2.** By Theorem 1, no quantum algorithm for online SetDisjointness has p ∈ [1/2, 1), q ∈ [0, 1/4] and p + 2q < 1. So the tradeoff of [1, Theorem 1.1] holds without the 3SUM or 3XOR hypothesis.

**Theorem 3 (upper bound, sorted access).** For every τ ∈ [0, 1] there is a quantum algorithm with preprocessing time Õ(N^{2 − 3τ/2}) and query time Õ(N^{τ/2}), that is p + 3q = 2. Without preprocessing, Grover search answers each query in time Õ(√N), which gives (p, q) = (0, 1/2).

With sorted access the bounds meet for every p ≤ 1/2, where q = 1/2. For p ∈ (1/2, 1) the exponent q lies between 1 − p and (2 − p)/3.

**Theorem 4 (unsorted lists, as in [1]).** If the sets are listed in arbitrary order, every quantum algorithm with preprocessing time O(N^p) and query time O(N^q) satisfies

- q ≥ 2(1 − p) − o(1) for p ∈ [2/3, 1], and
- q ≥ 2/3 for p < 2/3.

Without preprocessing, each query is a claw-finding problem on two lists and takes time Õ(N^{2/3}) [5, 6]. So for p ≤ 2/3 the exponent is q = 2/3, in the model of [1].

## Before and after

| Problem | Previous best bound | This work |
|---|---|---|
| Quantum online SetDisjointness, p ∈ [1/2, 1) | p + 2q ≥ 1, conditional on the quantum 3SUM conjecture and a 3XOR hypothesis [1] | p + q ≥ 1, unconditional (query model, input access as in [1]) |
| Quantum online SetDisjointness, p < 1/2, sorted access | none stated, to our knowledge | q = 1/2, tight |
| Quantum online SetDisjointness, unsorted lists as in [1] | p + 2q ≥ 1 for p ∈ [1/2, 1), conditional [1] | q ≥ 2(1 − p) for p ∈ [2/3, 1]; q = 2/3 for p ≤ 2/3, tight |

## Proof of Theorem 1

**OR embedding.** For a ∈ {0, 1}^m, let S_a = {2x + a_x : x < m} and T = {2x + 1 : x < m}. Both are sorted lists of size m, and S_a ∩ T ≠ ∅ iff a_x = 1 for some x. Each element of S_a depends on one bit of a. Any query to the input is therefore a query to a single bit, and deciding the pair needs Ω(√m) queries.

**Many instances.** Let k = ⌊N/(2m)⌋. The family has 2k sets: S_{a^{(r)}} and a copy of T over a private universe {2rm, …, 2rm + 2m − 1} for each r < k, with independent bit strings a^{(1)}, …, a^{(k)} ∈ {0, 1}^m. Its total size is at most N.

Suppose an algorithm has preprocessing cost P = O(N^p) and query cost Q = O(N^q). Run L = O(log k) independent preprocessings. On each copy, ask the k pairs one after the other, and answer each pair by the majority over the L copies. For each fixed sequence of queries, every answer on one copy is correct with probability at least 2/3, and the copies are independent, so each majority is wrong with probability at most 1/(2k). All k answers are then correct with probability at least 1/2, using L · P + L · k · Q queries. No uncomputation or reuse of a quantum data structure is needed.

By the strong direct product theorem for OR [2] (for every function and every k in [3]), there are constants α, γ > 0 such that every quantum algorithm computing k independent instances of OR_m with at most α k √m queries succeeds with probability at most 2^{−γk}. Choose the constants below so that k ≥ k₀ with 2^{−γk₀} < 1/2. Hence

  L · P + L · k · Q ≥ α k √m.

**Choice of m.** For p ∈ [1/2, 1], take √m = c N^{1−p}/log N with a small constant c. Then m ≤ N, and since k √m = Θ(N/√m) = Θ(N^p log N / c), the term L · P is at most α k √m / 2. So L · k · Q ≥ α k √m / 2, and Q = Ω(√m / log N) = Ω(N^{1−p}/log² N), which gives q ≥ 1 − p − o(1).

For p < 1/2, take m = N/2 and a single pair. Any algorithm answers it with P + Q queries, so P + Q = Ω(√N) by the OR lower bound. Since P = O(N^p) = o(√N), Q = Ω(√N). ∎

**Proof of Theorem 4.** Let f_m decide whether two lists of m distinct elements each share an element. Then Q(f_m) = Ω(m^{2/3}).

Indeed, element distinctness on 2m elements over an alphabet of size Ω(m²) needs Ω(m^{2/3}) queries, already between inputs with all elements distinct and inputs with a unique collision [4, Theorem 2]. Each instance below uses its own private universe of size Θ(m²). Split the list at random into two halves, and run an algorithm for f_m on a constant number of independent splits:
- with no collision, every split is a legal input of f_m, and every answer is "disjoint" except with small error;
- with one collision, each split separates the pair with probability 1/2, and then answers "intersect".

Answering "collision" when at least a quarter of the runs say "intersect" decides element distinctness with bounded error.

Every input query to a list returns one element, so the family of k independent instances on private universes is a legal input of online SetDisjointness. The argument of Theorem 1 then goes through with Q(f_m) = Ω(m^{2/3}) in place of Ω(√m), using the direct product theorem for every function [3]:

  L · P + L · k · Q ≥ α k m^{2/3}, with k = Θ(N/m).

For p ∈ [2/3, 1], take m^{1/3} = c N^{1−p}/log N, so that m ≤ N and L · P ≤ α k m^{2/3}/2. Then Q = Ω(m^{2/3}/log N), so q ≥ 2(1 − p) − o(1).

For p < 2/3, take a single pair with m = N/2, so P + Q = Ω(N^{2/3}) and Q = Ω(N^{2/3}). ∎

**Proof of Corollary 2.** If p + 2q < 1, then q < (1 − p)/2 ≤ 1 − p, which contradicts Theorem 1. ∎

## Proof of Theorem 3

Let t = N^τ. A set is heavy if it has more than t elements, so there are at most N/t heavy sets.

**Preprocessing.**
- Find the heavy sets from the sizes with Grover search, in time Õ(√(|F| · N/t)) = Õ(N^{1−τ/2}), since |F| ≤ N for nonempty sets. Sort their indices.
- For every pair of heavy sets, decide disjointness. Grover search runs over the smaller set, and binary search tests membership in the larger one, in time Õ(√t) per pair when every heavy set has size t. In general the cost is Õ(√min(s_i, s_j)) per pair, where s_i = |F_i|. Over the h ≤ N/t heavy sets the total is at most Σ_{i,j} (s_i s_j)^{1/4} = (Σ_i s_i^{1/4})² ≤ h^{3/2} N^{1/2} ≤ N² t^{−3/2}, by Hölder's inequality and Σ_i s_i ≤ N. So the total is Õ(N^{2−3τ/2}).
- Store the answers in a table.

**Query (i, j).** If both sets are heavy, find their positions in the sorted list of heavy indices by binary search and read the table. Otherwise run Grover search over the light set, with binary search in the other one, in time Õ(√t) = Õ(N^{τ/2}). ∎

## Scripts

`sim/tradeoff_check.py` checks:
- the OR embedding on every bit string of length at most 10;
- that the parameter region of [1, Theorem 1.1] lies inside q < 1 − p;
- that the upper bound of Theorem 3 never falls below the lower bound of Theorem 1.

## Limits

- Theorem 1 is a query lower bound. Theorem 3 needs sorted (or membership) access; with unsorted lists, disjointness of two sets is a claw-finding problem and Grover search alone does not suffice.
- The bounds say nothing about families with additional structure, such as the families built from 3SUM instances in [1], where a sublinear reduction makes the conditional bound meaningful.
- For p ∈ (1/2, 1) the exponent of the query time is open between 1 − p and (2 − p)/3.
- Not formalized in Lean.

## References

1. J. Huang, Y. K. Ko, C. Wang. Quantum fine-grained lower bounds for SetDisjointness via sub-linear reductions from 3SUM. arXiv:2609.40293 (2026).
2. H. Klauck, R. Špalek, R. de Wolf. Quantum and classical strong direct product theorems and optimal time-space tradeoffs. SIAM Journal on Computing 36(5), 2007. arXiv:quant-ph/0402123.
3. T. Lee, J. Roland. A strong direct product theorem for quantum query complexity. Computational Complexity 22, 2013. arXiv:1104.4468.
4. A. Belovs. Adversary lower bound for element distinctness. arXiv:1204.5074, 2012.
5. A. Ambainis. Quantum walk algorithm for element distinctness. SIAM Journal on Computing 37(1), 2007. arXiv:quant-ph/0311001.
6. S. Tani. Claw finding algorithms using quantum walk. Theoretical Computer Science 410(50), 2009. arXiv:0708.2584.

## Use of AI

The proofs, the scripts and this text were produced with the help of Claude Opus 5.5.
