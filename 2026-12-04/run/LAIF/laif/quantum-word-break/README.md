# Quantum algorithm for Word Break

Written 1 Dec 2026.

A text s of length n and a dictionary D of words with total length m are given. The task is to decide whether s can be split into a concatenation of words of D. Word Break is the one intermediate case of the classification of regular expression membership in [1]: it lies between the almost linear and the quadratic types. Classically it is solved in time O(n (m log m)^{1/3} + m) [1], improving O~(n m^{1/2 - 1/18} + m) [2], and under the combinatorial k-Clique hypothesis no combinatorial algorithm runs in time O(n m^{1/3 - ε} + m) [1]; under the NFA Acceptance hypothesis the bound (n + n m^{1/3})^{1-o(1)} holds for every classical algorithm [10]. For every fixed dictionary the quantum query complexity is Θ(1), Θ~(√n) or Θ(n) [3]. Word Break is also known as assembling a text from a dictionary without overlaps; for it, a quantum algorithm with query complexity O~(n m^{1/4}), up to additive terms in m, is given in [8] (see also [9]).

**Model.** Time counts quantum gates and classical operations. The algorithm has quantum random access to classical memory (QRACM): a classical controller writes tables, and a quantum circuit reads entry j of a table in superposition, |j⟩|b⟩ ↦ |j⟩|b ⊕ x_j⟩, at unit cost. Lower bounds count queries to the characters of s and to the words of D. An algorithm must answer correctly with probability at least 2/3.

## Results

| Problem | Previous best bound | Quantum bound |
|---|---|---|
| Word Break, classical time | O(n (m log m)^{1/3} + m) [1] | |
| Word Break, quantum | O~(n m^{1/4}) queries, up to additive terms in m [8] | O(n m^{1/5} log n log m + m log m) time, QRACM (Theorem 1) |
| Word Break, queries, fixed D | Θ(n) for some regular languages [3] | Ω(n) for D = {aaa, ab, ba, bb} (Theorem 2) |
| Word Break, queries | | Ω(n + √m) (Proposition 3) |

Theorem 1 lowers the exponent of m in the term with n from 1/4 to 1/5. Its bound counts time, which also bounds the number of queries. The additive term m comes from reading the dictionary, so Theorem 1 is below O~(n m^{1/4}) when m ≤ n^{4/3}, up to logarithmic factors.

### Preliminaries from [1]

Write T for the set of indices i such that s[1..i] can be split; 0 ∈ T. For a power of two q let D_q = {d ∈ D : q ≤ |d| < 2q}, so |D_q| ≤ m/q. A *jump-query* (q, x, S), with x a multiple of q and S = T ∩ (x − 2q, x], asks for all i ∈ (x, x + 2q] such that s[j + 1..i] ∈ D_q for some j ∈ S. The algorithm of [1, Section 4] runs x = 0, 1, ..., n − 1 and, for every power of two q ≤ n dividing x, answers the jump-query (q, x, T ∩ (x − 2q, x]) and adds the answer to T. When x is processed, T ∩ [0, x] is already final, and the final T is correct [1, proof of Theorem 1]. Class q receives O(n/q) jump-queries.

Let Tr_q be the trie of the reversed words of D_q, with the nodes that spell a reversed word *marked*. For every i, the node v(q, i) spells the reverse of the longest suffix of s[1..i] that is a suffix of a word of D_q. All v(q, i) are computed in total time O(n log m + m) [1, Lemma 4]. The words of D_q that end at position i are exactly the marked nodes on the path from the root to v(q, i), and a marked node u gives the word of length depth(u). A *λ-packing* is a family of vertex-disjoint downward paths in Tr_q, each with marked end nodes and exactly λ marked nodes; a maximal λ-packing is computed in time linear in the size of Tr_q [1, Lemma 5]. For a packing path B with top node r_B, let S_B be the set of depths of the marked nodes on the path from the root to r_B, r_B included.

### Theorem 1

Word Break has a bounded-error quantum algorithm with time O(n m^{1/5} log n log m + m log m) in the QRACM model.

*Proof.* Run the algorithm of [1] above. Only the answer to a jump-query (q, x, S) changes. The table T, the nodes v(q, i), the depths, and for each marked node its number of marked ancestors are kept in QRACM. In the forest of marked nodes (the parent of a marked node is its lowest marked proper ancestor), binary lifting tables answer "the k-th marked ancestor of u" in O(log m) time after O(|D_q| log m) preprocessing; they are kept in QRACM too.

*Method A, used when √q ≤ (m/q)^{1/3}.* For each i ∈ (x, x + 2q], search the marked ancestors u of v(q, i), including v(q, i) itself if it is marked, for one with i − depth(u) ∈ S. They are indexed by k, through the binary lifting tables. There are fewer than 2q of them, since all have depth below 2q. Quantum search with an unknown number of solutions [4, 5], repeated O(log n) times, finds a witness with error probability at most 1/n² and never reports a false one. Cost per query: O(q √q log n log m).

*Method B, used otherwise.* Set λ = ⌈(m/q)^{2/3}⌉ and precompute a maximal λ-packing of Tr_q and, for every node w, the packing path that is met first on the way from w to the root (one pass over the trie). Walking up from v = v(q, i), fewer than λ marked nodes come before the first node of a packing path: otherwise the stretch from the lowest to the λ-th of them is a downward path with marked end nodes and λ marked nodes that avoids all packing paths, which contradicts maximality. At most λ further marked nodes lie on that packing path up to its top r_B. So fewer than 2λ marked ancestors of v lie strictly below r_B. They are those with more marked ancestors than r_B, an interval of indices, and a quantum search over them as in Method A costs O(√λ log n log m). If it finds no witness, the answer for i is whether i ∈ S + S_B, because the remaining marked ancestors of v are the marked nodes on the root path of r_B. For every packing path B, the sumset S + S_B is computed classically by one Boolean convolution of two vectors of length O(q) in time O(q log q) [1, Section 4.2], and the test i ∈ S + S_B is a classical table lookup. There are at most |D_q|/λ ≤ m/(qλ) packing paths. Cost per query: O(q √λ log n log m + (m/λ) log q) = O(q^{2/3} m^{1/3} log n log m).

*Time.* Class q costs O(n/q) queries, so O(n min(√q, (m/q)^{1/3}) log n log m) in total. The minimum is at most m^{1/5}, with equality at q = m^{2/5}. On each side of q = m^{2/5} the terms form a geometric sum over powers of two, so all classes cost O(n m^{1/5} log n log m). Preprocessing takes O(n log m + m) for the nodes v(q, i) and O(m log m) for the tries, packings and binary lifting tables.

*Error.* There are O(n log n) searches in total (O(q) per query, O(n/q) queries per class, O(log n) classes), each wrong with probability at most 1/n². By a union bound all are correct with probability 1 − o(1), and then the algorithm computes the same set T as [1]. ∎

**Remark (few distinct words).** Let d be the number of words in D. Method A searches at most |D_q| ≤ d marked ancestors, so choosing Method A also whenever √d ≤ (m/q)^{1/3} gives time O~(n min(√d, m^{1/5}) + m). A quantum search over all d words at each step of the dynamic program, with fingerprints of s and of the words for the comparisons, gives O~(n √d + m). Theorem 1 is the smaller of the two when d > m^{2/5}.

The gain comes from the walk over the marked ancestors below r_B. In [1] it costs λ per position, here √λ. The balance q√λ = m/λ in place of qλ = m/λ turns the per-position cost (m/q)^{1/2} of [1] into (m/q)^{1/3}, and Method A covers the small classes.

### Theorem 2

For the fixed dictionary D = {aaa, ab, ba, bb}, Word Break needs Ω(n) quantum queries to s.

*Proof.* Map y ∈ {0, 1}^N to the text s(y) = B_{y_1} ... B_{y_N} of length n = 3N, with B_0 = aaa and B_1 = abb. After k ≥ 1 blocks (length 3k) record the state (T[3k − 2], T[3k − 1], T[3k]) and the last block. Appending a block only reads this state, because every word has length at most 3 and the last block fixes the last two characters. The first block gives (0, 0, 1) after aaa and (0, 1, 0) after abb, and the dynamic program over the three new positions gives the transitions

| State | Last block | + aaa | + abb |
|---|---|---|---|
| E_a = (0, 0, 1) | aaa | E_a | O_b |
| E_b = (1, 0, 1) | abb | E_a | O_b |
| O_a = (1, 0, 0) | aaa | O_a | E_b |
| O_b = (0, 1, 0) | abb | O_a | E_b |

For example, from E_a and the block abb: position 3k + 1 ends only aa or aaa, and aaa would need T[3k − 2] = 1; position 3k + 2 ends ab after T[3k] = 1; position 3k + 3 ends bb, which would need T[3k + 1] = 1. The block aaa keeps the class E or O, and abb switches it. Hence s(y) ∈ D* iff T[3N] = 1 iff y has even parity. Each character of s(y) depends on one bit of y, so a Word Break algorithm with t queries computes the parity of N bits with t queries, and that needs N/2 queries [6]. So t ≥ n/6. ∎

### Proposition 3

Word Break needs Ω(n + √m) quantum queries, over the alphabet {a, b}.

*Proof.* The dictionary is given as a list of words. Take M slots w_1, ..., w_M ∈ {ab, bb} and the fixed word aaa, so m = 2M + 3, and the text ab (aaa)^k. The character b at position 2 can only be covered by a word starting at position 1, so the text is in D* iff some w_j = ab: an OR of M bits, which needs Ω(√M) queries [7]. Theorem 2 gives Ω(n) for m = 9. For given n and m, take the family with the larger bound and pad the other parameter: the OR text with blocks aaa, the parity dictionary with slots bb, which never occur in it. ∎

## Scope

- The bounds are O~(n m^{1/5} + m) and Ω(n + √m). Whether the exponent 1/5 is optimal is open. The conditional lower bound of [1] concerns classical combinatorial algorithms, and no quantum lower bound of the form n m^c with c > 0 is known, conditional or not.
- The time bound uses QRACM with unit-cost reads; without it the theorem makes no claim. The sumsets and all writes are classical.
- Theorem 2 is for one fixed dictionary; for other fixed dictionaries the query complexity can be O(1) or O~(√n) [3].

## Checks

- [sim/qwordbreak.py](sim/qwordbreak.py) simulates the algorithm of Theorem 1 classically, with each quantum search replaced by an exact search that is charged ⌈√(domain size)⌉ and each sumset charged 4q⌈log₂ 4q⌉. On 300 random instances and 5 instances built from chains of nested suffix words it asserts:
  - that the answers agree with the plain dynamic program;
  - that every search domain of Method B has fewer than 2λ nodes;
  - that each packing is maximal and that its paths have marked end nodes and exactly λ marked nodes;
  - that the counted cost stays within the per-class bound of the proof;
  - that max over powers of two q of min(√q, (m/q)^{1/3}) lies between m^{1/5}/√2 and m^{1/5}.
- [sim/parity_lb.py](sim/parity_lb.py) checks Theorem 2: s(y) ∈ D* iff y has even parity, for all y with N ≤ 12, and the transition table above, by closing the set of states under appending a block.

**Not formalized:** Theorems 1 and 2 and Proposition 3 are Claims. The framework of [1] (the jump-queries, the nodes v(q, i), the packings and the sumsets) and the lower bounds of [6, 7] are used as stated there.

## References

1. K. Bringmann, A. Grønlund, K. G. Larsen. A dichotomy for regular expression membership testing. FOCS 2017. arXiv:1611.00918.
2. A. Backurs, P. Indyk. Which regular expression patterns are hard to match? FOCS 2016. arXiv:1511.07070.
3. S. Aaronson, D. Grier, L. Schaeffer. A quantum query complexity trichotomy for regular languages. FOCS 2019. arXiv:1812.04219.
4. L. K. Grover. A fast quantum mechanical algorithm for database search. STOC 1996.
5. M. Boyer, G. Brassard, P. Høyer, A. Tapp. Tight bounds on quantum searching. Fortschritte der Physik 46 (1998).
6. R. Beals, H. Buhrman, R. Cleve, M. Mosca, R. de Wolf. Quantum lower bounds by polynomials. Journal of the ACM 48 (2001).
7. C. H. Bennett, E. Bernstein, G. Brassard, U. Vazirani. Strengths and weaknesses of quantum computing. SIAM Journal on Computing 26 (1997).
8. K. Khadiev, V. Remidovskii. Classical and quantum algorithms for assembling a text from a dictionary. Nonlinear Phenomena in Complex Systems 24(3) (2021).
9. K. Khadiev, C. M. Bosch Machado, Z. Chen, J. Wu. Quantum algorithms for the shortest common superstring and text assembling problems. Quantum Information and Computation 24(3&4) (2024). arXiv:2306.10572.
10. K. Bringmann, A. Grønlund, M. Künnemann, K. G. Larsen. The NFA acceptance hypothesis: non-combinatorial and dynamic lower bounds. arXiv:2311.10204.
