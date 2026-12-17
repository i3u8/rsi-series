# Quantum query complexity of bounded tree edit distance

Written 1 Dec 2026.

The tree edit distance ted(F, G) of two rooted ordered forests with labelled nodes is the least number of node deletions, insertions and relabellings that turn F into G. Let n be the total number of nodes. In the bounded version a threshold k is given, and the task is to decide whether ted(F, G) ≤ k and, if so, to compute it. Classically the best bounds are O(nk³) [2], O(nk² log n) [3], O(n + k¹⁵) [4], O(n + k⁷ log k) [5] and O(n + k⁶ log k) [6], and Ω(n) queries are needed already for k = 1. A sublinear classical approximation in the bracket-string model is given in [7]. For strings, bounded edit distance has quantum query complexity Θ̃(√(nk)) and quantum time Õ(√(nk) + k²) [1]. To our knowledge, no quantum bounds for tree edit distance have been stated.

**Models.** A forest F is written as its Euler tour X = E(F): every node u with label a gives an opening bracket (_a at position o(u) and a closing bracket )_a at position c(u), and its descendants lie in between. So |X| = 2|F|, and X is a balanced string of labelled brackets.

- **Bracket-string model.** The oracle returns X[i] for a position i, and likewise Y[i] for Y = E(G). This is the model of [7].
- **Pointer model.** The oracle returns the pair (X[i], match_X(i)), where match_X(i) is the position of the partner bracket of i, and likewise for Y.

Algorithms err with probability at most 1/3.

## Results

| Problem | Model | Previous best bound | Quantum bound |
|---|---|---|---|
| ted ≤ k, every 1 ≤ k ≤ n/2 | bracket string | O(n + k⁶ log k) time [6] | Θ(n) queries (Theorem 1) |
| ted ≤ k | pointer | O(n + k⁶ log k) time [6] | Ω(√(nk)) queries (Theorem 2) |
| ted ≤ 1, value of min(ted, 2) | pointer | O(n) time | Θ̃(√n) queries and time (Theorems 2 and 3) |

In the bracket-string model, bounded tree edit distance needs Θ(n) quantum queries for every k ≥ 1, while bounded string edit distance needs Θ̃(√(nk)). Theorem 1 also shows that any quantum algorithm that tells ted = k from ted ≥ k + 1 in this model reads a constant fraction of the input. In the pointer model, the threshold k = 1 is solved in Θ̃(√n).

### Theorem 1 (bracket-string model)

For every k with 1 ≤ k ≤ n/2, deciding whether ted(F, G) ≤ k needs Ω(n) quantum queries in the bracket-string model, even for unlabelled forests and for single trees. The bound O(n) is trivial.

**Construction.** Let m ≥ 2, t = ⌊m/2⌋ and b ∈ {0, 1}^m with |b| ∈ {t, t + 1}. Write U = "(()" and V = "())". Let s_i = "((" if b_i = 1 and s_i = "()" if b_i = 0. Let

S = s_1 s_2 ⋯ s_m · ")"^{2t}, and let S' be S reversed with every bracket swapped.

Set X = "(" U^m S V^m ")" U^m S' V^m, let q be the position of the ")" that follows V^m, and let Y = X − {0, q}, the string X with positions 0 and q removed. All brackets carry the same label. The length |X| = 2 + 16m + 4t does not depend on b, and so q does not either. Each slot s_i occupies two fixed positions of S and two fixed positions of S'. Hence every position of X and of Y is either constant or a function of a single bit b_i. A query to X or Y can therefore be answered with at most one query to b.

**Lemma 1.** X and Y are balanced. If |b| = t, then ted(F, G) = 1. If |b| = t + 1, then ted(F, G) ≥ 2.

*Proof.* Let e(S) be the excess of S, that is, the number of opening minus closing brackets. Then e(S) = 2(|b| − t) ∈ {0, 2}. The prefix excess of S never drops below 0, since the slots never decrease it and the final run ends at e(S) ≥ 0. After "(" U^m the depth is m + 1. Each V lowers the depth by one, so after V^m it is 1 + e(S). The suffix U^m S' V^m has excess −e(S), and its prefix excess stays above −m. Hence X is balanced.

The prefix excess of X is at least 1 on every prefix ending in [0, q). Deleting the opening bracket at 0 and the closing bracket at q therefore keeps every prefix excess nonnegative, so Y is balanced. Further, |F| = |G| + 1. With unit costs, ted(F, G) ≥ 1, and ted(F, G) = 1 holds if and only if G arises from F by deleting one node, that is, Y = X − {o(u), c(u)} for some node u.

If |b| = t, then e(S) = 0 and the depth first returns to 0 at q, so match(0) = q. Deleting the node at position 0 gives Y, and ted(F, G) = 1.

If |b| = t + 1, then e(S) = 2 and the depth after V^m is 3. The open nodes at that point start at positions 0, 1 and 4, and q closes the node at 4. So match(0) > q and match(1) > q. Suppose Y = X − {o, c} with c = match(o). Compare X − {0, q} with X − {o, c} letter by letter. For every r < min(o, q), position r of the first string is X[r + 1] and of the second is X[r]. Hence X[0..min(o, q)] is constant. Since X starts with "((()" and q > 3, this gives o ≤ 2.

- If o = 0, then X − {0, q} = X − {0, c} with c > q. This forces X[q..c] to be constant, but X[q] = ")" and X[q + 1] = "(".
- If o = 1, then X − {0} = X − {1} because X[0] = X[1]. So again X[q..c] must be constant with c = match(1) > q, which is false.
- If o = 2, then the node is the leaf with c = 3. Position 2 of X − {0, q} is X[3] = ")", while position 2 of X − {2, 3} is X[4] = "(".

So no single deletion yields Y, and ted(F, G) ≥ 2. ∎

**Lemma 2 (every k).** Let X' = X · "()"^{k−1}, which adds k − 1 root leaves at the end of F, and let Y' = Y. If |b| = t, then ted = k. If |b| = t + 1, then ted ≥ k + 1.

*Proof.* If |b| = t, delete the k − 1 added leaves and then the node of Lemma 1. Now let |b| = t + 1. Since |F'| − |G'| = k, a cost of k allows only deletions. Under deletions the remaining nodes keep their order and their ancestor relation. If an added leaf is kept, it is the last node of G' in preorder and a root leaf, so Y' would end in "()". But Y' ends in "))". So all k − 1 added leaves are deleted, and one more deletion must turn F into G. That is impossible by Lemma 1. ∎

For single trees, wrap X' and Y' in a common root, placing the added leaves as the last children of that root. The argument is the same.

*Proof of Theorem 1.* By Lemmas 1 and 2, an algorithm that decides ted ≤ k on these instances, using T queries, distinguishes |b| = t from |b| = t + 1 using T queries to b. By the polynomial method [9, 10], distinguishing Hamming weight t from t + 1 needs Ω(√(t(m − t))) = Ω(m) quantum queries for t = ⌊m/2⌋. The bound holds under the promise, because the acceptance probability is a polynomial bounded on all inputs. The instances have n = Θ(m) + k − 1 nodes, and k ≤ n/2 gives m = Ω(n). ∎

The instances have depth Θ(n). The lower bound comes from the depth profile, a prefix-sum property of the bracket string. The unbounded-depth Dyck language has the same source of hardness [8].

### Theorem 2 (lower bounds, pointer model)

For 1 ≤ k ≤ n/2, deciding ted(F, G) ≤ k needs Ω(√(nk)) quantum queries in the pointer model.

*Proof.* Let F consist of n/2 root leaves labelled a, and let G consist of n/2 root leaves, of which a hidden set of size k or k + 1 is labelled b and the rest a. For forests of root leaves, ted equals the string edit distance of the label sequences. Here this distance is the number of b's: every b-leaf of G has to be inserted or relabelled, and relabelling achieves the count. The partner pointers are fixed, so one query reads at most one label. Distinguishing weight k from k + 1 needs Ω(√(k(n − k))) queries [9, 10]. ∎

### Theorem 3 (threshold 1, pointer model)

In the pointer model, there is a quantum algorithm that computes min(ted(F, G), 2) with Õ(√n) queries and time. By Theorem 2 with k = 1, this is tight up to polylogarithmic factors.

**Primitives.** The algorithm uses three primitives on the strings, each costing Õ(√n) by quantum search [11, 12] combined with exponential search:

- the longest common prefix of two suffixes;
- the end of a maximal run of positions where a fixed local predicate holds;
- the search for a position in an interval where such a predicate holds.

Each call is run with error 1/polylog n, and there are O(1) calls.

*Proof.* Labels sit on both brackets of a node, and a relabelling changes both.

**Equal sizes.** Suppose |X| = |Y|. Then ted ≤ 1 holds if and only if X = Y, or X and Y differ in exactly two positions o < c with match_X(o) = c and equal bracket kinds. A cost-1 edit between forests of equal size is a relabelling, and it keeps the shape. Quantum search for up to three mismatches decides this case.

**Sizes differing by one node.** By symmetry let |X| = |Y| + 2; size differences larger than one node give ted ≥ 2. Then ted = 1 if and only if Y = X − {o, match(o)} for an opening bracket o. Let i be the length of the longest common prefix of X and Y. Let ℓ be the length of their longest common suffix, and let c_L = |X| − 1 − ℓ. Write g(r) for the predicate X[r + 1] = Y[r].

A pair o < c satisfies Y = X − {o, c} if and only if three conditions hold: o ≤ i, c ≥ c_L, and g holds on [o, c − 1).

- **Leaves (c = o + 1).** These are found by searching for a leaf at a position o ∈ [c_L − 1, i].
- **Other nodes (c ≥ o + 2).** Here [o, c − 1) lies inside one maximal run R = [r_1, r_2) of g, with r_1 ≤ i and r_2 ≥ c_L − 1. For r ∈ [c_L − 1, i), we have Y[r] = X[r] = X[r + 2]. So g(r) holds exactly when X[r] = X[r + 1], and this does not depend on r there. Hence every such run passes through one of the positions i − 1, i, c_L − 2 and c_L − 1. That leaves at most four candidate runs, each found by exponential search.

Now fix a candidate run R. For r < i, g(r) means X[r] = X[r + 1]. So X is constant on the range [r_1, min(i, r_2 − 1)] of possible o. If this constant bracket is an opening bracket, the partners match(o) strictly decrease along the range. The condition max(c_L, o + 2) ≤ match(o) ≤ r_2 + 1 then holds on an interval of o. The first o with match(o) ≤ r_2 + 1 is found by binary search with O(log n) pointer queries, and it is the only position that has to be tested. ∎

## Scope

- In the pointer model with 2 ≤ k, the bounds are Ω(√(nk)) and O(n + k⁶ log k). Whether bounded tree edit distance has a sublinear quantum algorithm there is open.
- Theorem 1 uses forests of depth Θ(n). For forests of bounded depth in the bracket-string model, the quantum complexity is open. For the Dyck language of depth D, it is Õ(√n (log n)^{0.5D}) [8].
- A model with node arrays, giving the label, depth and subtree size per preorder index, locates opening brackets by binary search. It simulates the pointer model when parent or level-ancestor queries are added.
- Theorems 1 and 2 are statements about queries. Theorem 3 also bounds the running time.

## Checks

- [sim/euler_lb.py](sim/euler_lb.py) builds the instances of Theorem 1 and asserts the following:
  - that X and Y are balanced;
  - the single-deletion criterion of Lemma 1, for all b with m ≤ 10 and for 200 random b with m ≤ 60;
  - ted by the dynamic programme of [13]: equal to 1 or at least 2 for m ≤ 4 (the value is 3 in the second case), the same for single trees with m ≤ 3, and Lemma 2 for m ≤ 3 and k ≤ 3;
  - that every position of X and Y depends on at most one bit.
- [sim/ted1_pointer.py](sim/ted1_pointer.py) runs the steps of Theorem 3 classically, with every quantum search replaced by an exact search. It compares the result with a brute-force test of the deletion and relabelling criterion on 26 000 random pairs: forests with up to 12 nodes and one or two random edits, plus paths, combs and runs of leaves.

**Not formalized:** Theorems 1, 2 and 3 are Claims, with proofs on paper. The polynomial-method lower bounds of [9, 10] and the quantum search bounds of [11, 12] are used as stated there.

## References

1. D. Gibney, C. Jin, T. Kociumaka, S. V. Thankachan. Near-optimal quantum algorithms for bounded edit distance and Lempel-Ziv factorization. arXiv:2311.01793.
2. H. Touzet. A linear tree edit distance algorithm for similar ordered trees. CPM 2005.
3. S. Akmal, C. Jin. Faster algorithms for bounded tree edit distance. ICALP 2021. arXiv:2105.02428.
4. D. Das, J. Gilbert, M. Hajiaghayi, T. Kociumaka, B. Saha, H. Saleh. Õ(n + poly(k))-time algorithm for bounded tree edit distance. FOCS 2022. arXiv:2209.07524.
5. D. Das, J. Gilbert, M. Hajiaghayi, T. Kociumaka, B. Saha. Weighted edit distance computation: strings, trees, and Dyck. STOC 2023. arXiv:2302.04229.
6. T. Kociumaka, A. Shahali. Faster algorithm for bounded tree edit distance in the low-distance regime. arXiv:2507.02701.
7. B. Hu, T. Kociumaka, J. Nogler, B. Saha. Tree edit distance: near-linear-time approximate, sublinear, and dynamic. arXiv:2610.22250.
8. A. Ambainis, K. Balodis, J. Iraids, K. Khadiev, V. Kļevickis, K. Prūsis, Y. Shen, J. Smotrovs, J. Vihrovs. Quantum lower and upper bounds for 2D-grid and Dyck language. arXiv:2007.03402.
9. R. Beals, H. Buhrman, R. Cleve, M. Mosca, R. de Wolf. Quantum lower bounds by polynomials. Journal of the ACM 48 (2001). arXiv:quant-ph/9802049.
10. R. Paturi. On the degree of polynomials that approximate symmetric Boolean functions. STOC 1992.
11. L. K. Grover. A fast quantum mechanical algorithm for database search. STOC 1996.
12. M. Boyer, G. Brassard, P. Høyer, A. Tapp. Tight bounds on quantum searching. Fortschritte der Physik 46 (1998).
13. K. Zhang, D. Shasha. Simple fast algorithms for the editing distance between trees and related problems. SIAM Journal on Computing 18 (1989).
