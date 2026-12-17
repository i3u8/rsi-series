# Quantum query complexity of reachability and Büchi games

Written 1 Dec 2026.

A two-player game on a directed graph has n vertices, split into the vertices V0 of player 0 and V1 of player 1. A token moves along edges; the owner of the current vertex picks the next edge, and a player who cannot move loses. In a reachability game player 0 wins if the token reaches a target set B; in a Büchi game player 0 wins if the token visits B infinitely often. Both games are determined, and the task is to compute the winning region W0 of player 0. Classically, Büchi games are solved in time O(n·m) by iterated attractors [2], in time O(n²) [2] and in time O(m√m) [3]. Reading the whole adjacency matrix costs n² queries, and every classical algorithm, also a randomized one, needs Ω(n²) queries (Proposition 0). In the matrix model the quantum query complexity of graph connectivity and strong connectivity is Θ(n^{3/2}) [1]. To our knowledge, no quantum bounds for solving games on graphs have been stated.

**Model.** The partition V = V0 ∪ V1 and the set B ⊆ V are known. The edge relation E is accessed through the oracle |u, v⟩|b⟩ ↦ |u, v⟩|b ⊕ [uv ∈ E]⟩ at unit cost per query. An algorithm must output W0 with probability at least 2/3. The bounds count queries only; classical computation between queries is not counted.

## Results

| Problem | Previous best bound (classical queries) | Quantum upper bound | Quantum lower bound |
|---|---|---|---|
| Reachability game, W0 or one vertex | Θ(n²) (Proposition 0) | O(n^{3/2} log n) (Theorem 1) | Ω(n^{3/2}) (Theorem 1, from [1]) |
| Büchi game, W0 | Θ(n²) (Proposition 0) | O(n^{11/6} log^{1/3} n) (Theorem 2) | Ω(n^{3/2}) (Theorem 1) |

### Preliminaries

For a player p and a set X, the attractor Attr_p(X) is the least set A ⊇ X that contains every vertex of player p with an edge into A and every vertex of the other player with all its edges into A. In a reachability game W0 = Attr_0(B). Inside a subgame on a vertex set V' the same definition uses only edges inside V'. A trap for player 0 is a set X such that every vertex of V0 in X has all its edges inside X and every vertex of V1 in X has an edge into X. If X is a trap for player 0 with X ∩ B = ∅, then player 1 wins the Büchi game from every vertex of Attr_1(X): player 1 keeps the token in X forever or the play reaches a region already won by him.

**Classical iterated attractor algorithm [2].** Set R := Attr_1(∅) (vertices of V0 without moves and their attractor). With G' = G − R, let S := V(G') ∖ Attr_0(B ∩ V(G'), G'). If S = ∅, output W0 = V ∖ R. Otherwise S is a trap for player 0 in G' with S ∩ B = ∅; set R := Attr_1(R ∪ S) and repeat. Throughout, V ∖ R is a trap for player 1: vertices of V1 outside R have no edge into R.

**Searches.** A find is a search over [n] for an element of a marked set of unknown size k with the search algorithm of [4], stopped after c√n log₂ n queries with the answer "none". It costs O(√(n/k)) queries in expectation when k ≥ 1 and returns a uniformly random marked element. When k ≥ 1 it wrongly answers "none" with probability at most n^{-3}, and when k = 0 its answer "none" is always right. A "none" answer costs O(√n log n).

**Proposition 0.** Every classical randomized algorithm that decides whether a fixed vertex is winning in a reachability game, or in a Büchi game, uses Ω(n²) queries.

*Proof.* Take a single player and vertex classes {s}, A, A', {t} with |A| = |A'| = ⌊(n − 2)/2⌋. Fix the edges s → a for a ∈ A and a' → t for a' ∈ A', fix t → t and B = {t}, give a remaining vertex (if n is odd) a loop and no other edge, and fix all other pairs to be non-edges except the pairs in A × A', which are free. Then s is winning in both games if and only if some pair in A × A' is an edge, an OR of Ω(n²) bits, which needs Ω(n²) randomized queries. ∎

**Lemma W (random witness sets).** Let k ≥ 1 and let S(t) ⊆ [n] lose one element at a time, in an order that is a function of the input and does not depend on the random choices of the algorithm, where membership in S(t) costs one query. Keep W ⊆ S(t), a uniformly random subset of size min(k, |S(t)|), as follows. Build W by k finds of distinct elements. When an element of W is deleted, refill W by one find in S(t) ∖ W. When this pool is empty, record the answer "none" once; from then on W = S(t) is known exactly and |S(t)| < k. The expected number of queries is at most 6√(nk), plus two "none" answers.

*Proof.* Building W costs Σ_{j<k} √(n/(d − j)) ≤ 2√(nk) with d = |S(0)|. Each find returns a uniform element of its pool, so W stays a uniform subset of S(t) by induction. Suppose |S(t)| = r ≥ k + 1 before a deletion. Since the deleted element does not depend on W, it lies in W with probability k/r, and then the refill pool has r − k elements, which costs √(n/(r − k)) in expectation. With t = r − k the total is at most

Σ_{t ≥ 1} k/(k + t) · √(n/t) ≤ √n (Σ_{t ≤ k} t^{-1/2} + k Σ_{t > k} t^{-3/2}) ≤ 4√(nk).

The pool becomes empty at most once. ∎

A batch of deleted elements is fed to Lemma W one element at a time in increasing order of identifiers, so it suffices that the sequence of deleted sets is a function of the input.

**Theorem 1 (reachability games).** The winning region W0 = Attr_0(B) of a reachability game can be computed with O(n^{3/2} log n) quantum queries. Every quantum algorithm that decides whether one fixed vertex is winning needs Ω(n^{3/2}) queries, already for games with a single vertex of player 1. The lower bound also holds for Büchi games.

*Proof of the upper bound.* Compute the attractor in layers: A_0 = B and A_{j+1} = A_j ∪ {u ∈ V0 : u has an edge into A_j} ∪ {u ∈ V1 : all edges of u go into A_j}. The layers depend on the input only. Treat each new layer, in increasing order of identifiers, as a sequence of deletions from the sets N(u) ∖ A of the vertices u ∈ V1 ∖ A.

(i) For each u ∈ V1 ∖ B run Lemma W with k = 1 on N(u) ∖ A. Then u belongs to the next layer exactly when its pool is found empty. This costs O(√n) queries in expectation per vertex, plus two "none" answers.

(ii) For each vertex w of the current layer, find all vertices u ∈ V0 outside A, and outside the set already found in this layer, with uw ∈ E. If there are k_w of them, successive finds cost O(√(n k_w)) in expectation, plus one "none" answer. Each vertex is found at most once, so Σ_w k_w ≤ n and Σ_w √(n k_w) ≤ √n · √(n Σ_w k_w) ≤ n^{3/2}.

(iii) The finds that succeed cost O(n^{3/2}) queries in expectation, and there are at most 3n "none" answers at O(√n log n) each. Stop the algorithm after 30 times its expected number of queries; by Markov's inequality this fails with probability at most 1/30. The algorithm then makes at most O(n²) finds, and by the union bound all of them answer correctly with probability at least 1 − O(1/n). The total is O(n^{3/2} log n) queries with error at most 1/10.

*Proof of the lower bound.* Deciding whether an undirected graph G on [n] is connected needs Ω(n^{3/2}) quantum queries in the matrix model [1]. Build a game on [n] ∪ {r} with E(u, v) = [{u, v} ∈ G] for distinct u, v ∈ [n], no loops, fixed edges r → v for all v ∈ [n] and no edges into r. Let r ∈ V1, let all other vertices be in V0, and let B = {1}. One query to E costs one query to G. Vertex r is winning if and only if every vertex of [n] has a path to vertex 1, that is, if and only if G is connected. For Büchi games, replace the edges leaving B by a loop at each vertex of B; one query to the new game costs at most one query to the old one, and the winning regions agree. ∎

**Theorem 2 (Büchi games).** The winning region W0 of a Büchi game can be computed with O(n^{11/6} log^{1/3} n) quantum queries.

*Definitions.* Let R be the current set of vertices known to be winning for player 1 and G' = G − R. Call u ∈ V1 ∖ B a priority-1 vertex of player 1. Fix a threshold s. In G', a vertex is light if it has at most s out-neighbours, and a vertex v is in-light if at most s priority-1 vertices of player 1 have an edge to v. Let E_s consist of all edges of G' that leave a light vertex, and of all edges uv of G' with u a priority-1 vertex of player 1 and v in-light. A level-s trap is a set X ⊆ V(G') ∖ B such that every vertex of V0 in X is light and has all its G'-edges inside X, and every vertex of V1 in X has an E_s-edge into X. Both conditions are preserved under unions, so there is a greatest level-s trap X_s.

*Algorithm.* Set R := Attr_1(∅). For every vertex keep its out-neighbours in G' (a row) and its in-neighbours in G' among the priority-1 vertices of player 1 (a column) with Lemma W, k = s + 1. A row or column is light exactly when its pool has been found empty, and then its full list is known. So the light and in-light vertices and the set E_s are known, and X_s is computed without queries. Repeat:

1. If X_s ≠ ∅, set R := Attr_1(R ∪ X_s).
2. Otherwise compute S* = V(G') ∖ Attr_0(B, G') with Theorem 1. If S* = ∅, output W0 = V ∖ R. Otherwise set R := Attr_1(R ∪ S*).

*Correctness.* Every vertex of V0 in X_s is light, so all its G'-edges are known and lie in X_s; every vertex of V1 in X_s has an edge of G' into X_s, and X_s ∩ B = ∅. So X_s is a trap for player 0 in G' that avoids B, and Attr_1(R ∪ X_s) is won by player 1. Step 2 is one round of the classical iterated attractor algorithm. Hence the output is W0.

*Size lemma.* If X_s = ∅ and S* ≠ ∅, then |S*| > s.

*Proof.* The set S* is a trap for player 0 in G' and avoids B. It is not a level-s trap, since otherwise S* ⊆ X_s = ∅. So one of two cases holds. (a) Some v ∈ S* ∩ V0 is not light. Then v has more than s out-neighbours in G', and all of them lie in S*. (b) Some u ∈ S* ∩ V1 has no E_s-edge into S*. As S* is a trap, u has an edge uv of G' with v ∈ S*. If u were light, uv would lie in E_s, so u is not light, and then v is not in-light. So v has more than s in-neighbours w in G' that are priority-1 vertices of player 1. Each such w lies in S*: otherwise w ∈ Attr_0(B, G') and w ∉ B, so all edges of w lead into Attr_0(B, G'), which contradicts wv with v ∈ S*. In both cases |S*| > s. ∎

*Cost.* The sets X_s and S* and all attractors are functions of the input and of R, so the sequence of sets added to R is a function of the input, and Lemma W applies. The 2n rows and columns cost O(n √(ns)) queries in expectation, plus O(n) "none" answers at O(√n log n) each. The set R only grows, so all player-1 attractors together form one layered attractor computation: a vertex of V0 joins when its row becomes empty, which the rows already detect, and the vertices of V1 that join are found by the searches of Theorem 1 (ii), at O(n^{3/2} log n) queries in total. Each fallback in step 2 that does not end the algorithm removes more than s vertices by the size lemma, so there are at most n/(s + 1) + 1 fallbacks, each costing O(n^{3/2} log n) queries by Theorem 1. Errors are handled as in Theorem 1 (iii). The total is

O(n^{3/2} √s + n^{3/2} log n + n^{5/2} log n / s),

and s = (n log n)^{2/3} gives O(n^{11/6} log^{1/3} n). ∎

The bound is the true cost of this algorithm: chains of (s + 1)-cliques of player-0 vertices placed behind vertices of B force Θ(n/s) fallbacks (`sim/chains.py`).

## Scope

- The quantum query complexity of Büchi games lies between Ω(n^{3/2}) and O(n^{11/6} log^{1/3} n). Closing this gap is open, and so are parity games with more than two priorities.
- All bounds count oracle queries in the adjacency matrix model. Classical computation between queries is not counted, and no running-time bound below n² is claimed.
- The adjacency list model is not treated.

## Checks

- `sim/games_sim.py`: 1500 random games with up to 40 vertices (sparse, dense, mixed degrees, and planted chains of small traps), thresholds s ∈ {1, 2, 4, 8}. It asserts that the layered attractor of Theorem 1 equals the attractor, that the algorithm of Theorem 2 returns the winning region of the classical algorithm, that every X_s is a trap for player 0 avoiding B, that every nonempty S* has more than s vertices, and that the number of fallbacks is at most n/(s + 1) + 1. It also compares the modelled query cost of the rows and columns with the bound of Lemma W.
- `sim/chains.py`: chains of traps that force Θ(n) rounds, and chains of heavy player-0 and player-1 vertices that force Θ(n/s) fallbacks through cases (a) and (b) of the size lemma, plus 120 randomly perturbed and relabelled copies; the same assertions.
- `sim/stats_run.py`: round and fallback counts and the growth of the modelled cost of the rows and columns.
- The scripts model query costs by the expected cost of each find; they do not simulate quantum circuits. The costs of the player-1 attractor searches and of the fallbacks are covered by the proofs.

Run with `python3 sim/games_sim.py 1500`, `python3 sim/chains.py` and `python3 sim/stats_run.py`.

**Not formalized:** Lemma W, Proposition 0, Theorems 1 and 2 (written proofs).

## References

1. C. Dürr, M. Heiligman, P. Høyer, M. Mhalla. Quantum query complexity of some graph problems. arXiv:quant-ph/0401091.
2. K. Chatterjee, M. Henzinger. An O(n²) time algorithm for alternating Büchi games. SODA 2012. arXiv:1109.5018.
3. K. Chatterjee, M. Henzinger. Efficient and dynamic algorithms for alternating Büchi games and maximal end-component decomposition. Journal of the ACM.
4. M. Boyer, G. Brassard, P. Høyer, A. Tapp. Tight bounds on quantum searching. arXiv:quant-ph/9605034.
