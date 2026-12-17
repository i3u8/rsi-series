# Time and space for exact shortest paths in batch-dynamic CONGEST

Posted 2026-12-02.

## Result

| Setting | Previous bound | Our bound | Status |
|---|---|---|---|
| Batch-dynamic CONGEST [1], exact single-source shortest paths, one weight decrease or one weight increase per batch, S bits of stored state per node, hop diameter O(log n) | O(D) rounds with O(m log n) bits per node [1, Thm 5.2]; Ω(D) rounds; no lower bound in terms of space | Every algorithm with S bits per node needs Ω(min(√n / log n, n log n / (S + 1))) rounds for a single decrease or increase, deterministic or randomized, on graphs of hop diameter O(log n) | Claim; the counting step and the parameter choice in Lean |
| Same model, unweighted breadth-first distances and directed reachability (one edge marked per batch), (3 − ε)- and (5 − ε)-approximate distances (one weight decrease) | O(D) rounds with O(m log n) bits per node [1, Thm 5.2]; no lower bound in terms of space | Ω(min(√n / log² n, n / (S + 1))) rounds, deterministic or randomized, on graphs of hop diameter O(log n); for (5 − ε)-approximate distances Ω(min(n^{1/3} / log^{4/3} n, (n / (S log² n))^{1/3}, √n / S)) rounds, deterministic | Claim; the counting step and the parameter choice in Lean |

The model of [1] asks whether some problem has a time-space tradeoff, that is, optimal time and optimal space
cannot be reached by one algorithm. Exact single-source shortest paths is such a problem. With unrestricted state,
one weight decrease is handled in O(D) rounds [1]. With O(log n) bits per node, which is enough to store the
distance to the source, the same decrease costs Ω(√n / log n) rounds on graphs whose hop diameter is O(log n),
and an update in O(log n) rounds needs Ω(n) bits at some node. The same tradeoff holds, with one more logarithmic
factor, for unweighted breadth-first distances, for directed reachability with any approximation of the hop
distance, and for (3 − ε)-approximate distances. For (5 − ε)-approximate distances it holds for deterministic algorithms
with n^{1/3} in place of √n.

In static CONGEST with a bound on the memory of each node during the computation, round lower bounds for listing
cliques were shown in [3]. Here local computation and working memory during an update are unbounded, and only the
state kept between batches is bounded.

## Model

The batch-dynamic CONGEST model of [1, Section 4]: a connected network of n nodes with unique identifiers and
synchronous rounds, in which every edge carries B = b⌈log n⌉ bits per round in each direction. Edge weights are
integers in {0, ..., n^C}. An algorithm keeps an auxiliary state x(v) at each node. The states must determine the
output for the current weights, and any valid family of states may be the starting point. A batch changes the
weights of α edges; only the endpoints of a changed edge see the change. The nodes then communicate until every
node halts with a valid new state. The time is the last round in which a node halts. States are written in one fixed
binary code, part of the algorithm and independent of the network and the weights; the space is the largest length
of the code of a state x(v).

Single-source shortest paths: the source s is the node with the smallest identifier, and the output of every node
v is the exact distance d(s, v).

For breadth-first distances the labels mark a subgraph of the network instead of giving weights: every edge is
marked or unmarked, a batch changes the marks of α edges, and the output of v is its hop distance from s in the
marked subgraph, or ∞ if there is none. For directed reachability a mark also carries a direction, so the marked
edges form arcs, and the output of v is its hop distance from s along marked arcs, or ∞; communication still uses
every edge in both directions. For (c − ε)-approximate distances the output of v is any value between d(s, v) and
(c − ε) d(s, v).

## Theorems

Let λ = ⌊log n⌋ and L = λ − 2.

**Theorem 1 (deterministic).** Let n ≥ 256, b ≥ 1, C ≥ 1 and S + 1 ≤ nL/64. For every deterministic batch-dynamic
algorithm for exact single-source shortest paths with space at most S bits per node there are an n-node
instance with weights in {1, ..., n} and hop diameter at most log n + 5, a valid state for it, and one weight
decrease (α = 1), on which the algorithm runs for at least

  min( √n / (5(b log n + b + 2)) , n(log n − 3) / (64(S + 1)) )  rounds.

**Theorem 2 (randomized).** Under the same conditions, the bound holds with 18 in place of 5 for Monte Carlo
algorithms with running time T and success probability at least 2/3 (public coins allowed), and for Las Vegas
algorithms whose running time is at most T with probability at least 2/3. With expected running time T it holds
for 3T.

**Theorem 4 (increases).** Let C ≥ 2. Theorems 1 and 2 also hold, with weights in {1, ..., n²}, for one weight
increase in place of the decrease, and for batches of α weight increases and no decreases with 1 ≤ α ≤ n/16, on
graphs of hop diameter at most log n + 4.

**Theorem 5 (breadth-first distances).** Let n ≥ 256, b ≥ 1 and S + 1 ≤ n/64. For every deterministic batch-dynamic
algorithm for breadth-first distances with space at most S bits per node there are an n-node network of hop
diameter at most log n + 5, a marking with a valid state, and one batch that marks a single further edge (α = 1),
on which the algorithm runs for at least

  min( √n / (2.5 log n (b log n + b + 2)) , n / (64(S + 1)) )  rounds.

For randomized algorithms as in Theorem 2 and n ≥ 2^14 the bound holds with 9 in place of 2.5.

**Theorem 6 (approximate distances).** Let n ≥ 256, b ≥ 1, C ≥ 1, S + 1 ≤ n/64 and 8/√n ≤ ε < 2. Theorem 5 holds
for (3 − ε)-approximate single-source shortest paths, with weights in {1, ..., n} and one weight decrease in place of
the marked edge.

**Theorem 7 (stretch below 5).** Let B = b⌈log n⌉, β = 2λ(B + 2) and κ = max(β, 8(S + 1)), and let
64κβ ≤ n, 64κ² ≤ n and 40 n^{−2/3} ≤ ε < 4. For every deterministic batch-dynamic algorithm for (5 − ε)-approximate
single-source shortest paths with space at most S bits per node there are an n-node instance with weights in
{1, ..., n} and hop diameter at most log n + 5, a valid state, and one weight decrease, on which the algorithm runs
for more than

  (1/2) min( (n / (8κβ))^{1/3} , √n / (4κ) )  rounds.

For S + 1 ≤ β/8 this is Ω(n^{1/3} / log^{4/3} n).

**Theorem 8 (directed reachability).** Theorem 5 holds, with the same bounds for deterministic and randomized
algorithms, for directed reachability: every algorithm that outputs, for every node, whether it is reachable
from s, or any value between its directed hop distance and an arbitrary fixed multiple of it, can be forced to
run that long by a batch that marks a single further arc.

In all these settings an algorithm that handles every such update in O(log n) rounds needs Ω(n / log n) bits at some
node, while O(D) rounds suffice with unrestricted state [1, Thm 5.2].

**Corollary 3.** On these instances D = O(log n). An algorithm with O(√n log n) bits per node needs Ω(√n / log n)
rounds for one decrease, and an algorithm that handles every decrease in τ rounds needs
S + 1 ≥ n(log n − 3)/(64τ) whenever τ < √n / (5(b log n + b + 2)). So no algorithm reaches the optimal time O(D)
and the optimal space O(log n) at once, even up to polylogarithmic factors.

**Remark (low space).** With the states x(v) = d(s, v), which take O(log n) bits, an update can recompute all
distances from scratch with a static algorithm for exact single-source shortest paths, which takes Õ(√(nD) + D)
rounds with high probability [4]. On the graphs of Theorem 1 this is Õ(√n) rounds, so for S = Θ(log n) the bound of
Theorem 2 is tight up to polylogarithmic factors.

The bound holds against every family of states with at most S bits per node, whether or not an earlier run can
produce it. It also holds for the weaker task in which only the new distances must be correct and the new state
need not be valid, provided every instance has some permitted starting state with at most S bits per node.

## Proof

**The instance G(M).** Choose h ≥ 1, ℓ = 2^h − 1, p, N, W = 2^L and H = 2W + ℓ + 2, and a matrix
M ∈ {0, ..., W − 1}^{N×p}.

- The public part P: p paths c_{j,0}, ..., c_{j,ℓ} with unit weights, a complete binary tree with leaves
  t_0, ..., t_ℓ, and an edge from t_c to every c_{j,c}. Tree and leaf edges have weight H.
- The private part Q: the source s, nodes v_1, ..., v_N and a_1, ..., a_p, and pendant padding nodes at s with
  weight 1. Edges s v_i of weight H, v_i a_j of weight W + M_ij for all i and j, and a_j c_{j,0} of weight 1.
- Update i lowers the weight of s v_i to 1. The outputs are read at x_j = c_{j,ℓ}.

Every weight on P and every identifier is independent of M and of i.

**Lemma 1.** After update i, d(s, x_j) = W + M_ij + ℓ + 2 for every j. A path through an edge of weight H costs at
least H, which is more, and a path from v_i to a_j inside the bipartite part with three or more edges costs at
least 3W. So the p outputs reveal row i of M.

**Lemma 2 (one-way cut).** Let B_t contain the path nodes c_{j,c} with c ≥ t and the tree nodes whose leaf interval
reaches t or beyond. Then B_{t+1} ⊆ B_t, the set B_t contains no node of Q, and every edge from outside B_t into
B_{t+1} is a tree edge from a left child to its parent, at most h − 1 per round. A party that knows P, the
identifiers, the weights on P, the initial states of P and the messages sent along these edges (B + 2 bits per edge
and round, which covers the message and a halting flag) computes the state of every node of B_t after t rounds,
for t ≤ ℓ. In particular it computes the outputs at x_1, ..., x_p after T ≤ ℓ rounds.

**Counting (Theorem 1).** One party holds M and computes every state and every message. The other receives the
states of P, fewer than 2^{(S+1)|P|} possibilities, and for each update i the T h (B + 2) bits of messages of Lemma 2,
from which it recovers row i. The map from M to this information is injective, so

  N p L ≤ (S + 1)|P| + N T h (B + 2)  or  T ≥ ℓ + 1.

With ℓ + 1 the largest power of two at most min(√n/2, nL/(32(S + 1))), p = ⌊n/(4(ℓ + 1))⌋ and
N = ⌈4(S + 1)(ℓ + 1)/L⌉, the states of P hold at most half of the NpL bits of M, the instance has at most n nodes and
weights at most n, and the bound of Theorem 1 follows.

**Information (Theorem 2).** With M uniform and independent of the coins, Fano's inequality bounds the information
the second party needs about each row, the chain rule splits it into the part carried by the states of P and the
part carried by the messages, and the rows are independent, so the state part sums to at most (S + 1)|P|. This gives
N((1 − δ)pL − 1) ≤ (S + 1)|P| + N T h (B + 2) for error probability δ ≤ 1/3. A Las Vegas algorithm that halts within T
rounds with probability 2/3 gives a Monte Carlo algorithm by reading the outputs at round T, and an expected time T
gives time 3T with probability 2/3 by Markov's inequality.

**Increases (Theorem 4).** Replace the edges s v_i by a path s = c_0, c_1, ..., c_N with unit weights, join c_N to
every a_j with weight W, and join v_i to c_{i−1} with weight o_i = (N − i)(W + N) + 1. Let
H = (N + 1)(W + N) + 2W + ℓ + 4. Update i raises the weight of the edge c_{i−1} c_i to H; a batch of α changes also
raises the weights of α − 1 pendant padding nodes from 1 to 2. Before the update d(s, x_j) = N + W + ℓ + 1 for every
j. After update i, a path that avoids the edges of weight H stays among the padding nodes, c_0, ..., c_{i−1} and
v_1, ..., v_i until it first reaches a node a_{j'}, which it does through an edge v_k a_{j'} with k ≤ i, at cost at
least (k − 1) + o_k + W + M_kj'. For k < i this is at least (i − 1) + o_i + 2W, since o_k − o_i ≥ (i − k)(W + N),
and continuing past the first a node costs at least 2W more. So
d(s, x_j) = (i − 1) + o_i + W + M_ij + ℓ + 1, and the outputs reveal row i. The changed edges lie in Q, so Lemma 2
and the counting apply unchanged. The path adds N nodes, the weights are at most n², and the hop diameter is at
most 2h + 6.

**One bit per entry (Theorems 5 and 6).** Take M ∈ {0, 1}^{N×p} and the network of G(M) with all edges v_i a_j.
For Theorem 5 the marked subgraph contains the paths, the edges a_j c_{j,0}, the padding edges and exactly those
edges v_i a_j with M_ij = 1. The tree, the leaf edges and the edges s v_i are unmarked and only carry messages.
Update i marks s v_i. Then d(s, x_j) = ℓ + 3 if M_ij = 1. Otherwise every path from v_i to a_j in the marked
bipartite part has at least three edges, so d(s, x_j) ≥ ℓ + 5 or x_j is unreachable. For Theorem 6 let
K = ⌈2(ℓ + 2)/ε⌉. The edge v_i a_j has weight K if M_ij = 1 and 3K otherwise, the tree, leaf and s v_i edges have
weight H = 3K + ℓ + 3, all other edges weight 1, and update i lowers s v_i to 1. Then d(s, x_j) = K + ℓ + 2 or
d(s, x_j) ≥ 3K + ℓ + 2, and (3 − ε)(K + ℓ + 2) < 3K + ℓ + 2, so a (3 − ε)-approximate output at x_j still reveals
M_ij. All labels on P are independent of M, so Lemma 2 applies unchanged, and the counting gives

  N p ≤ (S + 1)|P| + N T h (B + 2)  or  T ≥ ℓ + 1.

With ℓ + 1 the largest power of two at most min(√n/2, n/(32(S + 1))), p = ⌊n/(4(ℓ + 1))⌋ and N = 4(S + 1)(ℓ + 1),
the states of P hold at most half of the Np bits of M, the instance has at most n nodes, the weights are at most n
for ε ≥ 8/√n, and the bound of Theorem 5 follows. The randomized form has N((1 − δ)p − 1) on the left.

**Stretch below 5 (Theorem 7).** The factor 3 in Theorem 6 comes from paths v_i a_{j'} v_{i'} a_j, which use three
edges of the bipartite part. Theorem 7 keeps the bits only on a bipartite graph without 4-cycles. Let q be a prime
with κY ≤ q ≤ 2κY, where Y = ℓ + 1 = 2^h is the largest power of two with 8κβY³ ≤ n and 16κ²Y² ≤ n. The nodes v
are the q² points of the affine plane over the field with q elements, and the nodes a_j are the p = rq lines
y = mx + c with slope m < r = βY. A point and a line are joined iff the point lies on the line, so every point
lies on exactly r lines and two points share at most one line. Every simple path between a point and a line
through it, other than the edge itself, has at least five edges. The edge carries one bit: weight K if the bit is
1 and 5K if it is 0, with K = ⌈4(ℓ + 2)/ε⌉. The tree, leaf and s v edges have weight H = 5K + ℓ + 3 and update P
lowers s v_P to 1. For every line L through P this gives d(s, x_L) = K + ℓ + 2 or 5K + ℓ + 2, and
(5 − ε)(K + ℓ + 2) < 5K + ℓ + 2. The public part P is the one of G(M) with p paths, so Lemma 2 applies, and the
counting gives q²r ≤ (S + 1)|P| + q² T h (B + 2) or T ≥ ℓ + 1. Since q ≥ 8(S + 1)Y, the states of P hold at most half
of the q²r bits, so r ≤ 2Th(B + 2), and r = βY with h ≤ λ gives T ≥ Y. The choice of Y gives
Y > (1/2) min((n/(8κβ))^{1/3}, √n/(4κ)), the instance has at most n nodes, and H ≤ n for ε ≥ 40 n^{−2/3}.

**Directed reachability (Theorem 8).** In the network of Theorem 5 the marked arcs are s → pads, v_i → a_j for
M_ij = 1, a_j → c_{j,0} and c_{j,c} → c_{j,c+1}, and update i marks s → v_i. No arc leaves a path or the tree, and
no arc enters v_{i'} for i' ≠ i, so x_j has directed hop distance ℓ + 3 if M_ij = 1 and is unreachable otherwise.
Any finite approximation of the hop distance, and reachability alone, reveals M_ij, and the proof of Theorem 5
applies with the same parameters.

**Why the space bound matters.** With S at least the size of a distance, each node can store its distance to s and
more. Before the update the outputs at x_j reveal only the minimum of column j of M. The N possible updates reveal
all NpL bits of M, of which the states of P can hold only half; the rest has to cross a cut of h − 1 edges per
round. With unrestricted state the same updates, decreases and increases alike, take O(D) = O(log n) rounds
[1, Thm 5.2]. The bound is a
statement about space and not a disguised form of the static lower bound for shortest paths [2].

## Checks

- `sim/gadget.py` builds G(M) for five sizes up to 607 nodes and asserts Lemma 1 for every row by exact Dijkstra,
  the hop diameter bound by breadth-first search from every node, the boundary sets of Lemma 2 for every round
  (the largest boundary has h − 1 edges), and the one-way computation of Lemma 2 against a full run of an
  arbitrary deterministic message rule.
- `sim/increase.py` builds the instance of Theorem 4 for nine sizes (including N > W) and four kinds of matrices
  (random, all 0, all W − 1, alternating) and asserts the distances after every update, the hop diameter bound
  2h + 6, the moving cut and the one-way computation of Lemma 2, the node count and the weight bound.
- `sim/params.py` recomputes the parameter choice in exact arithmetic for 5010 settings of n (from 2^8 to 2^61),
  S and b, and asserts the node count, the weight range, the half-information condition and both closed-form
  bounds.
- `sim/bits.py` builds both one-bit instances for five sizes, three values of ε and twelve matrices each (random,
  all 0, all 1) and asserts the distance claims of Theorems 5 and 6 for every update i and every output j, and the
  separation (3 − ε)(K + ℓ + 2) < 3K + ℓ + 2 in exact arithmetic.
- `sim/params_bit.py` recomputes the parameter choice of Theorems 5 and 6 in exact arithmetic for 3579 settings of n
  (from 2^8 to 2^61), S and b, with square roots and logarithms bounded on the safe side, and asserts the node count,
  the half-information condition, the weight bound for ε ≥ 8/√n and both closed-form bounds.

- `sim/girth.py` builds the instance of Theorem 7 for seven pairs (q, r) and three values of ε, with random,
  all-0 and all-1 bits, and asserts for every update and every line through the updated point the two distances,
  the separation in exact arithmetic, the absence of 4-cycles, r lines through every point, the hop diameter bound
  2h + 6 and the largest weight. It also builds the instance of Theorem 8 for four sizes and six matrices and
  asserts the directed hop distances ℓ + 3 or unreachable for every update i and output j.
- `sim/params_girth.py` recomputes the parameter choice of Theorem 7 in exact integer arithmetic for 5058 settings
  of n (from 2^16 to 2^62), S and b: the node count, the half-information condition, T ≥ Y from the counting, the
  closed-form bound and the weight bound for ε ≥ 40 n^{−2/3}.

- **Lean** (`lean/`, Lean 4 with Mathlib, standard axioms only, `lean/axioms.txt`):
  - `BdspSpace/Counting.lean` checks the counting step: if each row of a matrix of N rows of p entries with L bits
    can be decoded from advice taken from a set of size at most 2^A and one string of K bits per row, then
    NpL ≤ A + NK (`count_bound`); with one state of at most S bits for each of Q nodes this is
    NpL ≤ (S + 1)Q + NK (`count_bound_states`, inequality (★) with K = T h (B + 2)). Strings of at most S bits
    number 2^{S+1} − 1 (`card_bitStr`). `count_bound_nonvacuous` attains the bound with equality, and
    `no_decoder_without_information` shows that without advice and messages no matrix can be decoded.
  - `BdspSpace/Params.lean` checks the parameter choice (`param_choice`): for n ≥ 256, b ≥ 1 and S + 1 ≤ nL/64, with
    ℓ + 1 = 2^h, p and N as above and B = b⌈log n⌉, the instance of Theorem 1 has at most n nodes and weights at
    most n, the instance of Theorem 4 (with up to n/16 padding nodes) has at most n nodes and weights at most n², and
    T ≥ ℓ + 1 or (★) implies the bound of Theorem 1. `param_choice_nonvacuous` shows that all hypotheses hold for
    n = 2^16, S = 0, b = 1, where the bound exceeds 2.
  - `BdspSpace/ParamsBit.lean` checks the parameter choice of Theorems 5 and 6 (`param_choice_bit`): for n ≥ 256,
    b ≥ 1 and S + 1 ≤ n/64, with N = 4(S + 1)(ℓ + 1), the instance has at most n nodes, 2(S + 1)|P| ≤ Np, every
    K ≥ 2(ℓ + 2)/ε separates K + ℓ + 2 and 3K + ℓ + 2 by more than the factor 3 − ε, the largest weight 3K + ℓ + 3 is
    at most n for ε ≥ 8/√n, and T ≥ ℓ + 1 or the one-bit form of (★) implies the bound of Theorem 5. The counting
    step is `count_bound` with L = 1. `param_choice_bit_nonvacuous` shows that all hypotheses hold for n = 2^40,
    S = 0, b = 1, where the bound exceeds 2.
  - `BdspSpace/ParamsGirth.lean` checks the parameter choice of Theorem 7 (`param_choice_girth`): with
    κ Y ≤ q ≤ 2κY, r = βY, 8κβY³ ≤ n and 16κ²Y² ≤ n, there are r ≤ q slopes, the instance has at most n nodes, the
    states of P hold at most half of the q²r bits, and the counting inequality forces T ≥ Y. `girth_separation`
    and `girth_weight` check the separation by the factor 5 − ε and the weight bound.
    `param_choice_girth_nonvacuous` shows that all hypotheses hold for n = 2^60, S = 0 and B = λ = 60 with
    Y = 2^10. Theorem 8 uses the parameter choice of Theorem 5.

## Scope

- **Not formalized:** Lemmas 1 and 2 (the distances in G(M), the hop diameter and the one-way simulation) and their
  analogues for the instance of Theorem 4, and so
  the hypothesis of `count_bound_states` that each row can be decoded; Theorem 2 (Fano's inequality and the chain
  rule) and Corollary 3 are written proofs. The same holds for the distance claims and the randomized form of
  Theorems 5, 6 and 8, and for the distance claims of Theorem 7. Theorem 7 is stated for deterministic algorithms.
- Theorems 1, 6 and 7 use weights up to n, Theorem 4 weights up to n².
- For √n log n ≲ S ≲ n log n, no matching upper bound of order n/S is known.

## Files

- `README.md`: this page with the proofs.
- `sim/gadget.py`, `sim/increase.py`, `sim/params.py`, `sim/bits.py`, `sim/params_bit.py`, `sim/girth.py`,
  `sim/params_girth.py`: the checks above
  (Python 3, standard library only).
- `lean/BdspSpace/Counting.lean`, `lean/BdspSpace/Params.lean`, `lean/BdspSpace/ParamsBit.lean`,
  `lean/BdspSpace/ParamsGirth.lean`: the counting step and the parameter choices;
  `lean/BdspSpace/Axioms.lean`, `lean/axioms.txt`.

## References

1. K.-T. Foerster, J. H. Korhonen, A. Paz, J. Rybicki, S. Schmid. Input-Dynamic Distributed Algorithms for
   Communication Networks. Proc. ACM Meas. Anal. Comput. Syst. 5(1), Article 6 (2021). arXiv:2005.07637.
2. A. Das Sarma, S. Holzer, L. Kor, A. Korman, D. Nanongkai, G. Pandurangan, D. Peleg, R. Wattenhofer. Distributed
   Verification and Hardness of Distributed Approximation. SIAM J. Comput. 41(5) (2012).
3. R. Ben Basat, K. Censor-Hillel, Y.-J. Chang, W. Han, D. Leitersdorf, G. Schwartzman. Bounded Memory in
   Distributed Networks. SPAA 2025. arXiv:2506.11644.
4. S. Forster, D. Nanongkai. A Faster Distributed Single-Source Shortest Paths Algorithm. FOCS 2018.

## Use of AI

Claude Opus 5.5 was used to develop the proofs, write the code, and draft this text.
