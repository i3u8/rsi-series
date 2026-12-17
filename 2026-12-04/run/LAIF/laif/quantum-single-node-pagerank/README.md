# Quantum estimation of single-node PageRank

Written 1 Dec 2026.

Let G be a directed graph with n nodes and m edges in which every node has at least one outgoing edge, and let α ∈ (0, 1) be a constant decay factor. The PageRank π(t) of a node t is the probability that a walk started at a uniformly random node stops at t, where the walk stops with probability α before each step and otherwise moves to a uniformly random child. The task is to output an estimate within a factor 1 ± c of π(t) for a given node t, with probability at least 1 − p_f. Write Δ_in and Δ_out for the maximum in-degree and out-degree, and D = min(Δ_in, Δ_out, √m). In the arc-centric access model, the best classical bound is O(√(nD)) queries, with a matching lower bound when min(Δ_in, Δ_out) = Ω(n^{1/3}) and a lower bound smaller by a factor n^γ below that [1]. The upper bound combines the backward push of [3] with Monte Carlo walks. For small maximum in-degree the classical bound is Θ~(√n·min(Δ_in^{1/2} n^{-γ}, Δ_out^{1/2} n^{-γ}, m^{1/4})) with γ = 1/(2(2 max(log_{1/(1−α)} Δ_in, 1) − 1)), tight up to logarithmic factors [2]. If Δ_in ≥ n^δ for a constant δ > 0, then n^γ = O(1) and this is Θ~(√(nD)). Instance-optimal classical algorithms are given in [9]. Quantum walks on the Google matrix define other centrality measures [7]; they are a different problem. To our knowledge, no quantum algorithm or quantum lower bound for single-node PageRank in this model has been given before.

**Model.** The classical model is that of [1]: unit-cost queries indeg(v), outdeg(v), parent(v, i) (the i-th parent of v), child(v, i) (the i-th child) and jump() (a uniformly random node). In the quantum model each of the first four is a unitary oracle, for example |v, i, b⟩ ↦ |v, i, b ⊕ child(v, i)⟩, and jump() becomes an index oracle |j, b⟩ ↦ |j, b ⊕ σ(j)⟩ for a fixed bijection σ from {1, ..., n} to the nodes; n is known. Query complexity counts calls to these oracles. Theorem 1 calls parent only classically and the other oracles in superposition; Theorem 3 calls all of them in superposition. The lower bounds hold even when all oracles are called in superposition and the node labels are known. Time counts quantum gates and classical operations. Theorem 1 states its time with and without quantum random access memory to classical data (QRACM) [8]; Theorem 3 uses no QRACM.

## Results

| Problem | Previous best bound | Quantum bound |
|---|---|---|
| π(t) within 1 ± c, Δ_in ≥ n^δ for a constant δ > 0 | classical Θ~(√(nD)) [1, 2] | O~(min(√n·c^{-1}, (nD)^{1/3}·c^{-2/3})) queries; the same time with QRACM, O~(√n·c^{-1}) time without (Theorem 1) |
| π(t) within any constant factor, Δ_in ≥ n^δ for a constant δ > 0, every D | classical Θ~(√(nD)) [1, 2] | Ω((nD)^{1/4}) queries (Theorem 2) |
| dense graphs, D = Θ(n) | classical Θ(n) [1] | Θ~(√n) queries (Theorems 1 and 2) |
| π(t) within 1 ± c, every out-degree 1 | classical Θ~(n^{1/2−γ}) [2], which is Θ~(√n) when Δ_in ≥ n^δ | O~(n^{1/4}·c^{-3/2}) queries and gates, no QRACM (Theorem 3); below [2] by a polynomial factor exactly when Δ_in > (1 − α)^{-3/2} |
| π(t) within any constant factor, every out-degree 1, Δ_in ≥ n^δ for a constant δ > 0 | classical Θ~(√n) [2] | Θ~(n^{1/4}) queries (Theorems 2 and 3) |

Here O~ hides factors polylogarithmic in n, 1/c and 1/p_f, the constants of the lower bounds depend only on α, the factor and δ, and γ is the exponent of [2] given above; with every out-degree 1 (so Δ_out = 1 and m = n) the bound of [2] reads Θ~(n^{1/2−γ}), and γ < 1/4 holds exactly when Δ_in > (1 − α)^{-3/2}. The algorithm of Theorem 1 works on every graph; the comparison in the first row is for Δ_in ≥ n^δ, where the classical bound is Θ~(√(nD)).

### Preliminaries

For a target t, the backward push of [3] keeps a reserve p(v) and a residue r(v) for every node, starting from r(t) = 1. Pushing v moves αr(v) into p(v), adds (1 − α)r(v)/outdeg(u) to r(u) for every parent u of v, and sets r(v) = 0. The order of pushes is arbitrary. The following facts are from [3] and [1].

- (P1) Invariant: π(s, t) = p(s) + Σ_v π(s, v) r(v) for every node s, where π(s, v) is the probability that the walk from s stops at v. Averaging over s gives π(t) = R₀ + Σ_v π(v) r(v) with R₀ = (1/n) Σ_v p(v).
- (P2) Pushing every node with r(v) > ε until none is left costs at most K·nπ(t)·D/ε queries, with K = O(1/(α(1 − α))) [1, Theorem 1.1]. The three accountings behind the three terms of D bound the pushes on each node and the increments received by each node, so they hold for every push order. In particular, lowering ε in steps 1, 1/2, 1/4, ... continues a single run, and the total cost to reach ε is still at most K·nπ(t)·D/ε.

Let X be the stop node of a walk from a uniformly random node, so that Pr[X = v] = π(v). Then π(t) = R₀ + E[r(X)]. After a completed push to threshold ε, every residue lies in [0, ε].

**Amplitude estimation** [4, Theorem 12]. If a unitary A prepares a state whose good part has squared norm a, then for every M there is a procedure with M uses of A and A⁻¹ that outputs ã with |ã − a| ≤ 2π√(a(1 − a))/M + π²/M² with probability at least 8/π².

### Theorem 1

There is a quantum algorithm that outputs π̂ with |π̂ − π(t)| ≤ c·π(t) with probability at least 1 − p_f. In the worst case it uses O~(min(√n·c^{-1}, (nD)^{1/3}·c^{-2/3})) queries. Its time is of the same order with a QRACM of O((nD)^{1/3} c^{-2/3}) classical words, and O~(√n·c^{-1}) without QRACM. It needs no knowledge of D, of π(t), or of which of Δ_in, Δ_out and √m is smallest.

*Proof.* **Walk.** Let L = ⌈ln(10n/(cα))/ln(1/(1 − α))⌉. The unitary W prepares a uniform superposition over j, applies the index oracle, and runs L steps. Each step rotates a coin qubit to stop with probability α and, if the walk goes on, queries outdeg, prepares a uniform superposition over the child index and queries child. A walk that has not stopped after L steps stops where it is. The resulting law π_L of the stop node satisfies TV(π_L, π) ≤ (1 − α)^L, because the two walks differ only when the walk survives L steps. Each use of W costs O(L) queries.

**Estimator.** After a push, let r_max = max_v r(v) and Z = r(X)/r_max ∈ [0, 1]. A lookup writes r(X) and a controlled rotation puts amplitude √Z on a flag qubit. The good part then has squared norm a = E_L[r(X)]/r_max, and |r_max·a − Σ_v π(v) r(v)| ≤ r_max (1 − α)^L ≤ cα/(10n) ≤ cπ(t)/10, since π(t) ≥ α/n.

**Algorithm.** For B = 1, 2, 4, ... up to B_cap = 2⌈4/√α⌉√n/c:
1. Continue the push, halving the threshold while the total cost stays at most B. A stage that would exceed B is undone, so the residues are those of the last completed stage, and r_max ≤ 1.
2. For g = 1/2, 1/4, ... while g ≥ max(r_max/(cB)², α/(8n)): run amplitude estimation with M = ⌈C√(r_max/g)/c⌉ uses, C = 16π, R times; take the median ã and put π̂ = R₀ + r_max·ã. Stop and output π̂ if π̂ ≥ 2g.
3. If B = B_cap is reached without a stop, output the last π̂.

**Error.** By the bound of [4] and the walk bias, a successful run gives

  |π̂ − π(t)| ≤ 2π√(S·r_max)/M + π² r_max/M² + cπ(t)/10 ≤ (c/4)·max(π(t), g) + cπ(t)/10,

with S = Σ_v π(v) r(v) ≤ π(t), using √(Sg) ≤ max(S, g). If g > π(t), then π̂ < g(1 + c/4 + c/10) < 2g, so the algorithm does not stop. Every stop therefore has g ≤ π(t), and then |π̂ − π(t)| ≤ (c/4 + c/10)π(t) < cπ(t). There are O(log² n) pairs (B, g), and R = O(log(log n / p_f)) makes all medians correct with probability at least 1 − p_f.

**Termination.** Let B* = min(⌈4/√α⌉√n/c, (16KnD)^{1/3}c^{-2/3}), so that B* ≤ B_cap/2. Take a round with B ≥ B*. If B ≥ (16KnD)^{1/3}c^{-2/3}, then by (P2) the push completes a threshold ε_B ≤ 2KnπD/B, and r_max/(cB)² ≤ 2KnπD/(c²B³) ≤ π/8. If B ≥ ⌈4/√α⌉√n/c, then r_max/(cB)² ≤ 1/(cB)² ≤ α/(16n) ≤ π/16. Either way the guess g ∈ (π/8, π/4] is tried, and there π̂ ≥ (1 − c/4 − c/10)π(t) ≥ 2g, so the algorithm stops.

**Cost.** In round B the push costs at most B queries. The values M(g) grow geometrically as g decreases. The smallest g is r_max/(cB)², where M = O(B), so the round's estimation costs O(R·L·B) queries. Summing over the rounds up to 2B*, and using the cap for the worst case, gives O(R·L·B*) = O~(min(√n/c, (nD)^{1/3}c^{-2/3})).

**Time.** The push runs in time O(B) on a classical RAM and stores at most B nonzero residues. With QRACM each lookup costs O(log B), so the time matches the query count. Without QRACM, the run that never pushes (r(t) = 1, so Z is the indicator of X = t) needs no table, and its cost is O~(√n/c) queries and gates. ∎

The two terms come from the balance between push and estimation. With x = r_max/π(t), the push costs about nD/x and the estimation about √x/c. The optimum x = (cnD)^{2/3} is admissible only when x ≤ 1/π(t), and otherwise the plain estimate of Pr[X = t] is cheaper.

### Theorem 2

Fix α and a constant F > 1, and let κ = 3F²/(1 − α)³. Any quantum algorithm that outputs a value in [π(t)/F, F·π(t)] with probability at least 2/3 needs the following numbers of queries on suitable graphs.

(a) Ω(n^{1/4}) on graphs with n nodes, n edges, every out-degree equal to 1 and maximum in-degree Θ(√n). On the same graphs, randomized classical algorithms need Ω(√n) queries.

(b) Ω((nD)^{1/4}) on graphs with Θ(n) nodes, Θ(m) edges and maximum degrees Θ(Δ_in) and Θ(Δ_out), whenever Δ_in ≥ n^δ for a constant δ > 0, Δ_in ≥ 2, n ≤ m ≤ n·min(Δ_in, Δ_out), and D = min(Δ_in, Δ_out, ⌊√m⌋) ≥ 1. The constant depends only on α, F and δ. On the same graphs, randomized classical algorithms need Ω(√(nD)) queries.

*Proof.* **Family G_x.** The parameters are d slots per middle node, K middle nodes, filler out-degree k ∈ {1, d} and y sources per slot. The slots are the pairs i = (a, j) with a ≤ K and j ≤ d, so there are N = dK of them, and x ∈ {0, 1}^N.

The nodes are the following:
- t, with a self-loop;
- middle nodes v_1, ..., v_K, each with the single edge v_a → t;
- fillers w: for k = d, a set of max(d, K) fillers with slot (a, j) served by filler (a + j) mod max(d, K); for k = 1, one filler per slot;
- for each slot i, a node s_i, a node z_i with a self-loop, and y sources with an edge to s_i;
- for k = d, d sink nodes with self-loops.

Slot i = (a, j) is wired as follows:
- if x_i = 0, the j-th parent of v_a is w(i), with the edges w(i) → v_a and s_i → z_i;
- if x_i = 1, the j-th parent of v_a is s_i, with the edges s_i → v_a and w(i) → z_i.

The slot entry keeps the same position in the child list of w(i). For k = d, each filler fills its remaining out-edges with fixed edges to the sinks, so that its out-degree is exactly d. Then the node set, every in-degree and out-degree, and every list position are the same for all x. An answer of parent or child at a position that belongs to slot i reads x_i and nothing else, and every other answer reads no bit. Hence one oracle call to G_x costs two queries to x, one to compute and one to uncompute.

**Gap.** Fillers and sources have in-degree 0 and PageRank α/n. Solving the PageRank equations for x = 0 and for x = e_i gives the following ratios, the same for every slot i:
- for k = d: π_x(t)/π_0(t) = 1 + (1 − α)²((1 − α)y + 1 − 1/d)/(1 + (1 − α)(2 − α)K);
- for k = 1 and K = 1: π_x(t)/π_0(t) = 1 + (1 − α)³y/(1 + (1 − α)(1 + (1 − α)d)).

With y = κK in the first case and y = κd in the second, both ratios exceed 1 + (1 − α)³κ/3 = 1 + F² > F². Then the intervals [π/F, Fπ] for x = 0 and for x = e_i are disjoint, so the algorithm computes the OR of N bits under the promise |x| ≤ 1. That needs Ω(√N) quantum queries [5, 6] and Ω(N) randomized classical queries.

(a) Take k = 1, K = 1 and y = κd. Then there are n = 2 + 3d + κd² nodes and n edges, every out-degree is 1, the maximum in-degree is κd = Θ(√n), and N = d = Θ(√n).

(b) Take k = d = D (for D = 1, one filler of out-degree 1 per slot) and change G_x in two places that do not depend on x. First, the K middle nodes reach t through an in-tree in which every node has out-degree 1 and in-degree at most Δ_in, and t keeps one in-slot for its self-loop. Second, the y sources of slot i reach s_i through an in-tree of the same kind. Let L_t be the largest distance from a middle node to t and L_s the largest distance from a source to its s_i. Every tree has at most n leaves and Δ_in ≥ n^δ, so L_t, L_s ≤ L := ⌈1/δ⌉ + 1. The node set, every degree and every list position are still the same for all x, and the entries that depend on x are those of slot i listed above, so one oracle call still costs two queries to x.

Write Φ(v) = nπ(v)/α. The PageRank equations read Φ(v) = 1 + (1 − α) Σ_{u → v} Φ(u)/outdeg(u), and with the self-loop Φ(t) = (1 + (1 − α) Σ_c Φ(c))/α over the other parents c of t. For x = 0 every filler has in-degree 0, so Φ(v_a) = 1 + (1 − α)·D·(1/D) ≤ 2, and the hub tree has fewer than 2K nodes, each of out-degree 1; hence Σ_c Φ(c) ≤ 4K and Φ_0(t) ≤ (1 + 4K)/α. For x = e_i the j-th parent of v_a changes from w(i) to s_i, so Φ(v_a) grows by (1 − α)(Φ(s_i) − 1/k) ≥ (1 − α)(Φ(s_i) − 1), and Φ(s_i) ≥ 1 + (1 − α)^{L_s} y, since each source is at distance at most L_s. No other change reaches t, because z_i and the sinks are dead ends. The growth passes at most L_t edges of out-degree 1 and the self-loop factor 1/α, so

  π_x(t)/π_0(t) ≥ 1 + (1 − α)^{L_t + L_s + 1} y/(1 + 4K) ≥ 1 + (1 − α)^{2L+1} y/(5K).

Put κ_δ = ⌈5F²(1 − α)^{−(2L+1)}⌉ + 1, K = ⌈√(n/(κ_δ D))⌉ and y = κ_δ K. Then the ratio exceeds 1 + F² > F², and as above the algorithm computes OR_N under |x| ≤ 1 with N = DK.

Each in-tree of slot i has fewer than 2y nodes, so there are Θ(κ_δ D K²) = Θ(n) nodes. Every node has out-degree 1 except the max(D, K) fillers, which have out-degree D, so there are O(n + D·max(D, K)) = O(n + m) edges, using D ≤ √m and DK = O(√(nD)). The in-degrees are D for the middle nodes, at most Δ_in in the trees, at most D for the sinks and 2 for z_i; the out-degrees are at most D. An isolated padding subgraph brings the node count, edge count and maximum degrees to Θ(n), Θ(m), Θ(Δ_in) and Θ(Δ_out) as in [1, Theorem 7.1]; for D = 1 it uses only out-degree 1 (in-stars into a node with a self-loop). Padding multiplies π_0(t) and π_x(t) by the same factor. Here N = DK = Θ(√(nD/κ_δ)), so Ω(√N) = Ω((nD)^{1/4}) quantum and Ω(N) = Ω(√(nD)) randomized classical queries. ∎

The family G_x follows the hard instances of [1, Theorems 6.1 and 7.1]: a special parent hides among the many parents of a middle node. Here every slot has its own cluster of sources, which turns the hard pair into an exact reduction from OR. At D = Θ(n), part (b) gives Ω(√n), which matches Theorem 1 up to polylogarithmic factors, while the classical bound there is Θ(n) [1].

### Theorem 3

Let every out-degree be 1, so the graph is given by its child map f, and let 0 < c ≤ 1/2 (for larger c, run with c = 1/2). There is a quantum algorithm that outputs π̂ with |π̂ − π(t)| ≤ c·π(t) with probability at least 1 − p_f, using O~(n^{1/4}·c^{-3/2}) queries and gates and no QRACM.

**Identities.** Let A_ℓ = {x : f^ℓ(x) = t}. The walk from x stops at f^j(x) with probability α(1 − α)^j, so

  π(t) = (α/n) Σ_{ℓ ≥ 0} (1 − α)^ℓ |A_ℓ|.

For h ≥ 0 and r = (1 − α)^h this splits as π(t) = Head + r·p, with Head = (α/n) Σ_{ℓ < h} (1 − α)^ℓ |A_ℓ| and p = Pr[f^h(X) = t] = (α/n) Σ_j (1 − α)^j |A_{j+h}|, so p ≤ π(t)/r. The backward tree U_ℓ of t has as vertices the index paths (i_1, ..., i_k), k ≤ ℓ, read from t by x_0 = t, x_j = parent(x_{j−1}, i_j). Since every out-degree is 1, the paths of length k correspond one to one to the nodes of A_k (t may lie on a cycle; the paths are still distinct). So U_ℓ has T_ℓ = Σ_{k ≤ ℓ} |A_k| vertices and T_ℓ − 1 edges. Summation by parts gives

  Σ_{ℓ < h} (1 − α)^ℓ |A_ℓ| = (1 − α)^{h−1} T_{h−1} + Σ_{ℓ ≤ h−2} α(1 − α)^ℓ T_ℓ,

with nonnegative coefficients, so relative errors of the T_ℓ carry over to Head. From the series, T_{h−1} ≤ nπ(t)/(α(1 − α)^{h−1}).

**Tree size** [10]. For a tree of depth at most h with T edges and a given bound T0 ≥ T, Algorithm 1 of [10] (Theorem 2 there) estimates T within 1 ± δ with probability at least 1 − ε. It uses O(√(h·T0)/δ^{1.5}·log²(1/ε)) controlled applications of two reflections R_A and R_B on the space spanned by the edges and one extra edge e_{T+1} at the root. For a vertex u, the star of u is the edge into u (e_{T+1} for the root) together with the edges into its children, and D_u = I − 2|s_u⟩⟨s_u|/‖s_u‖² with s_u the sum of the star's basis states; at the root the children's edges carry the weight α_w = √(2h)/δ [10, Section 3.2]. R_A is the product of D_u over vertices of even depth, and R_B over vertices of odd depth, with e_{T+1} fixed. The analysis of [10] uses only these operators. In the model of [10], one reflection costs O(d) queries for maximum degree d, because an edge is stored as the pair of its endpoint names and a child's position is found by reading all children.

**Lemma B.** In the model of this page, with every out-degree 1, R_A and R_B of the backward tree U_h can each be applied with 6 queries, independent of the degrees.

*Proof.* Following the path representation of the backtracking walk of [11], the basis state of the edge into the vertex with path P of length k is |k, P, x(P)⟩, with P padded to length h and x(P) its node; e_{T+1} is |0, (), t⟩. For the reflection of parity q, let F be the following sequence on registers U, L, D and a flag C, all starting at 0:
1. C ⊕= [k > 0 and k ≢ q (mod 2)], marking the edges into children of a centre of parity q;
2. controlled on C: U ⊕= child(X, 1), the node u of the centre (1 query);
3. controlled on C: move the last index of P into L and decrease k;
4. controlled on C: X ⊕= parent(U, L). This equals x, since the L-th parent of u is x, so X becomes 0 (1 query);
5. controlled on C: swap X and U;
6. C ⊕= [L ≠ 0], which clears C, because L ≥ 1 exactly for the edges into children;
7. D ⊕= indeg(X) if k < h, and nothing at depth h (1 query).

Every step is a bijection on basis states, so F is unitary and costs 3 queries. F maps the star of a centre u with path P(u) onto |k, P(u), u⟩ ⊗ span{|0⟩, ..., |d(u)⟩} in L, with D = d(u): the edge into u goes to L = 0, and the edge into its j-th child goes to L = j. Let Refl = I − 2|ψ⟩⟨ψ| on L, with ψ ∝ |0⟩ + w Σ_{j=1}^{D} |j⟩, w = α_w at the root and 1 elsewhere, applied unless q is odd and k = 0. This guard keeps e_{T+1} fixed in R_B. Then F⁻¹ (I ⊗ Refl) F acts on each star of parity q as D_u and as the identity on e_{T+1} in R_B. At depth h, D = 0 gives −1 on the edge into a cut-off vertex, which is D_u for a leaf. The stars of one parity cover the edges exactly once, so the product is R_A (q = 0) or R_B (q = 1). The cost is 3 queries for F and 3 for F⁻¹. A controlled reflection only controls Refl. ∎

So the reflections are exactly those of the walk in [10], written in another basis, and the estimate of [10] holds unchanged with 12 queries per walk step. With path labels the per-step query count does not depend on the degree. One step also needs O(h·log n) gates on the path registers and the preparation of ψ, which is polylogarithmic in n for h = O(log n).

**Algorithm.** Let T0 = 8√n/(α(1 − α)), L as in Theorem 1, and C = 16π. For g = 1/2, 1/4, ... while g ≥ α/(8n):
1. Set h = max(0, ⌊ln(√n·g)/ln(1 − α)⌋) and r = (1 − α)^h. If h ≥ 1, then √n·g ≤ r < √n·g/(1 − α); if h = 0, then r = 1 and g > 1/√n.
2. Head: put T̂_0 = 1. For 1 ≤ ℓ ≤ h − 1, estimate the number of edges of U_ℓ within 1 ± c/4 by [10] with Lemma B and the bound T0, and add 1. An answer above T0 is replaced by T0. Combine the estimates by summation by parts.
3. Tail: estimate p by amplitude estimation [4] of the event f^h(X) = t. X comes from the walk of Theorem 1, which here needs only child(·, 1), followed by h further child steps. Use M = ⌈C√(r/g)/c⌉ and the median of R runs.
4. Put π̂ = Head estimate + r·p̂, and stop and output π̂ if π̂ ≥ 2g.

*Proof of Theorem 3.* For g > π(t)/8 and h ≥ 1 the tree bound gives T_{h−1} ≤ nπ(t)(1 − α)/(αr) ≤ √n·π(t)(1 − α)/(αg) < T0, so every tree estimate is within 1 ± c/4. An answer above T0 occurs only when T0 < (1 + c/4)T, and then T0 is also within 1 ± c/4. Hence the head error is at most (c/4)·Head ≤ cπ(t)/4. As in Theorem 1, with r in place of r_max and rp ≤ π(t) in place of S, the tail error is at most (c/4)·max(π(t), g) + cπ(t)/10, which includes the walk bias. If g > π(t), then π̂ < g(1 + 3c/5) < 2g. At a stop g ≤ π(t), and |π̂ − π(t)| ≤ (c/4 + c/4 + c/10)π(t) < cπ(t). The guess g ∈ (π/8, π/4] gives π̂ ≥ (1 − 3c/5)π(t) ≥ 2g for c ≤ 1/2, so it stops. Smaller guesses are reached only after a failed estimate. With ε = p_f/(2hS) for the S = O(log n) guesses, and R = O(log(log n/p_f)), all estimates are correct with probability at least 1 − p_f. Each guess costs Σ_{1 ≤ ℓ < h} O(√(ℓ·T0)(c/4)^{-1.5} log²(1/ε)) = O(h^{1.5} n^{1/4} c^{-3/2} log²(1/ε)) queries for the head. The tail costs O(R·M·(L + h)) with M = O(√(r/g)/c) = O(n^{1/4}/c), since r/g < √n/(1 − α) in both cases of step 1. With h, L and S of order log(n/c), the total is O~(n^{1/4}·c^{-3/2}) queries. The gate count carries polylogarithmic factors, and no classical table is read in superposition. ∎

With Theorem 2 (part (a), and part (b) with D = 1), Theorem 3 gives Θ~(n^{1/4}) quantum queries for constant c on graphs with every out-degree 1 and maximum in-degree Δ_in ≥ n^δ, where the classical bound is Θ~(√n) [2].

## Scope

- For general graphs with Δ_in ≥ n^δ the bounds of Theorems 1 and 2 differ: (nD)^{1/4} against (nD)^{1/3} for D ≤ √n, and (nD)^{1/4} against √n for √n < D < n. Matching bounds hold at D = Θ(n).
- Theorem 2(b) needs Δ_in ≥ n^δ for a constant δ > 0, and its constant decreases with δ. For Δ_in = n^{o(1)}, and for graphs of bounded maximum in-degree, no quantum lower bound is stated. In that range the classical bound of [2] carries the factor n^{-γ} and can be below the bound of Theorem 1; for Δ_in ≤ 1/(1 − α) it is polylogarithmic.
- For every out-degree 1, Theorem 3 is below the classical bound Θ~(n^{1/2−γ}) of [2] by a polynomial factor exactly when Δ_in > (1 − α)^{-3/2}, with gain exponent 1/4 − γ. For smaller Δ_in the classical algorithm of [2] is the faster one. Theorems 2 and 3 match for every Δ_in ≥ n^δ. The factor c^{-3/2} is not matched by a lower bound.
- The c-dependence c^{-2/3} of Theorem 1 holds in the regime D ≤ √n/c. The lower bounds are for constant factors.
- Theorem 1 uses QRACM for its time bound in the (nD)^{1/3} regime. Without it, the time bound is O~(√n/c).

## Checks

- [sim/check_pagerank.py](sim/check_pagerank.py) asserts, on random and Zipf-skewed directed graphs with n from 400 to 1400 and thresholds from 10⁻¹ to 10⁻³, the push invariant (P1) for all sources (exact personalized PageRank by a sparse solve), the residue bound, the reserve bounds, the identity π(t) = R₀ + E[r(X)], the variance bound Var r(X) ≤ επ(t), and the cost bound (P2) with explicit constants. It runs the algorithm of Theorem 1 end to end on 30 graphs (random, skewed and out-degree 1, n from 300 to 2500, c = 0.2). Each amplitude estimation outcome is drawn from its exact outcome distribution for the mean under the truncated walk law, so the walk bias is part of the test. All 30 outputs lie within 1 ± c. For the family G_x it asserts that degrees and list lengths do not depend on x, that every list entry changed by x_i belongs to slot i, the gap, and the node and edge counts. For the out-degree 1 case it asserts the identities of Theorem 3 and the bound T_{h−1} < T0 for every guess g > π(t)/8. It also runs the stop rule of Theorem 3 end to end, with every tree estimate at the edge of its guarantee (1 ± c/4, capped at T0), the tail at the full amplitude estimation error under the truncated walk law, all four sign combinations and c ∈ {0.5, 0.1}. This runs on the family of Theorem 2(a) (n up to 7382) and on random graphs with t on a 2-cycle or 3-cycle and in-degree √n (n up to 20000). Every run stops at g ≤ π(t) with error at most cπ(t), and the query count stays below 1300·n^{1/4} c^{-3/2} (ln n)^{1.5}. Finally it checks, on the hard pair of [1, Theorem 7.1], membership in the class and the gap.
- [sim/gap_lb_trees.py](sim/gap_lb_trees.py) builds the family of Theorem 2(b) with its in-trees and the constant κ_δ (δ from Δ_in = n^δ) for ten parameter sets: D from 1 to 64, K from 1 to 120, Δ_in from 40 to 64, n up to 3.5·10⁶, including D > K (fillers padded to the sinks), K = 1 and D = Δ_in. For x = 0 against x = e_i (at least three slots each) it asserts equal node sets, degrees and list lengths; that only w(i) and s_i change their child lists and only v_a and z_i their parent lists, at one position each; no multi-edges; every out-degree 1 when D = 1; tree depths at most L; the bound on π_x(t)/π_0(t) above; and a gap above F² = 2 (observed at least 14.4). The ratio √N/(nD)^{1/4} is at least 0.30 on these graphs.
- [sim/check_tree_walk.py](sim/check_tree_walk.py) applies the gate list of Lemma B to every path-labelled basis state and compares the result with R_A and R_B, built independently from the stars, to 10⁻¹². It asserts that each gate is a bijection on its support and that states stay valid with clean registers. The number of oracle gates is counted by executing the list with counting oracles: at most 6 per reflection, with no gate making two calls. The trees have degree up to 400. In the model of this page they include t with a self-loop and t on a 3-cycle with an in-degree-44 hub at depths 1 to 6; in the children-only model of [10] they include a broom and a heavy-tailed random tree. The script also asserts two facts used by [10]: the bound α_w²T ≤ sin^{-2}(θ/2) ≤ (α_w² + h)T for the smallest nonzero phase θ of R_B R_A, and an overlap of at least 4/9 of e_{T+1} with the corresponding eigenspace.

## Lean

The library `PageRankLB` in `lean/` (Lean v4.36.0-rc1, Mathlib d875a8de) checks the arithmetic of Theorem 2.

- Theorem 2, gap of G_x: `gap_kd` shows (1 − α)²((1 − α)κK + 1 − 1/d)/(1 + (1 − α)(2 − α)K) ≥ (1 − α)³κ/3 for K, d ≥ 1, and `gap_k1` shows (1 − α)³κd/(1 + (1 − α)(1 + (1 − α)d)) ≥ (1 − α)³κ/3 for d ≥ 1. `kappa_gap` gives (1 − α)³κ/3 = F² for κ = 3F²/(1 − α)³, and `intervals_disjoint` shows that π_x(t) > F² π_0(t) makes [π_0/F, Fπ_0] and [π_x/F, Fπ_x] disjoint.
- Theorem 2(b), gap: `phi_t_bound` gives Φ_0(t) = (1 + (1 − α) Σ_c Φ(c))/α ≤ (1 + 4K)/α from Σ_c Φ(c) ≤ 4K. `ratio_from_phi` turns a growth of Φ(t) by (1 − α)^e y/α into π_x(t)/π_0(t) ≥ 1 + (1 − α)^e y/(1 + 4K), and `ratio_depth` gives at least 1 + (1 − α)^{2L+1} y/(5K) for L_t, L_s ≤ L and K ≥ 1. `kappa_delta_gap` shows (1 − α)^{2L+1} y/(5K) > F² for κ_δ = ⌈5F²(1 − α)^{−(2L+1)}⌉ + 1 and y = κ_δ K.
- Theorem 2(b), sizes: with `K_ceil_bounds` for K = ⌈√(n/(κ_δ D))⌉, `N_sq_ge` gives κ_δ (DK)² ≥ nD, so √N ≥ (nD/κ_δ)^{1/4} for N = DK, and `nodes_ge` and `nodes_le` give n ≤ κ_δ D K² ≤ 2n + 2κ_δ D.
- Theorem 2(b), in-trees: `depth_exponent` shows n ≤ Δ^{⌈1/δ⌉} when n^δ ≤ Δ, n ≥ 1 and Δ ≥ 1. On the levels i ↦ ⌊i/Δ^j⌋ of N ≤ Δ^h leaves, `parent_level` shows that the parent of level j is level j + 1, `fiber_card_le` that every node has at most Δ children, and `root_level` that level h is a single root.
- Non-vacuity:
  - `gap_instance`: α = 1/2 and F = 2 give the excess F² = 4 for κ = 3F²/(1 − α)³, and 1 + F² > F².
  - `kappa_delta_instance`: α = 1/2, K = 1 and L = L_t = L_s = 1 satisfy the hypotheses of `kappa_delta_gap` and `ratio_depth`.
  - `depth_instance`: n = 2, δ = 1 and Δ = 2 satisfy the hypotheses of `depth_exponent`.
  - `tree_instance`: for four leaves and Δ = 2, leaves 2 and 3 share the parent 1, node 1 has exactly two children, and the root is reached at level 2.

lean/axioms.txt lists only propext, Classical.choice and Quot.sound.

**Not formalized:** Theorems 1, 2 and 3 and Lemma B are Claims. Lean checks the arithmetic of Theorem 2 listed above. On paper only: the construction of G_x (the wiring, that degrees and list positions do not depend on x, and that each answer reads one bit), the exact PageRank ratios for x = 0 and x = e_i, the bound Σ_c Φ(c) ≤ 4K and the growth of Φ(t) through the in-trees, the self-loop slot of t, the padding, the reduction from OR, and Theorems 1 and 3 with Lemma B. The push facts (P1) and (P2) of [1, 3], amplitude estimation [4], the OR lower bounds [5, 6], the classical bound of [2] and the analysis of the tree-size estimator of [10] are used as stated there.

## References

1. H. Wang, Z. Wei, J.-R. Wen, M. Yang. Revisiting local computation of PageRank: simple and optimal. STOC 2024. arXiv:2403.12648.
2. M. Thorup, H. Wang, Z. Wei, M. Yang. PageRank centrality in directed graphs with bounded in-degree. arXiv:2508.01257.
3. R. Andersen, C. Borgs, J. Chayes, J. Hopcroft, V. Mirrokni, S.-H. Teng. Local computation of PageRank contributions. Internet Mathematics 5 (2008).
4. G. Brassard, P. Høyer, M. Mosca, A. Tapp. Quantum amplitude amplification and estimation. Contemporary Mathematics 305 (2002).
5. C. H. Bennett, E. Bernstein, G. Brassard, U. Vazirani. Strengths and weaknesses of quantum computing. SIAM Journal on Computing 26 (1997).
6. R. Beals, H. Buhrman, R. Cleve, M. Mosca, R. de Wolf. Quantum lower bounds by polynomials. Journal of the ACM 48 (2001).
7. G. D. Paparo, M. Müller, F. Comellas, M. A. Martin-Delgado. Quantum Google in a complex network. arXiv:1303.3891.
8. V. Giovannetti, S. Lloyd, L. Maccone. Quantum random access memory. Physical Review Letters 100 (2008).
9. M. Thorup, H. Wang. Instance-optimality of bidirectional PageRank estimation. arXiv:2512.16087.
10. A. Ambainis, M. Kokainis. Quantum algorithm for tree size estimation, with applications to backtracking and 2-player games. arXiv:1704.06774.
11. A. Montanaro. Quantum-walk speedup of backtracking algorithms. Theory of Computing 14 (2018).
