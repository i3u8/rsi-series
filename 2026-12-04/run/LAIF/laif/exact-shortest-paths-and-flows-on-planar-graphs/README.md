# Exact Shortest Paths and Flows on Planar Graphs

> This folder continues the repository [ExactShortestPathsAndFlowsOnPlanarGraphs](https://github.com/ssenge/ExactShortestPathsAndFlowsOnPlanarGraphs), which is no longer updated; new results are added here. Its history and the tag `arxiv-v1` that the paper refers to stay there.

This repository contains proofs, machine-checked lemmas and numerical checks for exact
single-source shortest paths (SSSP) and exact maximum flow in planar networks in the CONGEST
model. The main claims are:
- exact directed SSSP in $\tilde O(D)$ rounds (Theorem A), down from $\tilde O(D^2)$;
- exact maximum st-flow in directed planar networks in $\min\lbrace\tilde O(D^2),\ D\cdot n^{o(1)}\rbrace$
  rounds (Theorem C), down from $\tilde O(D^2)$;
- exact minimum st-cut and maximum st-flow value in undirected planar networks in
  $\tilde O(D)$ rounds (Theorem D, new), where only a $(1-o(1))$-approximation was known in
  $\tilde O(D)$. It needs two repairs of [18]: of its auxiliary graph at $s$ and $t$ (Lemma R)
  and of its recursion, which as written can miss the minimum cut (Lemma S, with the side lemma
  it needs, Lemma O).

The paper is *Exact Shortest Paths and Maximum Flow in Planar Networks in the CONGEST Model*,
[arXiv:2611.02256](https://arxiv.org/abs/2611.02256) (v1, 1 November 2026); the same PDF is in
`paper/2611.02256v1.pdf`. It covers the claims above, under a Label Hypothesis that it states.
That hypothesis is now proved in Lean from cited results; see [Status](#status).
The claims below came after the paper and are not in it.

A newer claim, after the paper and not part of it: exact maximum st-flow in directed planar networks, with the integer flow on every edge, in
$\tilde O(D)$ rounds, by scaling over the faces next to one BFS path. It needs one extension of the labels, a prescribed root cycle. See
[`notes/MAXFLOW.md`](notes/MAXFLOW.md). **Written on 2 Nov 2026. On parallel arcs of one direction the flow value can exceed $nU$, with $U$ the largest capacity, and a number of scaling steps chosen from $nU$ gives an infeasible flow, so the note chooses it from $mU$, with $m$ the number of arcs. It rests on the construction in `notes/LEMMA15.md`, not only on the Label Hypothesis; treat it as a claim.**

**New claim, 21 Nov 2026:** [`notes/DETFLOW.md`](notes/DETFLOW.md). Exact maximum st-flow in directed planar networks, with the integer flow on every edge, in $\tilde O(D)$ rounds deterministically, given the embedding, from the three cited results of the Label Theorem. The deterministic bound was $\tilde O(D^2)$, from [9] with the deterministic separator of [17]. The extension of the labels that `notes/MAXFLOW.md` needs, a prescribed root cycle, follows from the labels from disks with the first cut prescribed along a facial cycle (Root Cut Lemma), at the cost of one level. Parts 1 to 3 of the Root Cut Lemma, part 4 for the vertices on the tree paths from the two prescribed corners to the root, and the bound of part 5 are formalized for any rooted tree and any prescribed first cut of two corners with b = 1 (`lean/SsspFlow/ForcedCut.lean`). The phases of the levels and of the values run with the prescribed first cut, and every node reads from its memory the values of the root between the vertices on these tree paths (`forced_root_values` in `lean/SsspFlow/Output.lean`). For a path of at most D edges with the root on it and its arcs marked, one algorithm takes the marks and the two corners as local input, and after Õ(D) rounds every node holds the values of the root between any two vertices of the path (`pathValues_of_boxes` in `lean/SsspFlow/RootPath.lean`, from the cited results of the Label Theorem). The passes from portal bounds to the exact value and a maximum flow are formalized in `lean/SsspFlow/StepChain.lean` (`exact_chain`), with the least costs of the portal system as a hypothesis. That the vertices of the path lie on the tree paths from its two ends to the root is `anc_path` in `lean/SsspFlow/RootPath.lean`. The step from (L3) to the bounds (B) of the portal system is formalized for one pass whose natural costs satisfy $18n(1+\sum g)+1 \le (n+2)^K$, as the analogue of Lemma N(6) of `notes/MAXFLOW.md` on the dual network with a zigzag path through the portals: one algorithm of the message model, assuming the cited results, gives values whose bounds satisfy (B) for all pairs of portal corners (`portalBounds_of_boxes` in `lean/SsspFlow/PortalRound.lean`). With the zigzag path and its flags fixed before the costs, these bounds drive the first $\tau$ passes. For a simple path of 1 to $D$ edges in a connected planar network of diameter at most $D$ without isolated nodes, nonnegative capacities $c$, an integer $M \ge 1$ that bounds the number of darts of the chains of step 3, $M(\sum c + 1) \le (n+2)^a$ and $M(\sum c + 1) \le 5^\tau < 5M(\sum c + 1)$, the largest value $\lambda$ of a flow below $c$ in the potential form of the passes exists, and any such passes give $\lceil \beta_\tau / 9^\tau \rceil = \lambda$ (`exactFlow_of_boxes_poly` in `lean/SsspFlow/ExactSize.lean`, for every $a$, assuming the cited results), where $n$ is the number of nodes of the dual network. A closed chain of the dual map with $\sigma$-sum 1 whose capacity is this value exists (`Net.RPath.exists_cut` with `Plane.le_cut`). This value is the maximum st-flow value of the network, from $s = v_0$ to $t = v_L$ (`Net.RPath.isMaxStFlow` in `lean/SsspFlow/FlowConserve.lean`). The exact pass and the distances of step 3 are formalized as runs of the message model assuming the Exact SSSP bound (`exactPass_of_sys`, `exactStep3_of_bound`), and under the conclusion of the passes, for distances of the reduced lengths with the triangle inequality that are attained along chains of fewer than $M$ darts, the flow of the floor potentials is an integer st-flow of the maximum value below the capacities on every dart (`Net.RPath.exact_stFlow`). Part 3 of the Exactness Lemma is formalized for $S = 9^\tau > 0$ and $M$ above the number of darts, if every face is reached from $f_0$ by a chain (on the dual map of a connected network by `Net.RPath.reach`): under `Plane.Exact`, the floor potential of the least reduced lengths from a face $f_0$ is the distance from $f_0$ for the lengths $c - \sigma\lambda$, attained by a chain (`Plane.Exact.floor_dist`). Assuming the cited results and the Exact SSSP bound, the passes, driven by the bounds of one algorithm of the message model on the dual network, followed by a second such algorithm for step 3, give for $M$ above the number of darts, $M(\sum c + 1) \le (n+2)^a$ and $M(\sum c + 1) \le 5^\tau < 5M(\sum c + 1)$ outputs from any corner whose floor potentials define an st-flow of the maximum value below the capacities on every dart; the size condition of step 3 then holds with $K = 3a + 5$ (`exactFlow_step3_of_boxes`, `step3_size`). The computation of the input of the labels, the simulation of the dual network on the network, one algorithm of the message model for all passes and the rounds of the whole algorithm are not formalized. Simulation in `sim/detflow/`.

A newer and simpler claim, after the paper and not part of it: exact SSSP with negative weights, and exact maximum st-flow in directed planar networks with the flow on every edge, in
$\tilde O(D)$ rounds with high probability, from the Label Hypothesis alone, with no extension of the labels. Perfect matching of planar bipartite networks follows in the same bound. It replaces the reduction of [6] in Theorems B and C by a published reduction with polylogarithmic overhead (SOSA 2025, arXiv:2410.20959). **The open question in the paper on the factor $n^{o(1)}$ was already answered by that reduction, which the paper missed. The statements of Theorems B and C below are correct, but they are weaker than what follows.** See [`notes/NEGATIVE.md`](notes/NEGATIVE.md). **Written on 3 Nov 2026. One property it takes from arXiv:2303.00811 rests on a corollary there whose proof may have a small gap; the note repairs it in one line. The round bounds for negative weights and for maximum flow are proved in Lean from four cited results, see [Status](#status); the rest is a claim.**

**New claim, 3 Nov 2026:** [`notes/REPLACEMENT.md`](notes/REPLACEMENT.md). Replacement paths on planar digraphs: for every arc of a shortest st-path, the distance without it, exactly in $\tilde O(D\cdot\min(h,D))$ rounds, and $(1+\varepsilon)$-approximately on the excess in $\tilde O(D/\varepsilon)$ rounds, from the Label Hypothesis. On general networks the exact problem takes $\tilde\Theta(n)$ rounds. Undirected weighted networks take $\tilde O(D)$. Simulation in `sim/replacement/`.

**New claim, 3 Nov 2026:** [`notes/DMST.md`](notes/DMST.md). Minimum arborescence and maximum branching of a planar digraph in $\tilde O(D)$ rounds, from the Exact SSSP Theorem and the Label Hypothesis, with $O(\log n)$ oracle calls. It follows the plan of the DISC 2019 algorithm for general networks. Simulation in `sim/dmst/`.

A second newer claim, also not part of the paper: in undirected unweighted planar networks every vertex learns its exact eccentricity, so the diameter and radius are found, in
$\tilde O(D^2)$ rounds, where the best stated bound for the diameter is $\tilde O(D^3)$. It does not need the Label Hypothesis. A corollary gives every vertex its sum of distances, so closeness, a medoid and the Wiener index, in the same bound. The (1+ε)-approximate version takes $\tilde O(D + \varepsilon^{-4})$ rounds, see [`notes/APPROX_DIAMETER.md`](notes/APPROX_DIAMETER.md). See [`notes/DIAMETER.md`](notes/DIAMETER.md). **Written on 3 Nov 2026. Treat both as claims.**

The written proof of Theorem A depends on the distance labels of the recent preprint [1]. Our reading hints at a possible gap in one lemma of [1]
(Lemma 14). This repository explains it and gives a repair. A property of
the decomposition that [1] uses for its round count (Property 6) also seems not to hold for
induced bags. We repair that too, with bags that carry the region they were cut from; see [Status](#status).

## Status

Please read this before relying on anything here.
- The proofs are written up in `notes/`. See [Use of AI](#use-of-ai).
- **The Label Hypothesis in Lean.** `labelHypothesis_of_cited` in `lean/SsspFlow/AggFinal.lean` proves the Label
  Hypothesis in the message model from three cited results: realization (G3), distance labels (G5) and face
  identifiers (G6). The nodes get the rotation lists as input. The bags, their cuts along walks up a tree of shortest
  walks, the labels and the message passing are built and proved in Lean. This construction, described in
  [`notes/DISKS.md`](notes/DISKS.md), differs from the tiles of Lemma 14′. The aggregation primitive over many
  subgraphs is proved in Lean too (`aggBox`), with messages of $O(b + \log n)$ bits and $5c(s+k+1)$ rounds for
  congestion $c$, hop diameter $s$ and $k$ keys per subgraph.
  - The smoothing of [3] is proved in Lean as well (`smoothingBox` in `lean/SsspFlow/SmoothRun.lean`). It follows
    Algorithms 3 and 4 of [3] in natural numbers, with $O(\log n)$ calls of the approximate oracle and $O(\log n)$
    more bits per message. So `exactSssp_of_cited` gives the $\tilde O(D)$ round bound of Theorem A from the same
    three cited results, with exact distances and the parents of a shortest-path forest.
  - With a reduction for negative weights, `negFlow_polylog_of_cited` and `negFlow_subpoly_of_cited` give the round
    bounds for negative weights and for maximum flow, with the flow on every edge.
  - `negReduction_of_ldd` in `lean/SsspFlow/NegFinal.lean` proves this reduction, the one of arXiv:2410.20959, with a
    polylogarithmic factor, from the low-diameter decomposition of [6] with the order of its clusters. So
    `negFlow_of_cited` gives $\tilde O(D)$ rounds with high probability for negative weights and for maximum flow, from
    the three cited results and the decomposition of [6] in the form of Lemma 2 of `notes/NEGATIVE.md` (`LDDBox`, see
    [What is assumed](#what-is-assumed)).
  - The cited results stay hypotheses of these theorems.
- **Correctness.** Theorem A, and Theorems B and C in their $\tilde O(D)$ form with high probability, are proved in
  Lean from the cited results above, with labels
  built from disks cut along a breadth-first tree (`notes/DISKS.md`). This proof does not use
  Lemma 14′ or the decomposition of [8]. Theorem C′ uses Theorem A and is proved in the notes. The
  written route of `notes/LEMMA15.md`, with Lemma 14′, our replacement for [1, Lemma 14], is a
  second proof of the labels; Lemma 14′ is proved there in §3.
- **Round counts in the route of `notes/LEMMA15.md`: repaired.** [1, Lemma 9 (6)] states that at
  every depth of the decomposition each edge lies in at most two induced subgraphs G[X]. As we
  read it, this does not hold on $K_{2,m}$ plus one edge, for every
  decomposition with the other properties (`notes/LEMMA15.md`, (S9)). [1] runs all bags of
  one depth in parallel because of this property. Correctness does not depend on it.
  - `notes/LEMMA15.md` §9 replaces $G[X]$ by a *region graph* $R_X$: the edges drawn in the
    part of the plane that bag $X$ was cut from. Every edge then lies in at most two region
    graphs per depth, and the tree components that [8] bounds by $O(\log n)$ are proved to
    be $O(\log^2 n)$.
  - This restores the $\tilde O(D/\varepsilon)$ bound of [1] for the labels and the
    $\tilde O(D)$ of Theorem A. The separator is our Lemma B5, a fundamental cycle found
    with prefix sums along a tour of the shallow tree $T_X$ that passes each edge twice, in
    $O(D\log^2 n)$ rounds.
    It is deterministic and adds no black box.
- **Theorem D** (2026-10-29) is new. The auxiliary graph $\hat G_\ell$ of [18], as we read its
  Remark 3.3, fails at $s$ and $t$ on small instances (smallest: 4 vertices, minimum cut 2,
  computed 0). Lemma R proves a local repair, and Lemma N proves the description of the dual
  nodes that it needs. As we read it, the recursion of [18] can miss the minimum cut (11 vertices:
  minimum 15, computed 37). Lemma S repairs this with two more shortest-path calls per level,
  and the side lemma it needs (Lemma O) is proved. The naming of sides and the cut extraction
  are in `notes/RECURSION.md`. The value of the minimum cut in $\tilde O(D)$ rounds is proved in Lean,
  as one algorithm of the message model, from the three cited results of Theorem A
  (`RData.theoremD_net_of_cited_cut`); the duality of planar minimum cuts on the cut map, (G8), is proved
  in Lean as well (`cutDuality`).
- **Determinism.** The labels from disks are built deterministically, and so is the decomposition of
  the route of `notes/LEMMA15.md` with Lemma B5. So Theorem A is deterministic,
  given a deterministic planar embedding and deterministic face identifiers (G6). Both are
  claimed elsewhere, not proved here: [17] and [18] use the embedding algorithm of [15] as
  deterministic (the full text of [15] was not accessible to us), and the face identification
  of [9] is randomized as written, with a one-sentence claim that it derandomizes [9, fn. 20],
  while [18, Lemma 3.17] states a deterministic version, given deterministic part-wise
  aggregation such as [20, Thm 1.5]. Theorems C′ and D are
  deterministic in the same sense: their other steps are local, use face identifiers computed
  deterministically in [18, Lemma 3.17], or are the deterministic algorithm of [18]. Theorems B and C use the decomposition of [6] and hold with high probability.
- Some steps use published results as black boxes; see [What is assumed](#what-is-assumed).

## Background

**The model.** In CONGEST the input graph is the network itself. Every vertex is a processor
that initially knows its incident edges and their weights. Computation proceeds in synchronous
rounds. In every round each vertex can send a message of $O(\log n)$ bits over each incident
edge, and local computation is free. Complexity is the number of rounds, as a function of the
number of vertices $n$ and the hop diameter $D$, which is the diameter of the underlying
undirected, unweighted graph.

Every problem below needs $\Omega(D)$ rounds even on planar networks, since information has to
cross the network. On general graphs, $\tilde\Omega(\sqrt n + D)$ rounds are needed.

**The problems.**
- **SSSP.** Given a source $s$ and integer edge weights of polynomial size, every vertex $v$
  learns $\mathrm{dist}(s,v)$ and its parent in a shortest-path tree. In the directed version
  the two directions of an edge have their own weights.
- **Maximum flow.** Given integer capacities of polynomial size and terminals $s$ and $t$,
  compute the value of a maximum $s$-$t$ flow and the flow on every edge.

**Previous bounds on planar networks.**

| Problem | Upper bound |
|---|---|
| Exact SSSP, directed, $w\ge 0$ | $\tilde O(D^2)$ [8] |
| $(1+\varepsilon)$-approximate SSSP, directed | $\tilde O(D/\varepsilon)$ [1] (preprint) |
| Exact maximum st-flow, directed | $\tilde O(D^2)$ [9] |
| SSSP in the dual graph, negative weights | $\tilde O(D^2)$ [9] |
| Maximum st-flow with $s$, $t$ on a common face | $(1-o(1))$-approximate, undirected, $D\cdot n^{o(1)}$ [9] |
| Maximum st-flow value and minimum st-cut, undirected | $(1-o(1))$-approximate, $\tilde O(D)$, deterministic [18] |

The open question at the end of [9] asks for better primal SSSP, called "the bottleneck to
overcome in order to obtain better distributed planar algorithms", and suggests to "first
improve the $\tilde O(D^2)$ bound of the (easier) directed SSSP problem (even with
non-negative weights)".

## Before and after

| Category | Problem | Before | After | Scope | Status |
|---|---|---|---|---|---|
| Distributed algorithms, CONGEST | Exact single-source shortest paths on directed planar networks, nonnegative weights | Õ(D²) [8] | Õ(D); the Label Hypothesis stated in this folder, modelled on the labels of [1], is proved in Lean from cited results; this folder also completes the proof of [1], with a repair of one lemma | Directed planar networks, polynomial integer weights, rotation lists as input; deterministic relative to the cited results | Lean, assuming three cited results: realization, distance labels, face identifiers; paper arXiv:2611.02256 |
| Distributed algorithms, CONGEST | Exact maximum st-flow on directed planar networks, with the flow on every edge | Õ(D²) [9] | min{Õ(D²), D·n^{o(1)}}; Õ(D) when s and t lie on a common face; Õ(D) with high probability in a later note; Õ(D) deterministically, given the embedding, in a later note | Directed planar networks, rotation lists as input | Claim; in Lean the bound of Õ(D) rounds with high probability, assuming the three cited results and a low-diameter decomposition |
| Distributed algorithms, CONGEST | Exact value of a minimum st-cut on undirected planar networks | (1 − o(1))-approximation in Õ(D) [18]; exact in Õ(D²) [9] | Õ(D), through the Exact SSSP Theorem, with two repairs of [18]: its auxiliary graph at the terminals, and its recursion, which as we read it can miss the minimum cut | Undirected planar networks, rotation lists as input, polynomial integer capacities | Lean for the value (`RData.theoremD_net_of_cited_cut`), assuming the cited results of Theorem A; the duality of planar minimum cuts on the cut map is proved in Lean (`cutDuality`) |
| Distributed algorithms, CONGEST | Negative weights, minimum arborescences and replacement paths on planar digraphs | D·n^{o(1)} for negative weights through a general reduction; no bound in D alone known to us for the others | Õ(D) with high probability for negative weights and for arborescences; replacement paths exactly in Õ(D·min(h, D)) and within 1 + ε in Õ(D/ε) | Planar digraphs; the claims use the Label Hypothesis, proved in Lean from cited results | Negative weights in Lean, assuming four cited results; the others claims in notes, cores in Lean |
| Distributed algorithms, CONGEST | Diameter and all eccentricities of unweighted undirected planar networks | Õ(D³) [arXiv:2608.07187](https://arxiv.org/abs/2608.07187) | Õ(D²), with no hypothesis; within 1 + ε in Õ(D + 1/ε⁴) | Unweighted undirected planar networks | Claim |
| Corrections | Lemma 14 and a decomposition property of [1]; the auxiliary graph and the recursion of [18] | As stated | Counterexamples, and repairs: tiles in place of the hub network and region bags for the round count of [1]; a repaired auxiliary graph at the terminals and two more shortest-path computations per level of the recursion of [18] | As we read the texts | Counterexamples checked by scripts; repairs on paper, the recursion repair in Lean |

## Results

| Result | Rounds | Previous |
|---|---|---|
| Theorem A: exact SSSP, directed, $w\ge0$ | $\tilde O(D)$ | $\tilde O(D^2)$ [8] |
| Theorem B: exact SSSP with negative weights, or a negative cycle | $D\cdot n^{o(1)}$ | $(\sqrt n+D+n^{2/5}D^{2/5})\cdot n^{o(1)}$ on general graphs [6] |
| Theorem C: exact maximum st-flow, directed | $\min\lbrace\tilde O(D^2),\ D\cdot n^{o(1)}\rbrace$ | $\tilde O(D^2)$ [9] |
| Theorem C′: the same with $s$, $t$ on a common face | $\tilde O(D)$ | approximate and undirected only [9], [18] |
| Theorem D: exact value of a minimum st-cut (the max-flow value), undirected; new | $\tilde O(D)$ | exact $\tilde O(D^2)$ [9]; $(1-o(1))$-approximate $\tilde O(D)$ [18] |
| Lemma V: distances from a virtual source, and a fix of the query of [1] | $\tilde O(D/\varepsilon)$ | |
| Lemma D: the face-disjoint graph of [9], weighted, realizes dual distances | | |
| A possible gap in [1, Lemma 14] | | |
| A possible gap in Property 6 of [1, Lemma 9], for induced bags | | |
| Region bags: Property 6 for region graphs, $O(\log^2 n)$ tree components, a deterministic separator | | |
| Lemmas 14′, 15′, 16′: the repair of [1, Lemmas 14 to 16] | | |

All five theorems are conditional (see [Status](#status)): their correctness on Lemma 14′,
and their round bounds also on the region bags of `notes/LEMMA15.md` §9. The proofs in Lean of the round bounds of
Theorems A, B and C need neither of these, only the cited results that they name. What each result gives:
- **Theorem A** closes the planar exact-SSSP gap up to polylogarithmic factors and answers
  the open question of [9]. [18] (2026) still uses approximate SSSP "for the lack of
  almost-D-rounds exact distributed SSSP". The proof is short, though: the reduction of [3], the labels of
  [1], and Lemma V. [3, §3.1] already says that its boosting works in any model that can run
  its oracle.
- **Theorem B** substitutes the labels into [6] as a white box.
- **Theorem C** brings the main theorem of [9] from $\tilde O(D^2)$ to $D\cdot n^{o(1)}$, close
  to the $\Omega(D)$ lower bound. The new term wins once $D$ exceeds $(\log n)^{O(\sqrt{\log n})}$.
  The proof composes known pieces.
- **Theorem C′** is the proof of [9, Thm 1.3] with an exact oracle plugged in.
- **Theorem D** is optimal up to polylogarithmic factors for exact minimum st-cuts in
  undirected planar networks, which [18] leaves open for lack of exact SSSP. The proof puts
  Theorem A into [18], with the weighting of Lemma D.
- **The finding about [1, Lemma 14]** hints at a possible gap in the main CONGEST result of [1].
  The repair changes no bound.
- **The finding about Property 6** hints that the round bound of the main theorem of [1], as
  written, needs a further argument. It also suggests that [8, Def. 4.1] together with [8, Lemma 4.3 (8′)] may not hold on
  a simple family of graphs; [8] describes the intended property for the edges a bag owns,
  which is not refuted.
- **The region bags** restore that bound. The tools are standard (sides of edges, a crosscut
  argument, a non-crossing count), and the component bound has one log factor more than in
  [8].

### Theorem A (exact SSSP)

**Theorem A.** Let $G$ be a planar digraph with nonnegative integer weights in
$\lbrace 0,\dots,n^{O(1)}\rbrace$, hop diameter $D$ and source $s$. A CONGEST algorithm computes
exact distances from $s$ and a shortest-path tree in $\tilde O(D)$ rounds. The algorithm is
deterministic, given a deterministic planar embedding and deterministic face identifiers
(`notes/LEMMA15.md` §9.6; see [Status](#status)). Local computation is not polynomial: with
the realization theorem [10], which gives existence only, a bag centre finds a realization by
exhaustive search. A polynomial bound needs a realization that respects a prescribed cyclic
order of the terminals; [1, Thm 1] constructs one in polynomial time but promises no order.

The proof has three ingredients.
1. **Reduction.** By [3, Lemma 3.1, Thm 1.7, App. C.1], exact SSSP needs $O(\log^2 n)$ calls to
   an oracle for $(1+\varepsilon_0)$-approximate distances, $\varepsilon_0=\Theta(1/\log n)$.
   The calls run on the same network with new weights, some of them from a virtual source that
   is joined to every vertex with an offset. The reduction is deterministic and costs $O(1)$
   extra rounds per call. Its discretization is only sketched in [3]. Done as written, an update
   can drive a length to $-\eta$, so the base of every update has to be $\ell_i+\eta$ instead of
   $\ell_i$. `lean/SsspFlow/Boost.lean` proves the corrected version.
2. **Labels.** A BDD of height $O(\log n)$ is computed, as in [1] and [8]. For every bag $X$,
   every $v\in X$ learns $(1+\varepsilon)$-approximate distances in $G[X]$ to and from each
   hub of $X$, in $\tilde O(D/\varepsilon)$ rounds [1, Thm 9]. The estimates never
   underestimate. This is where Lemma 14′ enters.
3. **Lemma V** answers the virtual-source queries from the labels.

Two constants handle unreachable vertices and deleted edges, and the tree comes from running
the algorithm on $w'(e)=n^2w(e)+1$. Details are in `notes/NOTES.md` §3.

### Lemma V (virtual source)

**Lemma V.** Given the labels, $(1+\varepsilon)$-approximate distances from a virtual source with
offsets $\varphi$ take $\tilde O(D/\varepsilon)$ rounds.

Every bag $X$ computes $A_X(h)=\min_{u\in X}\varphi(u)+\tilde d_X(u,h)$ for each hub $h$ by a
convergecast. Leaf bags solve their part exactly. Then each $v$ takes the minimum of
$A_X(h)+\tilde d_X(h,v)$ over all bags $X\ni v$ and all their hubs, and of its leaf values.

The minimum has to run over **all** bags that contain $v$. The query in the proof of
[1, Thm 4] uses only the lowest bag that separates the two endpoints. As we read it, that can give a wrong value when
the labels store distances in $G[X]$, because a shortest path can leave that bag. A small
counterexample:
- the root separator is $\lbrace a,b\rbrace$, with children $X=\lbrace s,a,b,c,u\rbrace$ and $\lbrace w,a,b\rbrace$;
- $X$ has separator $\lbrace c\rbrace$, with children $\lbrace s,a,c\rbrace$ and $\lbrace u,b,c\rbrace$;
- the arcs are $s\to a$ (1), $a\to w$ (1), $w\to b$ (1), $b\to u$ (1), $a\to c$ (100), $c\to u$ (1) and $s\to c$ (100).

Here $d(s,u)=4$ via $w$, which lies outside $X$, but the query at $X$ returns 101. On random
instances `sim/check.py` finds the single-bag query wrong on about 6% of pairs.

### The gap in [1] and the repair

**Where the gap is.** The labels of [1] come from distance oracles for the bags, built bottom up. At
each bag the hub distances are written as a quasimetric, fitted by a linear program to a cyclic
order of the hubs, and realized by a small planar graph. [1, Lemma 14] provides the cyclic order.
It claims that cutting the bag open along a network of hub paths merges all of its holes into
one face. As we read it, this does not hold in three configurations that are consistent with all properties of the
decomposition:
1. **Separator chords.** An edge between two separator vertices, drawn inside the separator,
   splits a hole of a child bag in two. In 58 of 100 random weightings no cyclic order makes
   the linear program feasible, and the worst instance is off by a factor of 1.64.
2. **Virtual closing edges.** When separators close through edges drawn in a face of $G$, the
   cut can disconnect the bag. On a $13\times 8$ grid one vertex then cannot reach another at
   all, although their distance in $G[X]$ is 20.
3. **Holes that touch at one vertex.** The construction adds no path between them, so the two
   holes stay two faces. 53 of 60 weightings have no valid order, and the worst is off by 1.73.

A control run on 300 instances with all hubs on one face gave factor 1 every time, so these
are not artefacts of the linear program. The scripts are in `sim/counterexamples/` (`g2_chord_bfs.py`,
`g2_chord.py`, `g2_virtual.py`, `g2_pinch.py`, and the control `lp_sanity.py`).

**The repair** (`notes/LEMMA15.md`) has two layers.
- **Topological layer: tiles (§3).** A growing set $\Gamma_d$ of corners of $G$ is kept
  connected, as a subgraph of the radial graph. Its faces are the *tiles*, and since
  $\Gamma_d$ is connected, every tile is a disk. Edges are labelled by the bag they belong to.
  Each bag adds new corners where labels change around its separator, along its separator
  path, and if needed along a path to $\Gamma_d$. Nothing is cut. **Lemma 14′** states what
  the analytic layer needs:
  - one label per tile;
  - $O(D\log n)$ new corners per bag and $O(D\log^2 n)$ ports per bag;
  - every tile's piece is drawn in a disk with its ports in boundary order;
  - child tiles glue exactly into their parent tile, and into $G[X]$;
  - every step runs in $\tilde O(D)$ rounds.

  None of the three configurations above can occur with tiles (§3.6).
- **Round count: Property 6.** On $G_m=K_{2,m}$ plus the edge $uw$, every child that receives
  a petal must contain both $u$ and $w$. With separators and leaves of size $O(\log n)$, about
  $n/\log^2 n$ bags of one depth then contain the edge $uw$, not two. Correctness never uses
  this property, but the parallel schedule of [1] does.
- **Region bags (§9).** Every edge has two sides, and each bag $X$ keeps a set $E_X$ of
  sides: the part of the plane it was cut from. Its region graph $R_X$ has the edges with a
  side in $E_X$. The children of $X$ split $E_X$, so every edge lies in at most two region
  graphs per depth (Lemma B1(a)). The separation properties carry over (Lemma B1(b) to
  (d)), and so do §3 to §6 and Lemma V, with sizes one log factor larger.
  - The spanning tree $T_X$ is the BFS tree restricted to $R_X$ plus connectors. Lemma B1(e)
    bounds its components by $3+(d-1)(d+2)/2$ at depth $d$, so its diameter is
    $O(D\log^2 n)$. The proof counts how often a child meets the separator, against the
    holes of the parent's region. [8, Claim 4.6] gives one new component per level, and we see a
    possible gap there (`notes/LEMMA15.md` §1).
  - The separator is Lemma B5. A thin neighbourhood of $T_X$ has a circle as boundary, and
    non-tree edges are non-crossing chords of the outside. The number of vertices on one side
    of a fundamental cycle is read off the number of tree-edge sides along one arc of that
    circle, so all counts are prefix sums along a tour that passes each tree edge twice, computed in $O(\text{depth})$
    rounds. If no real fundamental cycle is balanced, a fan of virtual chords inside one face
    finds one, as in the classical planar
    separator theorem. Every other step is flooding or BFS inside $R_X$. We use
    this instead of [8, Thm 4.4], whose proof re-embeds an augmented graph with [15], which
    need not keep the embedding the regions refer to.
- **Analytic layer (§4 to §7).** Lemma 15 of [1] has further gaps, all fixed here:
  - with the witness suggested in the text, the error exponent doubles at every level;
  - the linear program has no triangle constraints;
  - the bit size of the solutions is not controlled;
  - two gluing steps are not proved;
  - unreachable pairs are not handled;
  - one property of the child bags is used without being stated.

  With $\varepsilon'=\varepsilon/(2(3H+1))$, where $H=O(\log n)$ is the height of the
  decomposition, the labels keep size $\tilde O(D/\varepsilon)$.
- **Realization.** In place of [1, Thm 2] we use [10, Thm 1], which is refereed: every
  quasimetric that is Monge for a prescribed circular order is realized by a plane digraph
  with $O(|T|^6)$ vertices and its terminals on the boundary in that order. CONGEST does not
  charge for local computation, so a bag's centre can find such a graph by exhaustive search.
  The proof in [10] is a greedy construction, but [10] bounds the running time only for
  finding the order, not for the construction. Polynomial local time would need that analysis,
  or [1, Thm 2], whose proof does not show the order guarantee.

### Theorem B (negative weights)

The bound below is that of the paper. [`notes/NEGATIVE.md`](notes/NEGATIVE.md) claims $\tilde O(D)$ with high probability.

**Theorem B.** Let $G$ be a planar digraph with integer weights of polynomial size, possibly
negative, hop diameter $D$ and source $s$. A CONGEST algorithm either computes exact distances
from $s$ or reports a negative cycle, in $D\cdot(\log n)^{O(\sqrt{\log n})}=D\cdot n^{o(1)}$ rounds
with high probability.

[6, Thm 2] reduces the problem to nonnegative SSSP from a virtual source, which Theorem A with
Lemma V solves in $\tilde O(D)$. In [6], the term $\sqrt n+D$ comes only from simulating
minor-aggregation steps. On planar networks these cost $\tilde O(D)$ through low-congestion
shortcuts [9, Cor. 4.6, Lemma 4.8]. Negative cycles are already reported by [6, Thm 60].

The reduction uses [6, Cor. 33]. As we read its base case, two sets of one recursion level can get
equal labels, which hints at a possible gap in its proof. A leader identifier in the label closes
this, see Section 8 of [`notes/NEGATIVE.md`](notes/NEGATIVE.md), where the paper is cited as [3].
We use the corollary in that form, and the statement of [6, Thm 2] as it stands.

### Lemma D, Theorem C and Theorem C′ (maximum flow)

The bound of Theorem C below is that of the paper. [`notes/NEGATIVE.md`](notes/NEGATIVE.md) claims $\tilde O(D)$ with high probability.

**Lemma D.** Take the face-disjoint graph $\hat G$ of [9, Sec. 3]. It has a star centre for
every vertex, a copy of the vertex for every corner, a cycle $E_R$ through the corners of each
face, one edge $E_C$ per primal edge, and star edges $E_S$. Weight it with 0 on $E_R$, the
dual dart lengths on $E_C$, and a large $M$ on $E_S$. Then $\hat G$ has a negative cycle iff the
dual graph has one, and otherwise distances between corners equal dual distances between their
faces. By [9, Props 1 to 3], $\hat G$ is planar, has hop diameter at most $3D+2$, and every
algorithm on it runs on $G$ with a factor 2 in rounds.

So primal algorithms solve dual distance problems: dual SSSP takes $\tilde O(D)$ with
nonnegative lengths (Theorem A) and $D\cdot n^{o(1)}$ with negative ones (Theorem B). Both were
$\tilde O(D^2)$ [9, Lemma 2.2]. The weights on $E_C$ are already in [9, Prop. 5]; the new parts
are the weights on $E_R$ and $E_S$ and running primal algorithms on the result.

**Theorem C.** Let $G$ be a directed planar network with integer capacities in
$\lbrace 0,\dots,\mathrm{poly}(n)\rbrace$ and terminals $s,t$. A CONGEST algorithm computes a maximum
st-flow, its value and the flow on every edge, in $\min\lbrace\tilde O(D^2),\ D\cdot n^{o(1)}\rbrace$
rounds with high probability.

The proof is the reduction of [11] as used in [9, Sec. 6.1]: a binary search on the flow value,
where each step is a dual negative-cycle test, now done with Lemma D and Theorem B. A minimum
cut follows from reachability in the residual graph, in $\tilde O(D)$.

**Theorem C′.** If $s$ and $t$ lie on a common face, the maximum st-flow is computed exactly in
$\tilde O(D)$ rounds for directed networks, deterministically given a planar embedding. This
is the method of [12]:
add a chord between $s$ and $t$ inside the face and compute one dual SSSP with nonnegative
lengths. [9, Thm 1.3] gives a $(1-o(1))$-approximation for undirected networks in
$D\cdot n^{o(1)}$ rounds, and [18] one in $\tilde O(D)$ rounds for any $s$ and $t$.

### Theorem D (exact minimum st-cut, undirected)

**Theorem D.** Let $G$ be an undirected planar network with integer capacities of polynomial
size and terminals $s,t$. A CONGEST algorithm computes the value of a minimum st-cut, which is
the maximum st-flow value, in $\tilde O(D)$ rounds; every vertex learns its side and its cut
edges. It is deterministic given the embedding algorithm of [15], as in [18], and
deterministic face identifiers (G6).

[18] computes a $(1+o(1))$-approximate minimum st-cut with a recursion: $O(\log n)$
levels of incisions in the dual, each with $O(1)$ rounds of SSSP, one source per annulus. Its correctness argument
[18, Lemma 2.7] holds unchanged with exact shortest paths. Its recursion needs one repair
(Lemma S below), and the SSSP step needs replacing. [18] runs approximate SSSP on each annulus through minor aggregation, because
annuli can have large diameter. We instead run Theorem A on the whole graph $\hat G_\ell$ of
[18, Thm 3.1], which is planar, has hop diameter at most $4D+4$ (from the bound $4D$ between
star centres of [18, Lemma 3.4]) and is simulated on $G$ with
four rounds per round. Its weights are 0 on the paths that represent dual nodes,
$K\cdot c(e)+1$ on the edges that represent dual edges of live annuli, and a large $M$ on all
other dual edges and on the star edges between copies of a vertex, from a virtual source with
one zero-weight arc per annulus. As in
Lemma D, distances below $M$ are exact annulus distances, and the $+1$ breaks ties so that
the parent choices form shortest-path trees. Details are in `notes/NOTES.md` §5.

**The endpoint repair.** [18, Remark 3.3] adjusts $\hat G_\ell$ at $s$ and $t$ through two
edges $e_0$ and $e_{\text{last}}$ next to the first and last dual nodes of the first cut path.
Read literally, it breaks [18, Thm 3.1 (1), (2)] in three ways (scripts in `sim/thmD/`):
- If a later incision passes through $e_0$ or $e_{\text{last}}$, Remark 3.3 treats that edge like
  any other incised edge. Its copies and its $E_C$ edge then attach to the plain copy of $s$ or $t$
  that belongs to the node-part on the other side of the endpoint split, so the paths of
  $\hat G_\ell$ on that face no longer match its node-parts, and the two sides of the split are
  joined at cost 0. Smallest witness: vertices 0 to 3, edges
  $\lbrace 0,3\rbrace,\lbrace 0,1\rbrace,\lbrace 1,2\rbrace,\lbrace 2,3\rbrace$ with capacity 1 and
  $\lbrace 3,1\rbrace$ with capacity 5, $s=1$, $t=2$: minimum cut 2, computed 0 in 3 of 120 runs
  that vary $f$, $g$ and the corners, those where $P_1$ runs through $e_{\text{last}}$.
- If $e_0=e_{\text{last}}$ is the edge $st$, the two endpoint rules change the copies of the same
  edge: the dual edge $(p_0^0,p_{\text{last}}^1)$ gets no $E_C$ edge and two wrong ones appear. On
  a triangle $s,t,x$ with capacity 3 on $st$ and 1 elsewhere, both ends choose $st$ in 5 of 80
  runs, and the literal graph fails its checks in each of them.
- [18, Sec. 5] lets $s$ take either edge of the face $p(p_0)$ at $s$ whose dual is off the path
  as $e_0$, but the formula fits only one of the two. In 72 of 300 random instances that edge
  lies on the path; then we use the mirrored copy.

The repair: an incised $e_0$ attaches on the cut side to a fresh copy of $s$ (and likewise
$e_{\text{last}}$ at $t$), and each dual edge joins the copies its two path edges actually
attach to. It is local at $s$ and $t$ and adds at most two vertices. The repaired graph passed
79,000 runs on 64,000 instances with exact distances, trees and cut values; every one of 1,848
graphs built for a planarity check was planar with hop diameter at most $4D+4$. The literal
graph failed in about a third of the instances. Lemma R (`notes/GHAT_REPAIR.md`, 2026-10-29)
defines the repaired graph formally and proves what Theorem D needs from it: the properties
[18, Thm 3.1 (1), (2)], planarity with an explicit rotation at every copy, the diameter bound,
and the local phase of [18, Lemma 3.17]. Its definition, its properties (1), (2) and (5), the
planarity (3) with the rotation of Table R, the hop bound and the copy count of (4), the
combinatorics of the global and local phases in (6) and the distances on the repaired graph hold in Lean (`lean/SsspFlow/GHat.lean`,
`lean/SsspFlow/GHatDist.lean`, `lean/SsspFlow/GHatProps.lean`, `lean/SsspFlow/GHatPlanar.lean`). An independent implementation of its definition
matched the tested graph on 98,000 instances. Lemma R needs a description of the dual nodes
that is not stated in [18]. Lemma N proves it, by induction over the levels, and the reduction
is correct for every legal choice at $s$ and $t$. In Lean, the pieces of Definition R are the
vertices of the split model of the incisions and its pairs are the edges, every annulus of a
level is a component of the token graph of the whole level, and so the length $\lambda_t$ of an
annulus is the distance of its two pieces in that token graph, and in the repaired graph when it
is below $M$ (`lean/SsspFlow/GHatSplit.lean`, `lean/SsspFlow/Annuli.lean`). These failures may
come from a misreading of [18] on our side. We have not checked whether they affect the approximate algorithm of [18].

**The recursion repair (Lemma S).** The recursion of [18, Alg. 3] computes the shortest
cycle $P_i$ through the middle index $i$ of an annulus with index range $[j,k]$, and then
drops every index strictly between $i_1$ and $i_2$, the least and greatest index of the first
cut path on $P_i$ ([18, Claim 2.4, Lemma 5.6]). The reason given is that $P_{i_1}$ or $P_{i_2}$
is no longer. But an annulus can hold copies of the first cut path outside $[j,k]$, so $i_1$ or
$i_2$ can lie outside the range and be dropped by another annulus. There are
instances where two drops rest on each other and no computed cycle is minimum, with exact
shortest paths that are all unique. Smallest: a simple graph with 11 vertices and 22 edges,
minimum cut 15, computed 37 (`sim/thmD/testR/logs/trace_min_simple0.txt`). The driver
`sim/thmD/thmD.py` gives 37 as well. The repair computes two more cycles in every annulus that is not
a leaf, at $i^-=\max(i_1,j)$ and $i^+=\min(i_2,k)$. That is two more SSSP calls per level, so the
round bound is unchanged. Lemma S (`notes/RECURSION.md`) proves an interval form of
[18, Claim 2.4]: a dropped index is dominated by every index between it and $i_1$, or by every
index between it and $i_2$. So one of $i^-$, $i^+$ carries the minimum. This recursion argument is
in Lean (`lean/SsspFlow/Recursion.lean`), with the interval form and Lemma O as hypotheses. The interval form is in Lean
as well (`lean/SsspFlow/WitnessInterval.lean`), and its separation step (S_1) follows from a drawing of the annulus as a
planar map with the two copies of the first cut path on one face (`lean/SsspFlow/Separation.lean`). The cut of a planar
map along a shortest path between corners of two different faces is such a drawing, so Lemma S1 holds in Lean on the cut
itself, with no hypothesis beyond the map, the path and the weights (`lean/SsspFlow/CutMap.lean`,
`lean/SsspFlow/CutAnnulus.lean`). The facts of Lemma O that the recursion uses hold in Lean as well, in a split model of
the incisions, and with them a run of the recursion on the cut computes the least $\lambda_t$
(`lean/SsspFlow/Pieces.lean`, `lean/SsspFlow/Run.lean`). With the repair the driver
is right on all 25 failing instances of the search (161 of 300 runs were wrong without it)
and on 1,440,000 sweep instances, where it made 6 errors in 1,200,000 without the repair.
Lemma S needs a side lemma (Lemma O) about one incision, which the proof of Theorem D also uses,
and the exact form of [18, Claim 2.3]. `notes/LEMMA_O.md` proves both, by an induction over the
levels in which each incision is a simple closed curve and the sides are its two sides; the
overlap rule is exact on all of $[j,i]$, from any common node. Two points of Lemma O are readings
of [18]: the bound in the overlap test is the copy of the parent's incised part, not its whole path, and a side with overlap or an empty
range gets no call (`notes/LEMMA_O.md` §9). As
we read [18], its own approximate recursion has the same defect; we have not checked whether
another reading avoids it.

## What is assumed

Beyond the results cited in the proofs, these enter as black boxes, except (G8), which is proved in Lean:
- **(G1) The decomposition** of [1, Lemma 9], as built in [8, Sec. 4.2]. We use the shape of
  its child bags as we read it off [8], and spanning trees of diameter $O(D\log n)$ per bag.
  [1] states height $O(D)$, which [8] does not give; the difference costs one log factor.
  This is needed only for the induced form of the labels (`notes/LEMMA15.md` §3 to §6). The
  final theorems use the region decomposition of §9, which is constructed and analysed there;
  its height bound and bag identifiers are only sketched.
- **(G3) Realization**, [10, Thm 1], with the size bound of [10, Section 5]. It gives existence
  only, so a bag centre searches exhaustively, which takes exponential local time (CONGEST does
  not count it).
- **(G4)** Distances in a graph drawn in a disk satisfy the Monge condition in boundary order.
  This is standard. The notes give the proof, and `lean/SsspFlow/Crossing.lean` proves it for
  rotation systems.
- **(G5) Distance oracles** for planar digraphs [13, Thm 3.16], as used in [1, Lemma 11], with the
  reachability labels of [13, Thm 2.7] for lengths 0. `DistanceLabelBox` combines the two into one query over all
  scales, for every planar rotation system; this combined form is ours.
- **(G6) Face identifiers** in $\tilde O(D)$ rounds [9, Lemma 5.11], deterministically
  [18, Lemma 3.17] with [20, Thm 1.5]. `FaceIdBox` states the deterministic form composed from these.
- **(G7) The low-diameter decomposition** of [6, Lemma 4, Cor. 27, Lemma 5, Prop. 32, Cor. 33], in the form of
  Lemma 2 of `notes/NEGATIVE.md` with the repairs of its Section 8, in $\tilde O(D)$ rounds by [9, Cor. 4.6, Lemma 4.8]
  (`LDDBox`). This form is derived from the sources.
- **(G8) The duality of planar minimum cuts**, stated for the cut map of `lean/SsspFlow/CutMap.lean` (`CutDuality`).
  The duality is classical; its form on this cut map is ours, and it is proved in Lean (`cutDuality` in
  `lean/SsspFlow/CutDualityProof.lean`).

The proof in Lean of the Label Hypothesis takes (G3), (G5) and (G6) as hypotheses. It builds its decomposition
itself, so it does not use (G1), it proves what it needs of (G4), and it proves the aggregation primitive it calls.
Theorem A in Lean takes the same three as hypotheses, since the smoothing of [3] is proved as well. Theorems B and
C in Lean take (G7) as well. Theorem D in Lean takes only the same three (`RData.theoremD_net_of_cited_cut`),
since (G8) is proved (`cutDuality`).

## Machine-checked proofs (`lean/`)

Lean 4 (`leanprover/lean4:v4.36.0-rc1`) with Mathlib; the exact Mathlib revision is pinned in
`lean/lake-manifest.json` and in `lean/lakefile.toml`. All theorems depend only on the
standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`.
`lake env lean SsspFlow/Axioms.lean` prints the axioms of every named theorem; its output is in
`lean/axioms.txt`. In a fresh clone, run
`lake exe cache get` before `lake build`, or Lake compiles all of Mathlib from source.

- `lean/SsspFlow/LemmaV.lean`, theorem `SsspFlow.Hierarchy.lemmaV`: Lemma V for an abstract bag
  hierarchy with arc lengths in $[0,\infty]$, distances as infima over walks, and estimates
  within $1+\varepsilon$ of the distances in each bag. The hypotheses on the hierarchy follow
  from the decomposition's separation property. No finiteness is assumed.
- `lean/SsspFlow/LemmaD.lean`: Lemma D.
- `lean/SsspFlow/Replacement.lean`: the crossing step, the telescoping and the two cases of the undirected formula of `notes/REPLACEMENT.md`.
- `lean/SsspFlow/Recursion.lean`: the recursion argument of Lemma S2 of `notes/RECURSION.md`, on
  an index model of [18, Alg. 3] with the conclusion of Lemma S1 and (INV) as hypotheses. With
  the two extra calls, the least computed length is the minimum (`Recursion.Rec.isLeast`);
  without them the recursion can miss it (`Recursion.miss`, on the index pattern of the
  eleven-vertex instance).
- `lean/SsspFlow/WitnessInterval.lean`: Lemma S1 of `notes/RECURSION.md`, the interval form, on the level-one annulus
  as a weighted graph with two copies of each face of $P$. The facts on $P$, (P) and the copies of its parts, are
  fields of `Annulus`, and the separation step (S_1) is the hypothesis `Annulus.Sep`. `Annulus.witness_interval`: on
  a shortest walk between the two copies of $p_i$, the least and the greatest index of a copy are
  $\min(i,x,y)$ and $\max(i,x,y)$, and every index strictly between them is dominated by every index between it
  and one of the two. `Annulus.nodeOfWalk` gives the field `dom` of a node of `Recursion.lean`.
- `lean/SsspFlow/Separation.lean`: the separation step (S_1) when the annulus is drawn as a planar map in which the
  copies $p_0^0,\dots,p_m^0,p_m^1,\dots,p_0^1$ are corners of one face in this cyclic order. A walk from $p_x^0$ to
  $p_y^1$ and a walk between the two copies of $p_t$, with $t$ strictly between $x$ and $y$, join interleaved corners
  of that face, so the crossing lemma of `Crossing.lean` gives a common vertex (`Annulus.sep_of_faceDrawn`).
  `Annulus.witness_interval_of_faceDrawn` is Lemma S1 for such an annulus.
- `lean/SsspFlow/CutMap.lean`: the cut of a rotation system $R$ along a path $p_0,\dots,p_m$ through distinct vertices,
  with corners at $p_0$ and $p_m$ on two different faces. Every edge is doubled into a digon, and the doubled map is
  split at the two corners of the slit at each $p_t$. `CutPath.psi_eq`: the first returns of the rotation and of the
  faces to these corners compose to the cycle $p_0^0,\dots,p_m^0,p_m^1,\dots,p_0^1$. `CutPath.faceDrawn`: if $R$ is
  planar and connected, the cut is planar and these copies are corners of one face in this cyclic order, at distinct
  vertices. `CutPath.isWalk_fst`: a walk of the cut is a walk of $R$.
- `lean/SsspFlow/CutAnnulus.lean`: the level-one annulus on the cut, for dart weights that agree on the two darts of each
  edge and a shortest path $P$ from $p_0$ to $p_m$ with positive weights. An edge joins two distinct vertices of the cut that a
  dart joins, with the least weight of such a dart. `CutPath.short` is (P), `CutPath.copy` gives the copies of the
  parts of $P$, and `CutPath.witness_interval` is Lemma S1 on the cut.
- `lean/SsspFlow/Incision.lean`: the cut of a disk along one chord. In the split of the doubled map at a set $\Gamma$ of
  corners, `Boundary` says that a list holds the corners of $\Gamma$ on one face of the split in their cyclic order; if
  the map is planar and connected and $\Gamma$ is connected, a corner of $\Gamma$ lies in the component of the list
  exactly if it lies on the list (`Boundary.gcomp_iff`). A `DiskChord` is a walk from the vertex of a corner $k_a$ to
  the vertex of another corner $k_b$ of one boundary $k_a,a_1,\dots,a_p,k_b,b_1,\dots,b_q$, along distinct edges that
  are not cut, through distinct inner vertices without a corner of $\Gamma$. Cutting along it adds the two digon
  corners $m_j$, $r_j$ of each edge to $\Gamma$. `DiskChord.boundary_one`, `DiskChord.boundary_two`: the cut has the
  boundaries $m_0,\dots,m_{n-1},k_b,b_1,\dots,b_q$ and $k_a,a_1,\dots,a_p,r_{n-1},\dots,r_0$, and the other
  boundaries stay. `DiskChord.gcomp_one_iff`, `DiskChord.gcomp_two_iff`, `DiskChord.not_gcomp`: these are two
  different components. `DiskChord.cut_inner`, `DiskChord.cut_start`, `DiskChord.cut_stop`: every vertex of the chord
  splits into one vertex on each side, and the other vertices stay (`DiskChord.fconnect_cut_iff`).
  `DiskChord.isWalk_one`, `DiskChord.isWalk_two`: the two copies of the chord are walks of the cut, one on each side.
- `lean/SsspFlow/Exchange.lean`: the exchange behind (C23) of `notes/LEMMA_O.md`, for dart weights that agree on the
  two darts of each edge. Let $a,b,c,d,e$ be corners in this cyclic order on one face of a planar map, and let $P$ be
  a shortest walk of finite length from the tail of $b$ through the tail of $e$ to the tail of $c$. A walk from the
  tail of $a$ to the tail of $d$ crosses both parts of $P$, and swapping in the part of $P$ between the two crossings
  gives a walk through the tail of $e$ that is no longer. So the distance from $a$ to $d$ is at least the distance
  from $a$ to $e$ plus the distance from $e$ to $d$ (`FaceDrawn.exchange`), and equal to it by the triangle inequality
  (`walkDist_triangle`).
- `lean/SsspFlow/EdgeCut.lean`: the cut of one edge whose digon corners $m$, $r$ are not in $\Gamma$, from the vertex
  of a corner $k_1$ of $\Gamma$. If the head carries no corner, the boundary $k_1,a_1,\dots,a_p$ becomes
  $k_1,a_1,\dots,a_p,m,r$ (`EdgeCut.boundary_slit`) and the head stays one vertex (`EdgeCut.cut_head_free`). If the
  head carries the corner $k_2$, the boundary $k_1,a_1,\dots,a_p,k_2,b_1,\dots,b_q$ becomes the two boundaries
  $k_1,a_1,\dots,a_p,r$ and $m,k_2,b_1,\dots,b_q$ (`EdgeCut.boundary_hi`, `EdgeCut.boundary_lo`), and the head splits
  in two (`EdgeCut.cut_head`). The tail splits in two (`EdgeCut.cut_tail`), the copy $(d,\mathrm{true})$ of the edge
  starts at the vertex of $k_1$ (`EdgeCut.cut_rot_k1`), the other boundaries and vertices stay
  (`EdgeCut.boundary_of_boundary`, `EdgeCut.fconnect_cut_iff`), and the corners stay connected
  (`EdgeCut.skeletonConnected`).
- `lean/SsspFlow/WalkCut.lean`: the cut along a walk. A `WalkCut` is a walk of the split from the
  vertex of $k_a$ to the vertex of $k_b$ for a boundary $k_a,a_1,\dots,a_p,k_b,b_1,\dots,b_q$, with distinct vertices
  and distinct edges, whose vertices after the first carry no corner of $k_a,a_1,\dots,a_p$. Unlike a `DiskChord` it
  may pass through corners of $b_1,\dots,b_q$ and run along edges cut at both digon corners, the first of them through
  its copy $(d,\mathrm{true})$. Cutting it adds the digon corners of all its edges to $\Gamma$, one edge at a time
  (`WalkCut.state`). If the map is planar and connected and $\Gamma$ is connected, the side of $k_a$ has the boundary
  $k_a,a_1,\dots,a_p,r_n,\dots,r_1$, with $r_j$ the digon corner of the $j$-th edge at its head
  (`WalkCut.boundary_hi`), and its corners are the corners in the component of $k_a$ (`WalkCut.gcomp_hi_iff`). The
  copies $(d,\mathrm{true})$ of the edges form a walk on this side (`WalkCut.isWalk_hi`), every vertex of the walk has
  exactly one part on this side (`WalkCut.part_hi`, `WalkCut.part_hi_last`), and the other vertices stay
  (`WalkCut.fconnect_cut_iff`). If moreover the vertices after the first carry no corner of $k_b,b_1,\dots,b_q$
  and the last edge, if it is cut at both digon corners, is used through its copy $(d,\mathrm{false})$, the walk
  read backwards is a `WalkCut` that cuts the same edges (`WalkCut.reverse`, `WalkCut.reverse_Γ'`). Then the side
  of $k_b$ has the boundary $k_b,b_1,\dots,b_q,m_1,\dots,m_n$, with $m_j$ the digon corner of the $j$-th edge at
  its tail (`WalkCut.boundary_lo`, `WalkCut.gcomp_lo_iff`), the copies $(d,\mathrm{false})$ of the edges form a
  walk on it (`WalkCut.isWalk_lo`), every vertex of the walk has exactly one part on it (`WalkCut.part_lo`,
  `WalkCut.part_lo_last`), and the two sides are different components (`WalkCut.not_gcomp`).
- `lean/SsspFlow/Overlap.lean`: (C23) of `notes/LEMMA_O.md` for a planar map with a face whose corners read
  $\kappa_0(x_a),\dots,\kappa_0(x_b),L_b,\kappa_1(y_b),\dots,\kappa_1(y_a),L_a$ in this cyclic order, the form of the
  boundary of a live annulus with its pieces of $p_t^0$ and $p_t^1$ and its bounding paths $P_a$ and $P_b$
  (`cornerSeg`), for dart weights that agree on the two darts of each edge. If a shortest walk from the tail of
  $\kappa_0(i)$ to the tail of $\kappa_1(i)$ passes through the tail of $\kappa_0(x_a)$, of a corner of $L_a$ or of
  $\kappa_1(y_a)$, then for $\max(x_a,y_a)\le\mu\le i$ the distance from $\kappa_0(\mu)$ to $\kappa_1(\mu)$ is the
  distance from $\kappa_0(\mu)$ to that vertex plus the distance from it to $\kappa_1(\mu)$ (`FaceDrawn.overlap_a`). The
  same holds with $\kappa_0(x_b)$, $L_b$ and $\kappa_1(y_b)$ for $i\le\mu\le\min(x_b,y_b)$ (`FaceDrawn.overlap_b`). Both
  follow from `FaceDrawn.exchange`, a face read from another corner (`FaceDrawn.rotate`) and the symmetry of the
  distance (`walkDist_comm`).
- `lean/SsspFlow/Reroute.lean`: (INV) of `notes/LEMMA_O.md` on the side of $k_a$ of the cut along a walk. A walk of
  the cut is a walk of the split (`isWalk_of_split_subset`), so distances do not shrink
  (`walkDist_le_of_split_subset`). Let the walk of the cut be a shortest walk between its ends, of finite length, for
  dart weights that agree on the two darts of each edge. Then a walk of the split between two darts of the side of
  $k_a$ gives a walk of the cut between them that is no longer (`WalkCut.reroute`). It follows the first walk up to
  its first vertex on the walk of the cut, runs along the copies $(d,\mathrm{true})$ to its last vertex there and
  follows the first walk from there (`IsWalk.split_first`, `IsWalk.split_last`, `WalkCut.lift_first`,
  `WalkCut.lift_last`). So on the side of $k_a$ the distances after the cut are the distances before it
  (`WalkCut.walkDist_hi`).
- `lean/SsspFlow/Live.lean`: the invariant (I) of `notes/LEMMA_O.md` in the split model. A live annulus
  (`CutPath.Live`) is the component of a corner of $\Gamma$ in the split of the doubled map whose boundary reads
  $\kappa_0(x_a),\dots,\kappa_0(x_b),L_b,\kappa_1(y_b),\dots,\kappa_1(y_a),L_a$ (`liveBoundary`). Its corner
  $\kappa_0(t)$ lies at the copy $p_t^0$ of the cut and $\kappa_1(t)$ at $p_t^1$, the corners of $L_a$ and $L_b$
  lie off the path, no cut edge off the path has both digon corners on the boundary, and the distance between
  $\kappa_0(t)$ and $\kappa_1(t)$ is $\lambda_t$ for $\max(x_a,y_a)\le t\le\min(x_b,y_b)$. The cut of the doubled
  map along the path is one (`CutPath.liveOne`, Claim 2). A step (`CutPath.Live.Step`) is a simple walk $Q$ from
  the vertex of $\kappa_0(x)$ to the vertex of $\kappa_1(y)$, shortest between its ends and of finite length, with
  its inner vertices off the path and through no edge of the path. It uses each cut edge through one of its two
  copies only (`CutPath.Live.hold_of_walk`, `edges_of_copies`). If the side of $\kappa_0(x)$ holds another corner,
  or $Q$ has more than one edge, or its first edge is not cut, then $Q$ starts on a cut edge through its copy
  $(d,\mathrm{true})$ (`first_of_boundary`, from the head of a cut edge, `head_eq_psi`). Then the cut along $Q$ is a
  `WalkCut`, read from $\kappa_0(x)$ (`CutPath.Live.hiCut`) or backwards from $\kappa_1(y)$
  (`CutPath.Live.loCut`). If $Q$ avoids the corners of $L_b$, the side of $\kappa_0(x)$ is a live annulus with
  $x_a=x$ and $y_a=y$ (`CutPath.Live.hi`). If $Q$ avoids the corners of $L_a$, the side of $\kappa_1(y)$ is a live
  annulus with $x_b=x$ and $y_b=y$ (`CutPath.Live.lo`). The distances on the side come from
  `WalkCut.walkDist_hi` (Claim 13), and the rest of the invariant passes to the side (Claim 14, `WalkCut.old_hi`).
- `lean/SsspFlow/Pieces.lean`: (I3) of `notes/LEMMA_O.md`. A dart of the doubled map at $p_t$ lies in the cut at
  exactly one of the copies $p_t^0$, $p_t^1$ (`CutPath.sector`, `CutPath.not_sector_both`), and a dart of an edge of
  the path joins two copies of one side (`CutPath.side_eq`, `CutPath.not_mem_Γ_of_sides`). A dart of a live annulus
  at the copy $p_t^0$ lies at the vertex of $\kappa_0(t)$, and then $x_a\le t\le x_b$; at the copy $p_t^1$ it lies at
  the vertex of $\kappa_1(t)$, and then $y_a\le t\le y_b$ (`CutPath.Live.piece`). A simple shortest walk of finite
  length from the vertex of $\kappa_0(i)$ to the vertex of $\kappa_1(i)$ contains a step: its part from its last
  vertex at a copy $p_x^0$ to the first vertex at a copy $p_y^1$ after it (`CutPath.Live.exists_step`, and
  `CutPath.Live.exists_step_sel` with these two choices). Every split of such a walk at a vertex at a copy $p_x^0$ and
  a vertex at a copy $p_y^1$, with no dart after the first ending at a copy $p_r^0$ and no dart between them starting
  at a copy $p_r^1$, gives a step with the darts between them (`CutPath.Live.step_of_split`).
- `lean/SsspFlow/ShortestSimple.lean`: for costs at least $1$ a sublist costs at least the number of dropped entries
  less (`CutPath.Live.sum_add_length_le`), so a shortest walk of a live annulus is simple
  (`CutPath.Live.shortest_simple`) and every shortest walk contains the step of `CutPath.Live.exists_step_sel`
  (`CutPath.Live.exists_step_of_shortest`).
- `lean/SsspFlow/Run.lean`: the recursion [18, Alg. 3] with the repair, on the live annuli of the split model. A run
  on a live annulus with the index range $[j,k]$ (`CutPath.Run`) is a leaf if $k\le j+1$, with the lengths at $j$ and
  $k$. Otherwise it takes a shortest walk $P_i$ from $\kappa_0(i)$ to $\kappa_1(i)$ for $i=\lfloor(j+k)/2\rfloor$,
  the least and the greatest index $i_1$, $i_2$ of a copy of the path at a vertex of $P_i$ (`CutPath.idx`) and a step
  of $P_i$, and it computes the lengths at $i$, $\max(i_1,j)$ and $\min(i_2,k)$. Each side has an overlap, if $P_i$
  passes through a corner of its bound, and then the length through that corner is computed for every index between
  the end of the range and $i$; or its child is the live annulus on its side of the step (`CutPath.Live.lo`,
  `CutPath.Live.hi`); or its range is empty. The bound of the side of $j$ is $\kappa_0(x_a)$, $L_a$, $\kappa_1(y_a)$
  and that of the side of $k$ is $\kappa_0(x_b)$, $L_b$, $\kappa_1(y_b)$; the two end corners belong to the bound
  also where no bounding path exists, which (C23) allows. Every computed length is $\lambda_t$ of its index $t$
  (`CutPath.Run.vals_eq`), in the annulus by (INV) and through the corner of an overlap by (C23). A walk of the cut
  gives a walk of the annulus of `CutAnnulus.lean` that is no longer (`IsWalk.exists_adjWalk`,
  `CutPath.exists_walk`, `CutPath.lamD_eq`). So Lemma S1 holds for the image of $P_i$ in the cut
  (`CutPath.Live.dom`), a run is a tree of the index model of `Recursion.lean` with the same computed indices
  (`CutPath.Run.toRec`, `CutPath.Run.computed_eq`), and by Lemma S2 the least computed length of a run on the cut is
  the least $\lambda_t$ (`CutPath.Run.isLeast`). A run on the cut exists (`CutPath.exists_run`,
  `CutPath.nonempty_run`), since shortest walks exist (`CutPath.Live.exists_shortest`) and a side without overlap
  avoids its bound, so that its child is a live annulus. `CutPath.recursion_cut` collects these facts for a planar
  connected map, natural dart weights that agree on the two darts of each edge, and a shortest path with positive
  weights between corners of two different faces.
- `lean/SsspFlow/GHat.lean`: Definition R of `notes/GHAT_REPAIR.md`, for a graph with a rotation system, a set of
  incised edges, a set of cut corners with their modes and a host for the pair of each unincised edge (`RData`): the
  tokens (`RData.IsTok`) and their pairs (`partner`), the face walk of the tokens (`RData.succ`), the links between
  consecutive tokens without a cut between them (`RData.Link`), the pieces (`RData.Piece`), the copies (`Copy`,
  `RData.Valid`), the E_R edges after repair (a) (`RData.alpha`, `RData.beta`), the E_S edges (`RData.ES`) and the
  ends of the E_C edges after repair (b) (`RData.att`). Claims 1 and 2 of the note: the ends of an E_R edge are valid
  copies other than star centres (`RData.valid_alpha`, `RData.valid_beta`, `RData.alpha_ne_star`,
  `RData.beta_ne_star`), distinct if the graph has no loops (`RData.alpha_ne_beta`); $\alpha$ and $\beta$ are
  injective on tokens (`RData.alpha_inj`, `RData.beta_inj`); $\beta(y)=\alpha(z)$ exactly when $z$ follows $y$ in a
  piece (`RData.beta_eq_alpha_iff`); and every valid copy other than a star centre is an end of an E_R edge
  (`RData.exists_end`). So the E_R edges, directed from $\alpha$ to $\beta$, have in- and out-degree at most one.
  A copy belongs to the piece of its tokens (`RData.pieceOf_eq`), an E_R edge joins two copies of one piece
  (`RData.pieceOf_er`), and the copies of one piece are joined by E_R edges (`RData.ring_conn`). Hence the E_R edges
  of each piece form a path or a cycle, and those of distinct pieces are disjoint: property (1) of Lemma R. Property
  (2): the E_C edge of a pair joins the paths of the pieces of its two tokens (`RData.pieceOf_att`), at two copies of
  its host (`RData.owner_att_partner`).
- `lean/SsspFlow/GHatDist.lean`: the repaired graph as a multigraph on the copies (`RData.Arc`), with weight $0$ on
  E_R edges, a weight $\lambda(x)\ge0$ on the E_C edge of each token $x$ and $M\ge0$ on E_S edges, and the token
  graph on the pieces with the same weights. A walk of the token graph lifts to a walk of the repaired graph of the
  same weight between any copies of its end pieces (`RData.lift`). A walk of the repaired graph of weight below $M$
  between copies on E_R edges projects to a walk of the token graph between their pieces of the same weight
  (`RData.project`). So the distance of two copies is the distance of their pieces if that is below $M$, and at
  least $M$ otherwise (`RData.gdist_eq`), and a walk from a set of pieces closed under pairs stays in it
  (`RData.mem_of_walk`): the distance bullet of Theorem D. For the weights $K\cdot c+1$ with natural costs $c$ and
  $K$ at least the number of nodes, a walk of least weight has fewer than $K$ edges and least cost, and its weight
  divided by $K$ is that cost (`FaceDisjoint.Walk.wt_scaled`, `FaceDisjoint.Walk.decode`).
- `lean/SsspFlow/GHatProps.lean`: properties (4) to (6) of Lemma R, as far as they are combinatorics. E_S edges join
  copies of one vertex (`RData.owner_es`), and a valid copy other than a star centre is joined to the star centre of
  its vertex by one E_S edge, or by two for the copies L, R and X (`RData.star_walk`). If at most three corners are
  cut, the star centres of the two ends of an edge are joined by a walk of at most four edges (`RData.hop_dart`). So a
  walk of length $k$ in the graph gives walks of at most $4k$ edges between star centres and of at most $4k+4$ edges
  between other copies (`RData.hop_walk`, `RData.hop_copies`): the hop bound of property (4). Property (5): if the
  graph has no loops, every corner in the first face of a path through distinct faces has a flank that is not an
  edge of the path (`RotSystem.legal_flank`). Property (6): for a level before with fewer incised edges and the same
  cut corners, the parents of linked tokens are linked (`RData.link_parent`). So every piece refines a piece of the
  level before (`RData.parentPiece`, `RData.piece_parent`), and the end at the host of the parent of a token lies on
  the path of that piece (`RData.pieceOf_att_parent`): the refinement of Lemma N and the first part of Claim 3.
- `lean/SsspFlow/ListRot.lean`: a rotation system given by a list of darts at each vertex (`ListData.toRot`). Two
  darts lie at one vertex exactly when they lie in one list (`ListData.tail_eq_iff`), and a label of the darts that
  agrees on each dart and the reverse of the next dart in its list is invariant along faces
  (`ListData.lab_rev_rot_of_mem`).
- `lean/SsspFlow/GHatRot.lean`: the full repaired graph, Definition R with a rim edge at both ends of every edge, the
  copies $X(c)$ of the cut corners and the rerouted rims, with the lists of Table R at all copies (`RData.lst`).
  Every dart lies in the list of its tail (`RData.mem_lst_tl`, `RData.tl_of_mem`) and no list repeats a dart
  (`RData.lst_nodup`), so the lists define a rotation system (`RData.hRot`).
- `lean/SsspFlow/GHatPlanar.lean`: property (3) of Lemma R. The faces of the full repaired graph carry labels: a wheel
  at each dart of the graph, a quad at each edge, a face of the graph, and a lens at each incised dart
  (`RData.lab`). The label is invariant along faces (`RData.lab_face`) and takes every value (`RData.lab_surj`). With
  the counts of edges, vertices and faces (`RData.numEdges_hRot`, `RData.numVertices_hRot`, `RData.numFaces_hRot`),
  Euler's formula for the graph and connectivity (`RData.hRot_connected`), the full repaired graph is planar
  (`RData.hRot_planar`). The repaired graph $\hat G_\ell$ keeps all edges except the rims that are no E_C edges. Its
  rotation is the restriction, so it is planar (`RData.gRot_planar`), every kept dart is an arc of $\hat G_\ell$
  between the same copies and every arc is a kept dart (`RData.arc_of_keep`, `RData.keep_of_arc`). The face
  invariance needs that no incised dart has its tail corner cut in mode R and its head corner cut in mode L
  (`RData.NoConflict`). Any number of cut corners is allowed, at any vertices.
- `lean/SsspFlow/GHatRun.lean`: the levels of a run have no conflict. The two corners of a conflict are consecutive
  at one vertex of the dual, so a conflict needs two distinct cut corners there (`RData.noConflict_of_cut`). The cut
  corners of every level of a run are the corners of the cut at $s$ and $t$ (`CutPath.Run.cut_data`), at the vertices
  $p_0$ and $p_m$ of the dual path, and for $m = 0$ nothing is incised. So every level has no conflict, for any modes
  and hosts (`CutPath.Run.noConflict`), and its repaired graph is planar (`CutPath.Run.planar_data`). The count of
  copies of property (4): every copy of a level is a copy of its vertex (`RData.mem_copiesAt`), a vertex of degree
  $\deg$ has at most $3\deg + 1$ copies plus one for each cut corner at it (`RData.card_copiesAt`), and on a level of
  a run $s$ and $t$ have at most $3\deg + 2$ copies and every other vertex at most $3\deg + 1$
  (`CutPath.Run.card_copiesAt`).
- `lean/SsspFlow/GHatSim.lean`: the simulation of (4). The repaired graph as a simple graph on the copies
  (`RData.hatGraph`). An edge between copies at two different nodes is an E_R edge and follows an edge of the network
  (`RData.hatHost_of_adj`), and at most four such edges go from one node to another (`RData.card_cross_le`). So if
  each node knows the edges of the repaired graph at its own copies, the nodes run any algorithm on the repaired graph
  round for round, with messages of four times the width (`RData.run_hatSim`).
- `lean/SsspFlow/SubNet.lean`: each edge of a rotation system becomes a path of three edges (`RotSystem.subNet`).
  The result is a simple network for every rotation system, planar if the rotation system is connected and planar
  (`RotSystem.subNet_planar`), and of diameter at most $3k + 2$ if any two vertices are joined by a walk of at most $k$
  darts (`RotSystem.subNet_diam`). Renaming the nodes keeps planarity and diameter (`Net.relabel_planar`,
  `Net.relabel_diam`).
- `lean/SsspFlow/GHatNet.lean`: the repaired graph as a network. Every dart of the full repaired graph starts at a
  valid copy (`RData.valid_tl`), and a walk of $\hat G_\ell$ is a walk of the full repaired graph
  (`RData.isWalk_of_arcs`). Two valid copies whose vertices are at distance at most $D$ in $G$ are joined by at most
  $4D + 4$ arcs (`RData.arc_hop`). So the subdivided full repaired graph of every level of a run is a planar network
  on $\{0, \dots, n - 1\}$ of diameter at most $12D + 14$ (`CutPath.Run.hatNet`). The edges that $\hat G_\ell$
  drops can get the length $\infty$.
- `lean/SsspFlow/GHatLevel.lean`: the network of a level on fixed identifiers. For a plane network on $n$ nodes,
  the nodes of the subdivided repaired graph are named by a node, a neighbour and one of 21 kinds (`Net.nameC`,
  `RData.nameD`, `RData.name_injective`), so the names do not depend on the level. All other names hang as pendant
  nodes at the star centre of their node, in increasing order. The lists at the copies are those of Table R, with the
  star centre of a node in the order of its rotation list (`RData.hatNet`). They are rotations of the lists of the
  subdivided repaired graph (`RData.hatList_rot`, `RData.vList_rot`), and lists that are rotations of the lists of a
  network give the same graph and the same rotation (`Congest.Net.relist_planar`, `Congest.Net.relist_connected`,
  `Congest.Net.relist_diam`). The network of a level is planar (`RData.levelNet_planar`) and has diameter at most
  $12D + 16$ (`RData.levelNet_diam`).
- `lean/SsspFlow/GHatLevelSim.lean`: the nodes simulate the network of a level. The host of an identifier is the node
  that names it. An edge between two hosts is the middle edge of a token dart (`RData.levelNet_cross`), so it follows
  an edge of the network (`RData.levelNet_host`), and at most four go from one node to another
  (`RData.levelNet_card_cross`). If each node knows the edges at its own identifiers, the nodes run any algorithm on
  the network of a level round for round, with messages of four times the width (`RData.run_levelSim`).
- `lean/SsspFlow/GHatLevelDist.lean`: distances in the network of a level. The arcs of $\hat G_\ell$ get length $0$
  on E_R arcs, $\lambda$ of the token on E_C arcs and $M$ on E_S arcs (`RData.arcW`), and every kept dart of the full
  repaired graph is an arc of the same length between the same copies, and conversely (`RData.arc_of_keep_w`,
  `RData.keep_of_arc_w`). With these lengths on the middle edges of kept darts, $0$ between a copy and a dart and
  $\infty$ elsewhere (`RData.levelLen`), the distance between two copies in the network of a level is their distance
  in $\hat G_\ell$ (`RData.levelNet_dist`).
- `lean/SsspFlow/GHatLevelSssp.lean`: distances of a level in $O(\log^c n \cdot D)$ rounds, assuming the Exact SSSP
  bound (`ExactSsspBound`). With offset $0$ at one source copy and $\infty$ elsewhere (`RData.levelOff`), the distance
  from the virtual source is the distance in $\hat G_\ell$ from the source copy (`RData.dsrcTop_levelOff`). One
  algorithm, fixed for $n$ and $D$, computes at every copy its distance from the source copy in
  $C \log^c n' \cdot (12D + 16)$ rounds on the network of the level, with $n' = 21 n^2$ (`RData.levelSssp`), and the
  nodes of the network compute the same distances in the same number of rounds, with messages of four times the width,
  if each node knows the edges and inputs at its own identifiers (`RData.levelSssp_sim`).
- `lean/SsspFlow/GHatLevelConn.lean`: the components of a level from one more shortest-path computation. If every
  token length is $0$ or at least $M$, every walk of $\hat G_\ell$ has length $0$ or at least $M$, and the walks of
  length $0$ are the walks along E_R edges and E_C edges of tokens of length $0$ (`RData.awt_zero_or`,
  `RData.arcDist_eq_zero_iff_rtg`); with token lengths $0$ these are the E_R and E_C edges (`RData.zr_zero`), with
  token lengths $M$ the E_R edges (`RData.zr_const`). With an offset below $M$ at every copy, distinct for distinct
  copies, the distance from the virtual source at a copy is the least offset of the copies joined to it by such walks
  (`RData.zlab_spec`), so two copies get the same value exactly when they are joined (`RData.zlab_eq_iff`). Assuming
  the Exact SSSP bound, the nodes compute these labels in $C \log^c n' \cdot (12D + 16)$ rounds, with messages of four
  times the width, if each node knows the edges and inputs at its own identifiers (`RData.levelConn_sim`). With
  `RData.erc_comp_iff` and `RData.er_comp_iff`, the labels identify the annuli and the paths of the pieces.
- `lean/SsspFlow/RunDepth.lean`: the depth of a run. The sides of an annulus with the range $[j, k]$ get the ranges
  $[j, i_1]$ and $[i_2, k]$ with $i_1 \le \lfloor (j+k)/2 \rfloor \le i_2$, so a run on $[j, k]$ has an annulus at depth
  $\ell + 1$ only if $2^\ell < k - j$ (`CutPath.Run.nodes_width`), and none below depth $\log_2 (k - j) + 1$
  (`CutPath.Run.nodes_eq_nil`).
- `lean/SsspFlow/TheoremDCost.lean`: the rounds of Theorem D in a cost model. A level makes a constant number of
  calls on the network of the level: shortest paths from a virtual source (`RData.levelSssp_sim`), labels of
  components (`RData.levelConn_sim`) and part-wise aggregations, assuming part-wise aggregation on planar networks in
  $\tilde O(D)$ rounds ([9, Cor. 4.6]), stated as the proposition `PartAggBox`, plus a constant number of rounds.
  With $\log n' \le 7 \log n$ (`logN_level`) and at most $4 \log n$ levels for a cut path of length $m \le n^2$
  (`log_levels`, `CutPath.Run.nodes_eq_nil`), all levels take $O(\log^{c+1} n \cdot D)$ rounds (`theoremD_cost`).
  This is a count of rounds over the levels, not one algorithm of the message model for the whole recursion.
- `lean/SsspFlow/GHatLevelLocal.lean`: the rotation lists of the network of a level, by names. At the name of a dart
  they hold the name of the copy at which it starts and the name of the reverse dart (`RData.levelNet_rotList_dart`),
  at the name of a copy the names of its darts in the order of Table R and the identifiers that hang at it
  (`RData.levelNet_rotList_copy`), and at an identifier that names nothing the star centre $(u, u, 0)$ of its node $u$
  (`RData.levelNet_rotList_pend`). A node that knows its own name and these lists at its own identifiers knows the edges
  at them (`Congest.view_of_lists`).
- `lean/SsspFlow/GHatTableRaw.lean`: the lists of Table R from local data. Every dart carries a record of five bits that
  its tail computes (`RData.dinfo`): incised, cut corner, mode, host bit, and whether its tail corner is cut in mode R.
  Read as names, the lists at the copies $D(c)$, $L(c)$, $R(c)$ and $X(c)$ of a corner $c = (w, u)$ are functions of the
  records of the darts at $w$, the records of the darts into $w$ and the successor of $u$ in the rotation list of $w$
  (`RData.dList_raw`, `RData.lList_raw`, `RData.rList_raw`, `RData.xList_raw`), and the list at the star centre of $w$
  is a rotation of the rotation list of $w$ (`RData.starList_raw`). So a node knows these lists after one round in
  which every node sends each neighbour the record of the dart to it.
- `lean/SsspFlow/GHatLevelRaw.lean`: the rotation lists of the network of a level from local data. The node $w$ computes
  the list at each identifier $(w, u, k)$ from its rotation list, the records of the darts at $w$ and the records of
  the darts into $w$ (`rawAt`): it decides which identifiers name a node (`RData.rawReal_iff`), reads the lists of
  Table R at its copies (`RData.rCopy_name`), finds the copy at which a dart starts (`RData.rTail_nameD`) and the name
  of the reverse dart (`RData.nameD_hrev`), and lists the identifiers that name nothing at its star centre
  (`RData.extras_inl`). These are the rotation lists of the network of a level at every identifier
  (`RData.levelNet_rotList_raw`).
- `lean/SsspFlow/GHatLevelLen.lean`: the inputs of the shortest paths of a level from local data. One round in which
  every node sends each neighbour a number of its own for it (`Algorithm.run_exchTo`) carries the record of a dart and
  the three values $\lambda$ of its tokens in $3b + 5$ bits (`DInfo.unpack_pack`, `DInfo.pack_lt`). From the rotation
  list of $w$, the records and the values $\lambda$ of the darts at $w$ and into $w$, the bound $M$ and the identifier
  of the source, the node $w$ computes the length of each dart and whether $\hat G_\ell$ keeps it
  (`RData.rawW_nameD`, `RData.rawW_rev`, `RData.rawKeep_nameD`), and so the input of each of its identifiers, with its
  neighbours, the lengths to and from them and its offset (`RData.levelNet_oracleIn_raw`).
- `lean/SsspFlow/GHatLevelSsspLocal.lean`: the distances of a level from local inputs. Every node starts with its
  name, its rotation list, the records and the values $\lambda$ of the darts at it, the bound $M$ and the identifier
  of the source copy (`RData.levelIn`). Assuming the Exact SSSP bound, one algorithm of the message model, fixed before
  the network, runs the exchange round and then the simulation of the shortest paths of the level, and after
  $C \log^c n' \cdot (12D + 16) + 1$ rounds holds at every copy its distance in $\hat G_\ell$ from the source copy,
  with messages of $4C\log^c n' + 3(K \log n' + 1) + 5$ bits for lengths up to $(n' + 2)^K$ and $n' = 21n^2$
  (`RData.levelSssp_local`).
- `lean/SsspFlow/GHatLevelConnLocal.lean`: the components of a level from the same local inputs. The host of a copy
  computes its start offset from the name of the copy (`RData.labOff_raw`). Assuming the Exact SSSP bound, one
  algorithm of the message model, fixed before the network, holds after $C \log^c n' \cdot (12D + 16) + 1$ rounds a
  label at every copy, and two copies have the same label exactly when they are joined by arcs of length 0
  (`RData.levelConn_local`).
- `lean/SsspFlow/GHatRuleM.lean`: Rule M as a local rule. A node holds a token at the end of its pair on its own side
  of the dart, and Rule M reads the end of the parent token on the same side of the same dart (`RData.ruleEnd`), which
  is a copy of the same node (`RData.owner_ruleEnd`). Tokens of one component of the token graph of a level are matched
  with copies of one component of $\hat G_{\ell-1}[E_R \cup E_C]$ (`RData.ruleM_comp`), so they read the same label of
  the level before (`RData.ruleM_lab`).
- `lean/SsspFlow/GHatLevelStep.lean`: one level as one algorithm. A node computes the inputs for constant token
  lengths from its own inputs of the level (`RData.levelIn_const`). Assuming the Exact SSSP bound, one algorithm of
  the message model, fixed before the network, starts from the local inputs of a level and after at most
  $C \log^c n' \cdot (12D + 16) + 3$ rounds holds at every copy its distance from the source copy, a label of its
  component of $\hat G_\ell[E_R \cup E_C]$ and a label of its component of $\hat G_\ell[E_R]$
  (`RData.levelStep_local`).
- `lean/SsspFlow/GHatLevelOff.lean`: the distances of a level from a virtual source joined to the copies by given
  offsets, as used for one source in every annulus at once. Each node knows the offsets of the identifiers it hosts.
  Assuming the Exact SSSP bound, one algorithm of the message model, fixed before the network, starts from the local
  inputs of a level and these offsets and after $C \log^c n' \cdot (12D + 16) + 1$ rounds holds at every copy the
  least offset plus distance in $\hat G_\ell$ (`RData.levelSsspOff_local`).
- `lean/SsspFlow/OracleChoice.lean`: one oracle of the Exact SSSP bound. One fixed choice of the algorithm of the
  bound and its output (`ExactSsspBound.alg`, `ExactSsspBound.out`, `ExactSsspBound.alg_spec`) is used by every
  algorithm built on the oracle, so two runs on the same network with the same inputs have the same outputs, parents
  included (`ExactSsspBound.oracleRun`).
- `lean/SsspFlow/OracleTree.lean`: the parent pointers of an exact shortest-path oracle. From a node of finite
  distance the parents lead to a root, whose offset plus the lengths along the chain is the distance of the node
  (`Net.ExactSpec.chain`), so the chain is a shortest walk from the virtual source. With length 0 on the arc from each
  node to its parent and offset 0 at one node `t`, one more run gives distance 0 exactly on the chain of `t`
  (`Net.ExactSpec.dsrcTop_mark`): the nodes of one shortest walk are marked.
- `lean/SsspFlow/OracleMark.lean`: marking with three calls on a planar network. The algorithm `markAlg` runs the
  oracle, then one round in which every node tells its parent, then the oracle again with length 0 on the arcs to the
  parents and offset 0 at the nodes whose flag is set. Assuming the Exact SSSP bound, after $2C\log^c n \cdot D + 1$
  rounds both runs meet the specification of the oracle, and the first run gives the outputs of the chosen oracle
  (`markAlg_spec`), and the second distance is 0 exactly on
  the parent chains of the flagged nodes (`Net.ExactSpec.dsrcTop_markB`).
- `lean/SsspFlow/OracleChainSum.lean`: sums along the parent chains of the oracle. With length $f(a)$ on the arc from
  a node $a$ to its parent and $\top$ elsewhere, a walk of finite length follows the parents (`Net.walk_markW`), so
  one more run from a set of targets gives at each node the least sum of $f$ along the parent steps from a target
  (`Net.ExactSpec.dsrcTop_markW`, with `Net.ExactSpec.walk_parW`).
- `lean/SsspFlow/OracleChainSeg.lean`: segments of the parent chains of the oracle. Along valid parent steps from a
  node, two nodes of the chain are joined by a walk down the chain whose edges are exactly the parent steps between
  them (`Walk.AllEdges`, `Walk.HasEdge`, `Walk.AllEdges.append`, `Walk.AllEdges.mono`) and whose length is the sum of
  their lengths (`Net.ExactSpec.chain_seg`); lists read off its edges are those of the parent steps, from the top
  down (`Walk.edgeFlat`).
- `lean/SsspFlow/OracleChainPos.lean`: positions on the parent chains of the oracle. The rank drops at every valid
  parent step (`Net.ExactSpec.rank_iter`), so a node has one position along the valid steps from a node
  (`Net.ExactSpec.parSteps_inj`). For targets whose valid chains do not meet, one more run with length $1$ on the
  arcs to the parents gives every node of a chain its number of steps from its target (`Net.ExactSpec.dsrcTop_pos`).
- `lean/SsspFlow/OracleChainCount.lean`: counting along the parent chains of the oracle. For targets whose valid
  chains do not meet, one more run with length $f(a)$ on the arc from each node $a$ to its parent gives every node of a
  chain the sum of $f$ over the nodes below it (`Net.ExactSpec.dsrcTop_sum`). For the indicator of a flag this sum is
  $0$ exactly when no node below is flagged (`Net.ExactSpec.dsrcTop_flag_eq_zero`), so the first flagged node of
  each chain knows that it is the first.
- `lean/SsspFlow/OracleChainDown.lean`: runs down the parent chains of the oracle. With length $g(a)$ on the arc from
  each node $a$ to its children, a walk of finite length goes down the chains (`Net.walk_downW`), and the distance
  from a set of sources is the least sum of $g$ over the nodes above a node up to a source (`Net.ExactSpec.dsrcTop_downW`,
  `Net.ExactSpec.dsrcTop_down_sum`). After a counting run for a flag $F_0$, the first node of a chain flagged by $F_0$
  knows that it is the first (`Net.ExactSpec.first_iff`), and a run down from these nodes lets the last node below it
  flagged by a second flag $F_1$ know that it is the last (`Net.ExactSpec.down_none_iff`, `Net.ExactSpec.last_iff`).
- `lean/SsspFlow/GHatChainSelf.lean`: the ends of the step on a parent chain know themselves. A node of the network
  of a level is flagged for $\sigma$ when its copy holds a token whose piece lies at a copy $p_t^\sigma$
  (`RData.nodeFlag`). For targets whose valid chains do not meet, a counting run up the chains for the flag $0$ and a
  run down from the marked nodes for the flag $1$ mark exactly the two nodes that bound the step of
  `RData.chain_step_flags` (`RData.chain_step_self`).
- `lean/SsspFlow/OracleChainAlg.lean`: the two runs along the parent chains in the message model. Each node has three
  flags as input: target, $f_0$ and $f_1$. The algorithm `chainAlg` runs the oracle, then one round in which each node
  tells every neighbour whether it is its child, with its two flags in the same message of 3 bits, then the counting
  run up the chains for $f_0$ and the run down the chains for $f_1$ from the nodes flagged by $f_0$ with count $0$
  (`countIn_eq`, `downIn_eq`). Assuming the Exact SSSP bound, after $3 C \log^c n \cdot D + 1$ rounds the outputs of
  the three runs meet the specification of the oracle, and the first run gives the outputs of the chosen oracle
  (`chainAlg_spec`).
- `lean/SsspFlow/GHatLevelChainRuns.lean`: the two runs along the chains of a level from local inputs. Assuming the
  Exact SSSP bound, one algorithm of the message model, fixed before the network, starts from the inputs `levelIn`
  and, at each node, the offsets and the three flags of the identifiers it hosts. After
  $T \le 3 C \log^c n' \cdot (12 D + 16) + 2$ rounds its outputs at the identifiers meet the specification of the
  oracle for the three runs of `chainAlg` on the network of the level, the first run with the outputs of the chosen
  oracle (`RData.levelChain_local`).
- `lean/SsspFlow/GHatChainOut.lean`: the ends of the step read from the outputs of the runs. With the target flag and
  the flags of `RData.nodeFlag` as the input bits, a node of the chain of a target has flag $0$ and count $0$ exactly when
  it is the first node flagged for $0$, and a node up to it has flag $1$ and distance $0$ in the run down the chains
  exactly when it is the last such node flagged for $1$; the darts between them are those of a step
  (`RData.chain_step_out`).
- `lean/SsspFlow/GHatChainTargets.lean`: the chains of the targets of a level do not meet. Every node of the chain of a
  target of distance below $M$ has its copy in the component of $\hat G_\ell[E_R \cup E_C]$ of the target, so targets in
  different components have chains that do not meet (`RData.chains_eq_of_meet`). For the targets of a list of annuli
  of a level of a run, one per annulus with $\lambda_t < M$, this is the condition on the targets of
  `RData.chain_step_out` (`RData.tgtFlag_chains`, from `RData.tgt_dist_le` and `RData.tgt_same`).
- `lean/SsspFlow/OracleChainStep.lean`: the nodes between the two ends, read locally. For targets whose valid chains do
  not meet, a node has count $0$ for $F_0$, is not flagged by $F_0$, and has distance $0$ in the run down the chains
  exactly when it lies $l$ valid steps above a target, below the first node $i_a$ flagged by $F_0$, with no node
  $l + 1, \dots, i_a$ flagged by $F_1$ (`Net.ExactSpec.step_iff`). So each node decides from its own outputs whether
  the arc to its parent belongs to the step.
- `lean/SsspFlow/GHatChainStepLocal.lean`: the darts of the step, decided at the nodes. Under the conditions of
  `RData.chain_step_out`, there is a step whose darts are exactly the darts of the tokens of the arcs from the nodes of
  the chain of the target to their parents, for the nodes with count $0$, not flagged for $0$, and with distance $0$ in
  the run down the chains, in the order of the chain (`RData.chain_step_local`).
- `lean/SsspFlow/GHatChainIdx.lean`: the indices of the cut path on the darts of a chain. The nodes of a walk are the
  tails of its edges, then its end (`Walk.support_eq_edgeFlat`). When the chain of a target at the piece at
  $\kappa_1(t)$ takes $k$ valid parent steps to a root at the piece at $\kappa_0(t)$, with sum of lengths below $M$
  and at most $\lambda_t$, the darts of its parent steps from the root down form a shortest walk of the annulus whose
  indices on the cut path are read at the copies of the nodes of the chain (`RData.chain_darts_idx`). Every target of
  an annulus has such a chain (`RData.chain_data`), so the least and the greatest index $i_1$, $i_2$ that the runs
  compute are those of this walk (`RData.chain_least_greatest`).
- `lean/SsspFlow/GHatLevelDarts.lean`: the darts of a walk of a level, in order. A kept rim dart of the repaired graph
  is an E_C arc between the copies of its token and of the partner (`RData.att_rimTok`), and each middle edge of the
  network of a level carries the token of its E_C arc (`RData.edgeTok_dart`, `RData.edgeTok_inl_left`,
  `RData.edgeTok_inl_right`). So a walk of the network of a level below $M$ between copies on E_R edges gives, edge
  by edge, the darts of the split of the doubled dual at its tokens, which form a walk of the split between the
  pieces of its ends with the sum of costs as length, through the pieces of the copies of its nodes
  (`RData.levelDarts_walk`). For such a walk between the pieces at
  $\kappa_0(t)$ and $\kappa_1(t)$ of length at most $\lambda_t$, these darts form a shortest walk of the annulus
  (`RData.level_shortest_darts`).
- `lean/SsspFlow/GHatLevelSplitStep.lean`: the step from a split of a walk of a level. The darts of a joined walk are
  the darts of its parts (`RData.levelDarts_append`). For positive costs, a walk of the network of a level between
  the pieces at $\kappa_0(t)$ and $\kappa_1(t)$, below $M$ and at most $\lambda_t$, split at two nodes whose copies lie
  at a copy $p_x^0$ and a copy $p_y^1$, with no dart after the first node ending at a copy $p_r^0$ and no dart between
  the nodes starting at a copy $p_r^1$, has the darts of a step between the two nodes (`RData.level_step_of_split`).
- `lean/SsspFlow/GHatChainStep.lean`: the step on the parent chain of a target. A dart of a walk of a level is the
  dart of the token of one of its edges (`RData.levelDarts_sub`, `RData.levelDarts_of_hasEdge`). Let the chain of a
  target copy at the piece at $\kappa_1(t)$ reach a copy at the piece at $\kappa_0(t)$ with sum of lengths below $M$
  and at most $\lambda_t$, and let the copies of two of its nodes hold tokens at a copy $p_x^0$ (upper node) and a copy
  $p_y^1$ (lower node). If no dart of a chain edge below the upper node ends at a copy $p_r^0$ and no dart of a chain
  edge between the nodes starts at a copy $p_r^1$, the darts of the tokens of the chain edges between the two nodes
  are exactly the darts of a step (`RData.chain_step`), in the order of the chain from the upper node down: the darts
  of a walk are read off its edges (`RData.levelDarts_eq_edgeFlat`), and those of the parent steps of a chain split at
  any node (`RData.chainDarts`, `RData.chainDarts_add`).
- `lean/SsspFlow/GHatChainFlags.lean`: the step on a parent chain from flags at the nodes. A piece lies at a copy
  $p_t^\sigma$ when a dart at its vertex lies, in the cut, at the vertex of a corner $p_t^\sigma$ (`RData.CopyPiece`,
  the $\sigma$ part of `RData.cutIdx`). The tail of the dart of a token lies at a copy $p_t^\sigma$ exactly when its
  piece does, and its head exactly when the piece of the partner does (`RData.atCopy_tokDart_iff`,
  `RData.atCopy_head_tokDart_iff`); a token edge of finite length joins the copy of its token to the copy of the
  partner (`RData.hdTok_ends`, `RData.edgeTok_ends`). Flag a node of the chain of a target when the piece of its copy
  lies at a copy $p_t^\sigma$ (`RData.chainFlag`). The darts of the chain edges between the first node flagged for
  $0$ going up from the target and the last node below it flagged for $1$ are exactly the darts of a step
  (`RData.chain_step_flags`).
- `lean/SsspFlow/GHatLevelMark.lean`: the marking on the network of a level from local inputs. Each node knows the
  offsets and flags of the identifiers it hosts. Assuming the Exact SSSP bound, one algorithm of the message model,
  fixed before the network, runs `markAlg` on the network of the level within $2C\log^c n' \cdot (12D + 16) + 2$
  rounds, and its outputs at the identifiers meet the specification of the oracle for both runs, the first run with
  the outputs of the chosen oracle (`RData.levelMark_local`).
- `lean/SsspFlow/GHatLevelMin.lean`: least offsets in the components of a level. For token lengths 0 or at least
  $M$, the least offset plus distance, capped at $M$, is the least offset of the copies joined by zero arcs, capped
  at $M$ (`RData.zmin_cap`). Assuming the Exact SSSP bound, one algorithm of the message model, fixed before the
  network, computes at every copy the least offset of its component of $\hat G_\ell[E_R \cup E_C]$, capped at $M$,
  in $C \log^c n' \cdot (12D + 16) + 1$ rounds (`RData.levelMin_local`). With the index on the cut path as offset at
  the marked copies, this gives the least index on the marked walk of each annulus, and with the index subtracted
  from a bound, the greatest.
- `lean/SsspFlow/GHatLevelWalk.lean`: walks of the network of a level are walks of $\hat G_\ell$. An edge of finite
  length stays at one copy with length 0 or is an arc of $\hat G_\ell$ of the same length (`RData.levelStep_cases`),
  so a walk of finite length gives a walk of $\hat G_\ell$ between the copies of its ends, of the same length, through
  copies of its nodes only (`RData.walk_project`).
- `lean/SsspFlow/GHatLevelSplit.lean`: walks of a level as walks of the split dual. The natural length of a walk of
  $\hat G_\ell$ is its real weight (`RData.awt_eq_wt`). For token lengths that are the costs of their darts, equal on
  both darts of an edge, a walk of the network of a level between copies on E_R edges, shorter than $M$, gives a
  walk of the split between their pieces whose sum of costs is its length (`RData.level_split_walk`).
- `lean/SsspFlow/GHatLevelShortest.lean`: short walks of a level are shortest walks of the annulus. Let the
  corners of the data hold those of a live annulus, the others out of its reach. A walk of the split between the
  pieces at $\kappa_0(t)$ and $\kappa_1(t)$ of cost at most $\lambda_t$ is a shortest walk of the annulus
  (`RData.shortest_live`). So a walk of the network of a level between copies on E_R edges of these pieces, of
  length below $M$ and at most $\lambda_t$, gives a shortest walk of the annulus of the same length
  (`RData.level_shortest`).
- `lean/SsspFlow/GHatSupport.lean`: the transferred walks visit the same places. The walk of $\hat G_\ell$ from a
  walk of the network of a level visits exactly the copies of its nodes (`RData.walk_project_supp`), the walk of the
  token graph from a walk of $\hat G_\ell$ below $M$ visits exactly the pieces of its copies (`RData.project_supp`),
  and the walk of the split from a walk of the token graph visits exactly the vertices of its pieces
  (`RData.split_walk_visits`).
- `lean/SsspFlow/GHatLevelIdx.lean`: the indices of the cut path on a short walk of a level. Darts at one vertex
  of the split lie at one vertex of the cut along the path (`RData.cut_tail_of_split`). Under the conditions of
  `RData.level_shortest`, the shortest walk of the annulus has as its indices on the cut path exactly the indices
  $r$ of the corners $p_r^\sigma$ that lie, in the cut, at the vertex of the piece of the copy of a node of the
  walk of the level (`RData.level_shortest_idx`).
- `lean/SsspFlow/OracleWalk.lean`: the parent chain as a walk. Past a root the chain stays at the root
  (`Net.parOf_iterate_root`). From a node of finite distance in an output of the oracle, the parent chain read
  backwards is a walk from a root to the node; the offset of the root plus its length is the distance of the node,
  and its nodes are exactly the nodes of the chain (`Net.ExactSpec.chain_walk`).
- `lean/SsspFlow/GHatLevelChain.lean`: the parent chain of a target as a shortest walk of the annulus. For an output
  of the oracle on the network of a level whose sources have offset $0$ and lie at the piece at $\kappa_0(t)$ or at
  distance at least $M$ from a target copy at the piece at $\kappa_1(t)$, with distance of the target below $M$
  and at most $\lambda_t$, there is a shortest walk of the annulus of that length whose indices on the cut path
  are read at the copies of the nodes of the parent chain of the target (`RData.level_chain_idx`).
- `lean/SsspFlow/GHatLevelMinIdx.lean`: the least index of the cut path on the walk of an annulus. A walk of
  $\hat G_\ell$ of length below $M$ runs in one component of $\hat G_\ell[E_R \cup E_C]$ (`RData.erc_of_walk`,
  `RData.erc_symm`), so the copies of the parent chain of a target of distance below $M$ lie in the component of
  the target (`RData.chain_erc`). Let a copy be flagged when a node of the parent chain of a target has it as its
  copy, and let it carry the least value $f(r)$ over the indices $r$ of the cut path at the vertex of its piece
  (`RData.cutIdx`). When each target is the only target of its component, the least such value over the flagged
  copies of the component of a target is the least value of $f$ over the indices on the cut path of the shortest
  walk of the annulus from its chain (`RData.level_min_idx`). With $f(r) = r$ and $f(r) = m - r$ this gives the
  least index $i_1$ and the greatest index $i_2$ of one shortest walk (`RData.level_least_greatest`, with
  `Nat.iInf_isLeast` and `Nat.iInf_sub_isGreatest`).
- `lean/SsspFlow/GHatLevelI12.lean`: the least and the greatest index of a level as one algorithm. Assuming the
  Exact SSSP bound, one algorithm of the message model, fixed before the network, runs the marking algorithm of a
  level and then two runs of least offsets with token lengths $0$, with offsets the values `ix` and `jx` at the
  identifiers that the marking run marked. After at most $2C\log^c n' \cdot (12D+16) + 4$ rounds its first outputs
  are those of the chosen oracle and meet its specification, and every copy holds, capped at $M$, the least `ix` and the least `jx` over
  the marked copies of its component of $\hat G_\ell[E_R \cup E_C]$ (`RData.levelI12_local`). The values `ix`,
  `jx`, the offsets and the targets are inputs at the identifiers of each node.
- `lean/SsspFlow/GHatChainCopy.lean`: copies on the parent chains of a level. An edge of finite length joins two real
  nodes (`RData.levelLen_real`), and at a dart node it leads to the copy node of its tail or to the node of its
  reverse dart (`RData.dart_nbr_in`, `RData.dart_nbr_out`). Since the ranks fall along a parent chain, the copy of a
  node of the chain of a copy is the copy of a copy node of that chain (`RData.chain_copy_node`), so a copy is the
  copy of a node of the chain of a target exactly when its own node lies on that chain (`RData.marked_copy_iff`).
- `lean/SsspFlow/GHatLevelI12Spec.lean`: the least and the greatest index of a level, computed. The least values over
  the copies whose identifiers lie on the chain of a target are, capped at $M$, the least index $i_1$ and $m - i_2$
  for the greatest index $i_2$ on the cut path of one shortest walk of the annulus (`RData.level_i12_of_marked`, with
  `ENat.toENNReal_iInf`). So, assuming the Exact SSSP bound, the algorithm of `RData.levelI12_local` holds these two
  values, capped at $M$, at the copy of the target after at most $2C\log^c n' \cdot (12D+16) + 4$ rounds
  (`RData.levelI12_run`), when `ix` and `jx` at each copy are the least index and the least $m - r$ over the indices
  $r$ at its piece.
- `lean/SsspFlow/AnnuliSep.lean`: the annuli of a level are different components. Two annuli of one level of a run
  whose components, in the splits at their own corners, share a corner are the same annulus (`CutPath.Run.sep`).
- `lean/SsspFlow/GHatLevelRoots.lean`: sources and targets of the annuli of a level. Every annulus with an index $t$
  gets as source and target the copies at the first ends of the tokens at $\kappa_0(t)$ and $\kappa_1(t)$
  (`RData.endV`). Copies of different annuli that are joined by E_R and E_C edges do not exist
  (`RData.annulus_eq`), copies that are not joined lie at distance at least $M$ (`RData.le_arcDist_of_not_erc`),
  and a distance of $\hat G_\ell$ is the length of a walk (`RData.exists_awt_of_gdist`), so the distance at a target
  is at most $\lambda_t$ when $\lambda_t < M$. So the conditions of `RData.level_i12_of_marked` hold for all annuli
  of a level at once (`RData.level_roots_cond`, `RData.level_i12_roots`).
- `lean/SsspFlow/GHatChainVisits.lean`: a walk of an annulus from `κ0(t)` visits a corner exactly when, in the split at the incisions of the level, the corner lies at `κ0(t)` or at the head of one of its darts; on the chain of a target this is read at the copies of its nodes.
- `lean/SsspFlow/GHatChainRun.lean`: the least and the greatest index of all annuli of a level, on the chains.
- `lean/SsspFlow/GHatLevelNode.lean`: for every annulus of a level, the shortest walk at its middle index, the least and the greatest index of the cut path on it, and a step whose darts form a segment of the walk, all from one output of the oracle and the runs along the chains, whose chain takes valid parent steps to a root.
- `lean/SsspFlow/GHatLevelNodeRun.lean`: one algorithm of the message model that computes these data for all annuli of a level from local inputs, in at most `10 + 9 C log^c n (12 D + 16)` rounds: the least and the greatest index of the cut path, followed by three runs along the chains with the same chosen oracle. With local flags of the corners of the two sides, the root of each chain also learns whether the walk visits a corner of the side of `κ0(x_a)` or of `κ0(x_b)`. The outputs of the two runs along the chains are exact for their lengths and offsets.
- `lean/SsspFlow/SideCorners.lean`: the corners of the two sides of an annulus lie on its boundary, and a walk of an annulus of a level of a run visits no corner of a side of another annulus of the same level.
- `lean/SsspFlow/GHatChainCorners.lean`: local flags of the nodes for chosen corners of the sides; on the chain of a target they detect exactly the corners of its annulus, and after a counting run the root of the chain knows whether a node of the chain is flagged.
- `lean/SsspFlow/GHatBroadcast.lean`: one algorithm of the message model, a run of the oracle with token lengths `0`, that gives every copy the offset of the only source in its component of E_R and E_C edges.
- `lean/SsspFlow/GHatLevelNext.lean`: the input of a node for the next level, from its input for the current level and one bit per neighbour for the new incised darts; the cut corners, modes and hosts stay, and the token lengths follow from the costs of the darts.
- `lean/SsspFlow/GHatStepBit.lean`: the test that decides the darts of a step is a bit of a single copy, read from its own outputs and the arc to its parent; every copy with this bit lies on the chain of a target, and its dart ends at the host of the copy and at the neighbour in its name. The bit depends only on the distances of the two runs along the chains, not on the chosen outputs.
- `lean/SsspFlow/RunGraft.lean`: a run changed at one depth, with every subrun there replaced by a run on the same annulus and range; the annuli and incisions above stay, and those below come from the new subruns.
- `lean/SsspFlow/RunPick.lean`: the node of a run with a given shortest walk, indices and step, and the runs of the levels: grafting such nodes at each depth, with data chosen by a rule that may depend on the run so far, gives a run in which every node at depth $\ell$ has data that satisfy the rule of level $\ell$.
- `lean/SsspFlow/RunLevel.lean`: the annuli at one depth of a run are different, so the annuli of a level that are not leaves, each with the middle index of its range, form a list in which each annulus has one index.
- `lean/SsspFlow/GHatLevelPick.lean`: the rule of a level, read from the chosen output of the oracle on the network of the level: the walk is the list of darts of the chain of the target to its root, and the step is given by the copies on the chain whose step bit, read from distances, is set. Every annulus of the level that is not a leaf has a shortest walk, its two indices and a step that satisfy this rule.
- `lean/SsspFlow/GHatPieceMin.lean`: the indices of the cut path at the piece of a copy are those of the corners at the vertex of the piece, and these are the corners of the tokens that end at the copies joined to it by E_R edges. With all token lengths `M`, only the E_R arcs have length `0`, so one algorithm of the message model holds at every copy the least offset over its piece, capped at `M`; values that are `⊤` or below `M` are recovered from the cap.
- `lean/SsspFlow/GHatPieceLocal.lean`: the value of a copy, the least value of a function of the corners over the corners of the tokens that end there, from the data of its host: the token darts in the rotation list of the copy, their names, the records of the darts at the host and into it, and the values at the corners of both darts of its edges.
- `lean/SsspFlow/GHatPieceRun.lean`: one algorithm of the message model that starts from the inputs of a level and, at each node, the values of a function of the corners at the corners of both darts of its edges, and holds at every copy on E_R edges the least value over the corners at its piece, capped at `M`. With the indices of the cut path at the corners this gives the least and the greatest index at each piece, and with the flags of the corners `p_t^σ` it gives the flags of the nodes.
- `lean/SsspFlow/RunKappa.lean`: every annulus of a run lies in the ranges of the annuli above it, and inside its ranges its corners `κ0(t)` and `κ1(t)` are those of the top annulus, since the two sides of a step change `κ0` and `κ1` only at their new ends. So the corners at the middle index of every annulus that is not a leaf are corners of the top annulus.
- `lean/SsspFlow/GHatRegion.lean`: walks from the corners of an annulus of a level in the cut along its own corners are walks in the cut along all the corners of the level, so the copies at the corners of the component of an annulus are joined by E_R and E_C edges; in particular the copies at the corners of the top annulus inside its ranges are joined to its target.
- `lean/SsspFlow/GHatLevelBcast.lean`: the component of the E_R and E_C edges of a copy at a corner of the top annulus inside an annulus of a level holds the source and the target of that annulus and no other source or target, so one run of the message model (`levelBcast_annulus`) gives each such copy a value chosen at the source, or at the target, of its annulus. A copy holds a value below the bound only as the value of the annulus of its component (`bcast_guard`).
- `lean/SsspFlow/RunKids.lean`: a node with a walk at the middle index of `[j, k]` and least and greatest index `i1`, `i2` of the cut path on it calls its sides on `[j, i1]` and `[i2, k]` unless the walk visits a corner of that side or the range is empty, so the ranges at the next depth of the runs of the levels are given by the walks of the level above (`Run.seq_kids`).
- `lean/SsspFlow/GHatLevelRoot.lean`: valid parent steps keep distances finite, the number of parent steps to a root is unique, and the root of the chain of a target is the source of its annulus (`root_eq_src`).
- `lean/SsspFlow/GHatLevelKids.lean`: a test on numbers, `kidMid`, decides whether an index is the middle of a range below a node with given range, indices and overlap bits; in the runs of the levels, the middle indices of the annuli of level `ℓ + 1` are those that pass the test for an annulus of level `ℓ` with the walk of the chain of its target (`mids_succ`). Such a middle lies strictly inside the ranges of its annulus of level `ℓ`, and the middles of level `ℓ + 1` are read at the corners of the top annulus from two values of the annuli of level `ℓ` (`next_mid_iff`).
- `lean/SsspFlow/GHatCornerLocal.lean`: the copy at the first end of the token at a corner `(d, b)` is hosted at the head of `d` (`hostOf_endV`). From the values of a function at the corners of the darts into it, the host of a copy computes the least value over the corners whose token starts at the copy (`locCopy_eq0`); for values `0` and `⊤` this gives the sources and the targets of a list of annuli from flags at their source and target corners (`onCopies_endFlag`).
- `lean/SsspFlow/RunCornerKids.lean`: the step of a node starts at the path vertex at the tail of its first dart and ends at the one at the head of its last dart (`Step.tail_first`, `Step.tail_last`), so two steps with the same darts have the same ends. The side of `κ1(y)` of the cut along a step keeps the corners of the side of `κ0(x_a)` and gets `κ1(y)` and the tail corners of the darts of the step as the corners of its other side; the side of `κ0(x)` keeps the corners of the side of `κ0(x_b)` and gets `κ0(x)` and the head corners of the darts (`lo_cornerA`, `lo_cornerB`, `hi_cornerA`, `hi_cornerB`). Below a picked node, a corner is a corner of a side of a subrun with a range of length at least `2` exactly when it passes a test on the range, the two indices, the two overlap bits and two bits of the corner (`kidA`, `kidB`, `pickF_corners`).
- `lean/SsspFlow/GHatLevelCorners.lean`: in the runs of the levels, a corner is a corner of a side of an annulus of the list of level `ℓ + 1` exactly when it passes that test for an annulus of level `ℓ` with the data of its node, which are unique (`cornerA_succ`, `cornerB_succ`, `lv_unique`).
- `lean/SsspFlow/GHatCornerNext.lean`: the corners of the sides of the annuli of a run lie in the component of the run (`Run.boundary_gcomp`), so a corner of a side of an annulus of level `ℓ + 1` lies in the component of its annulus of level `ℓ`, and a corner in that component is a corner of no other annulus of level `ℓ` (`corner_of_region`). A corner decides whether it is a corner of a side at level `ℓ + 1` from two values at its copy, which carry the range, the indices and the overlap bits of the annulus of its component, and from two bits of its own (`next_cornerA_iff`, `next_cornerB_iff`). The bit of a new corner is needed only when the child on the other side exists.
- `lean/SsspFlow/GHatStepCorners.lean`: only the first dart of a step starts and only the last dart ends at a vertex of the cut path (`Step.first_of_cut`, `Step.last_of_cut`), and in the component of an annulus of a level the vertices of the cut along the corners of the level are those of the cut along the corners of the annulus (`Run.fconnect_level_iff`, `Run.mem_of_level`). So the new corners of the side of `κ0(x_a)` of the step of an annulus with a child on the other side are the digon corners at the heads of the darts of the steps of the level whose bit is set, and the corner of the level at the vertex where a dart of a step starts on the cut path; for the side of `κ0(x_b)` the digon corners at the tails and the corner where a dart ends on the cut path (`lvNewA_iff`, `lvNewB_iff`).
- `lean/SsspFlow/GHatLevelRegion.lean`: a corner whose copy is joined by E_R and E_C edges to the source or the target of an annulus of the list of a level lies in its component (`region_of_erc`), so one broadcast run gives the copy at every corner of the component of an annulus its value, and a copy at a corner holds a value below the cap only as the value of the annulus of its component (`levelBcast_region`).
- `lean/SsspFlow/GHatLevelState.lean`: the corners of the next level are those of the level and the digon corners of the darts of the steps of the level (`lv_steps_succ`), and the range of an annulus of the next level is read at its middle from the range, the indices and the overlap bits of its annulus of the level (`kidRange`, `next_range`). The range and the two indices travel as one number by the pairing function, with a polynomial bound (`encT`, `decT_encT`, `encT_lt`), and so do the two bits (`encS`, `decS_encS`, `encS_lt`).
- `lean/SsspFlow/GHatLevelCState.lean`: the state of a corner at a level (`lvCSt`): whether it is a corner of the level, of a side of an annulus of the list, or the source or target corner of an annulus of the list, and the range there. The sources and targets of the list are the corners of the top annulus at the middles (`qEnd_eq`). The state of the next level at a corner is computed from its state, the two broadcast values at its copy and the bits of the darts of the steps (`lv_mid_succ`, `lvCSt_succ`). These bits are read from the same two values (`gateOfA`, `gateOfB`, `gateA_spec`, `gateB_spec`), and so is the range of each annulus of the next level at the corner of its middle (`lvRng`, `lvRng_succ`).
- `lean/SsspFlow/MinFlood.lean`: every node tells its neighbours its number and keeps the least number it hears; after `D` rounds on a network of diameter at most `D`, every node holds the least number of the network (`minFlood`, `run_minFlood`).
- `lean/SsspFlow/GHatLevelU0.lean`: the host of the copy at the first end of the token of a fixed corner recognizes its identifier from local values (`flag0`, `onCopies_flag0`), and the flood of the least number gives this identifier to every node in `D` rounds (`seedOf`, `run_u0`). So the copy named in the inputs of a level is known to all nodes.
- `lean/SsspFlow/GHatLevelU0Run.lean`: as one algorithm of the message model, one round of exchange gives every node the records of the darts into it, each node tests the identifiers it hosts (`u0Test`, `u0Test_eq`), and the flood gives every node the identifier of the copy of the fixed corner after `1 + D` rounds (`levelU0_local`). The records do not depend on the copy named in the inputs.
- `lean/SsspFlow/GHatPieceAll.lean`: the run on the pieces holds at every copy, also at a copy at which no token ends, the capped least value over the copies joined to it by E_R edges (`levelPieceVal_all`), and at a copy at which no token ends this value is `⊤` (`erMin_noEnd`).
- `lean/SsspFlow/GHatLevelMasks.lean`: the host of an identifier decides from its own data whether it names a copy (`isCopyL`, `isCopy_iff`) and which copy belongs to it (`cpIdL`, `cpId_spec`). So the least index of the cut path at the piece of each copy, `⊤` at every other identifier, is read from the run on the pieces (`ixOf`, `ixOf_spec`), and so is every flag of a node that is set when a corner at the piece of its copy has a property (`pieceFlag_iff`).
- `lean/SsspFlow/GHatLevelFlags.lean`: the offsets of the sources and the flags of the targets of a list of annuli follow at the host of an identifier from the values `0` at their corners (`locTest_eq`, `srcOff_eq`, `tgtFlag_eq`), and the flags of the nodes and of the corners of the sides from the runs on the pieces (`nodeFlag_iff`, `cornerFlag_iff`).
- `lean/SsspFlow/GHatLevelPrep.lean`: one algorithm of the message model runs the run on the pieces six times and then one round of exchange, and gives every node, at the identifiers it hosts, all inputs of the run of the nodes of a level: the two indices of the cut path at the piece of each copy, the offsets of the sources and the flags of the targets, of the nodes and of the corners of the sides (`levelPrep_local`, with `cpId_host` and `iterData_prep`).
- `lean/SsspFlow/GHatLevelNodeLocal.lean`: the algorithm of `GHatLevelPrep` followed by the run of the nodes of a level is one algorithm of the message model, whose inputs are the input of the level and the values at the corners of the darts at each node. It gives, for every annulus of the list of the level, the shortest walk, its two indices on the cut path, the step and the bits of the sides, in at most `23 + 15 C log^c n' (12 D + 16)` rounds; it also gives the offsets of the sources and the flags of the targets, nodes and sides at the host of each identifier (`levelNode_local`).
- `lean/SsspFlow/GHatCornerId.lean`: the identifier of the copy of a corner is computed at the head of its dart from the rotation list and the records of the darts out of the head (`cornerName`, `cornerName_eq`).
- `lean/SsspFlow/GHatLevelPay.lean`: a value of each annulus of a level put at its source or target corner is `endVal` at the identifier of that copy (`onCopies_endPay`), and a local map of these values that keeps `⊤` is again `endVal` (`endVal_map`).
- `lean/SsspFlow/GHatLevelPayRun.lean`: after the run of the nodes of a level, one exchange and two broadcast runs form one algorithm. Each target puts its range, read from the values at the corners into its host, and the least and greatest index of its walk into one number, each source puts the two bits of the sides into another, and every corner in the region of an annulus gets both numbers at the identifier of its copy. A number below the bound at a corner is that of the annulus of its region (`levelPay_local`).
- `lean/SsspFlow/GHatStepDart.lean`: the head of an arc of the network of a level decides from its identifier, the identifier of the tail and its rotation list whether the arc carries a token, and reads the corner of the dart of the token from the record of the dart (`stepCornerL_eq`).
- `lean/SsspFlow/GHatStepSet.lean`: the darts of the steps of all annuli of a level are the darts of the tokens on the arcs from the copies with the step bit to their parents, and the host of such a copy is an end of the dart (`lvStepDart_iff`, `lvStepDart_local`).
- `lean/SsspFlow/GHatStepLocal.lean`: a dart is a dart of a step of the level exactly when the test of the copies hosted at its tail or at its head holds for its corner (`lvStepDart_loc`).
- `lean/SsspFlow/GHatLevelTgt.lean`: the subrun of a level is fixed by its annulus, and at each corner the least code of the range of an annulus of the list whose target corner it is. The inputs of the run of a level follow from the states of the corners, and the codes of the next level from the values of the broadcast runs and the indices of the top annulus at the corner (`rngA_sub`, `lvG6_eq`, `lvV8_succ`).
- `lean/SsspFlow/GHatLevelTests.lean`: one exchange of six bits over every edge and two runs on the pieces form one algorithm. The head of each dart gets, for both corners of the dart, the parts of the tests of the new corners of the two sides, whether its piece holds a corner of a dart of a step at the cut path or the reverse of such a corner, and whether the corner is a digon corner of a dart of a step. The tail gets whether the dart is a new incised dart (`levelTests_local`).
- `lean/SsspFlow/GHatLevelUpd.lean`: the update of the state and the code of a corner from the bits of the tests of the level, the values of the run of the level and the indices of the top annulus at the corner gives the state and the code of the corner at the next level (`cstNext`, `lvCSt_next`).
- `lean/SsspFlow/GHatLevelPT.lean`: the run of a level and the tests of its new corners form one algorithm. From its stored state of the level, every node gets at the corners of the darts into it the values of the run and the bits of the tests in the form of the update, and at the darts from it the bits of the darts of the steps (`levelPT_local`, with `lvPay_bridge`, `stepLoc_congr`, `flag_cut`).
- `lean/SsspFlow/GHatLevelAdvance.lean`: one level as one algorithm. After the run and the tests, every node updates the corners of the darts into it and its input of the level, and one exchange sends the new states and codes of the corners to the tails of the darts, so every node holds its stored state of the next level (`levelAdvance_local`, with `lv_inc_succ`, `lv_cut_succ`, `lvV8_lt`, `cstDec_code`).
- `lean/SsspFlow/GHatLevelIter.lean`: all levels of the recursion as one algorithm. The algorithm of one level, repeated, takes the stored state of level 0 to the stored state of every level `ℓ` after `ℓ` repetitions (`levelIter_local`, with the invariant `LvInv`).
- `lean/SsspFlow/RunComp.lean`: which indices the recursion evaluates. Every value of a run is at an end of its range or at an index of some subrun: its middle index, `i1` or `i2` strictly inside the range, or the overlap of a side (`Run.vals_cover`). These indices lie strictly inside the range, where the corners of a subrun are those of the top annulus (`Run.loc_corners`), and grafting keeps them (`Run.lkey_subs_graft`).
- `lean/SsspFlow/GHatValLow.lean`: for a list of annuli of a level with one index each, the distance of an output of the oracle at the target of each annulus is `λ_t` (`tgt_dist_eq`).
- `lean/SsspFlow/GHatValRun.lean`: one run of the oracle from local source and target flags, after which every node holds the least `λ_t` over the targets it hosts (`levelQRun_local`).
- `lean/SsspFlow/GHatValSel.lean`: the lists of annuli selected by a rule from the values of the annulus, with their local characterization at the corners (`selQ_corner_iff`) and the conditions for a run of the oracle (`selQ_range`, `selQ_uniq`).
- `lean/SsspFlow/GHatValLevel.lean`: the lengths of the cut at one level as one algorithm. After the tests, three runs of the oracle for the middle index, `i1` and `i2` give every node the least `λ_t` over the targets it hosts (`levelVals_local`).
- `lean/SsspFlow/GHatFaceData.lean`: the data of a level with no incised dart and no cut corner. Their pieces are the faces: two corners lie at one piece exactly when their darts lie at one vertex of the dual (`faceData_pieceAt_iff`).
- `lean/SsspFlow/GHatFacePair.lean`: the least value over a face as one algorithm. The inputs of the data with no incision are computed at each node from the inputs of any level (`toFace_levelIn`). One round of exchange and the run on their pieces give the head of every dart the least value over the corners at the face of each of its corners, capped at `M` (`facePair_local`).
- `lean/SsspFlow/OverlapSum.lean`: the lengths of an overlap through any visited corner. A shortest walk of a live annulus at index `i` that visits a corner `c` of the side of `κ0(x_a)` gives `λ_μ` for every index `μ` from `max x_a y_a` to `i` as the distance from `κ0(μ)` to `c` plus the distance from `c` to `κ1(μ)`, and likewise on the other side (`ov_sum_a`, `ov_sum_b`).
- `lean/SsspFlow/GHatOvDist.lean`: distances inside the region of an annulus. For two copies on E_R edges whose pieces lie at corners of the component of an annulus of a level, the distance in `Ĝ_ℓ` capped at `M` is the distance of the corners in the cut along the corners of the annulus, capped at `M` (`arcDist_region`). With one source in the region and every other source in the region of another annulus, the least distance from the sources at a corner of the region is the distance from the corner of its source (`markDist_region`).
- `lean/SsspFlow/GHatOvMark.lean`: the first flagged node on the chain of a target. After a counting run up the parent chains from the targets with a flag of corners as lengths, the nodes that are flagged with count `0` are the first flagged nodes on the chains (`mark_onChain`), the region of each annulus holds at most one of them (`mark_unique`), and it holds one when the chain of its target has a flagged node (`mark_exists`).
- `lean/SsspFlow/GHatOvVal.lean`: the lengths of the overlap sides of a level from local tests. A corner `κ0(μ)` whose values say that `μ` lies on a side with its bit set is a source with its distance from a visited corner of the side, and a corner `κ1(μ)` adds its own distance to the least source value at its face. The result at every corner is the least `λ_μ` over the annuli and indices of the side whose corner `κ1(μ)` it is, and `⊤` at every other corner (`ovTgt_eq`, with `Live.ov_sum`).
- `lean/SsspFlow/GHatOvSide.lean`: one overlap side of a level as one algorithm. From the inputs of the level, the records of the neighbours, the offsets and flags of the sources, targets and side corners, and the values of the annuli at the corners, a counting run marks the first flagged node on the chain of each target, a run of the oracle from the copies of the marked nodes gives every corner its distance from the marked corner of its annulus, and a run on the faces gives every corner the least source value at its face. After `T ≤ 6 + 5 C log^c n' · (12 D + 16)` rounds every node holds the least `λ_μ` over the annuli of the level and the indices `μ` of the side whose corner `κ1(μ)` it hosts (`levelOvSide_local`).
- `lean/SsspFlow/GHatOvLevel.lean`: both overlap sides of a level as one algorithm. From the stored state of level `ℓ`, the run of the level gives the values of the annuli at their corners and the offsets and flags at the identifiers, one round gives every node the records of its neighbours, and the algorithm of one side runs for each of the two sides. After `T ≤ 41 + 27 C log^c n' · (12 D + 16)` rounds every node holds the least `λ_μ` over both sides, the annuli of the level and the indices `μ` that pass the test of the side, whose corner `κ1(μ)` it hosts; the values of the annuli hold the range, the least and greatest index of the chain of the annulus and its bits (`levelOv_local`).
- `lean/SsspFlow/RunLoc.lean`: the computed indices of picked runs. The range of a subrun at depth `ℓ`, less one, times `2^ℓ` is at most the range of the run less one, so below depth `ℓ` with `k - j < 2^ℓ` no subrun computes an index inside its range (`Run.subs_len`, `Run.loc_deep`). A picked node computes its middle index, `i1` and `i2` of its data when they lie inside the range, and the indices of a side whose walk visits a corner of that side (`Live.loc_pickNode`, `loc_pickF`). In the runs of the levels the computed indices of a subrun at depth `ℓ` are fixed from level `ℓ + 1` on and are those of the node picked at level `ℓ` (`Run.seq_lkeys`, `Run.seq_loc`).
- `lean/SsspFlow/GHatCover.lean`: the computed indices are covered by the levels. Every computed index of a subrun at depth `ℓ` of a later run is read by one of the three rules from the values of an annulus of the list of level `ℓ`, or passes the test of a side with these values (`lv_cover`), and all these indices lie in `[0, m]` (`lv_sel_le`, `lv_ov_le`).
- `lean/SsspFlow/GHatLevelValOv.lean`: the values of one level as one algorithm. The algorithm of the three rules and the algorithm of the two overlap sides run one after the other on the stored state of level `ℓ`, and every node keeps the least value. After `T ≤ 78 + 49 C log^c n' · (12 D + 16)` rounds every value is at least the least `λ_t` over `t ≤ m`, and for every index `t` computed by a subrun at depth `ℓ` of the run of a later level some node holds a value at most `λ_t` (`levelValOv_local`).
- `lean/SsspFlow/GHatLevelLoop.lean`: all levels with their values as one algorithm. One repetition of period `T ≤ 110 + 68 C log^c n' · (12 D + 16)` runs the values of the level, keeps the least value and then runs the algorithm of one level. After `ℓ` repetitions every node holds its stored state of level `ℓ` and a value that is at least the least `λ_t` over `t ≤ m`, and for every index computed by a subrun at depth `ℓ' < ℓ` of a later run some node holds a value at most `λ_t` (`levelLoop_local`).
- `lean/SsspFlow/GHatLevelEnds.lean`: the lengths at the two ends of the cut as one algorithm. On the stored state of level `0`, two runs of the oracle with source corner `κ0(t)` and target corner `κ1(t)`, for `t = 0` and `t = m`, give every node a value at least the least `λ_t` over `t ≤ m`, and some node a value at most `λ_0` and some node a value at most `λ_m` (`levelEnds_local`).
- `lean/SsspFlow/GHatTheoremD.lean`: **Theorem D as one algorithm of the message model.** From the stored state of level `0`, the algorithm runs the ends, `2 log n` repetitions of the levels with their values, caps each value at `M` and floods the minimum for `D` rounds. A cut path has at most `n²` vertices (`cutPath_m_lt`), so `2 log n` levels cover every index that the recursion computes. After `T ≤ (2 log n + 1)(110 + 68 C log^c n' · (12 D + 16)) + D` rounds with messages of `O(log^c n')` bits, every node holds a number `v` with `v / K₀` the minimum `st`-cut for the capacities `c₀` (`theoremD_local`). It assumes the cut duality and the exact shortest paths of the level networks as stated hypotheses, a shortest cut path with lengths `K₀ c₀ + 1`, and the stored state of level `0` as input.
- `lean/SsspFlow/GHatLevelX0.lean`: the stored state of level `0` from local data. A node holds its name, rotation list, the costs, modes and hosts of its darts, `M`, `m`, the name of a source node, and for each corner of its darts the indices `t` with `z = κ0(t)` or `z = κ1(t)` and the base values of the corner. With no communication it computes the corners of the cut, the records and token lengths of its darts, and the state of each corner for the top annulus, which is the stored state of level `0` of every run on the cut (`lvInv0_of_local`, with `inΓ_iff`, `levelQ_zero`, `cst0_eq`). So Theorem D is one algorithm of the message model from this local data, with the round bound of `theoremD_local`, for every planar connected network with symmetric capacities (`theoremD_from_local`). The input of level `0` alone needs no base values (`lvIn_of_local`).
- `lean/SsspFlow/CutPathExists.lean`: a shortest cut path exists. In a connected rotation system, for two corners on different faces and any natural lengths, a walk of least length between their vertices with its loops dropped is a cut path that is shortest (`exists_shortest_cutPath`, with the vertices of a walk `walkV`). For two vertices `s ≠ t` of a connected network, its dual has a shortest cut path with end corners at `s` and `t` (`exists_shortest_cutPath_dual`), so Theorem D applies to every pair `s ≠ t`.
- `lean/SsspFlow/DualDist.lean`: distances in the dual network are distances between faces. With natural costs on the darts (`dualLen`), every walk of the dual network projects to a walk of the dual map between the faces of its ends that costs at most as much (`walk_proj`), and every walk of the dual map lifts to a walk of the dual network of the same cost between any corners of its end faces (`walk_lift`). So the distance from the corner of a dart `x₀` to the corner of `y` is the least cost of a walk of the dual map from the face of `x₀` to the face of `y` (`dist_corner`).
- `lean/SsspFlow/CutPathChain.lean`: the cut path from the parent chain of the dual network. For costs at least `1`, run the oracle on the dual network with offset `0` at the corner of `cs`. The parent chain of the corner of `ct` enters a node of kind `m1` only across its dart (`step_arc`), and read from the root these darts form a shortest walk of the dual map, so a simple one and a shortest cut path (`chain_cutPath`, with `CutPath.ofSimple` and `IsWalk.simple_of_shortest`). With the flag of the nodes of kind `m1` as lengths on the arcs to the parents and the corner of `ct` as target, a second run gives the node of kind `m1` of the dart `e t` the count `m - 1 - t`, and the corner of `cs` the count `m`.
- `lean/SsspFlow/CutPathAlg.lean`: the parent chain of the dual network in the message model. Every node hosts the identifiers of the dual network at its darts and computes their inputs from its rotation list, the costs of its darts and whether it is `s` or `t` (`chainIn_eq`), and the nodes simulate the two runs along the chains on the dual network (`run_chainHost`). Assuming the Exact SSSP bound, for costs from `1` to `(n' + 2) ^ K` and `s ≠ t` on a planar connected network of diameter at most `D`, after `3 C log^c n' (5 D + 6) + 1` rounds the hosts hold a shortest cut path of the dual from the first dart of `s` to the first dart of `t`: the identifier of kind `m1` of the dart `e τ` holds `m - 1 - τ`, and the corner of the first dart of `s` holds `m` (`chainHost_cutPath`).
- `lean/SsspFlow/CutPathKap.lean`: the indices of the corners of the cut path from local counts. From the count of a dart, the count of its reverse, the length `m` and the flags whether the dart or its reverse is a first dart of `s` or `t`, `kapOf` gives the indices of the corners `p_τ^0` and `p_τ^1` at the corners of the dart (`kapOf_spec`).
- `lean/SsspFlow/CutPathPiece.lean`: the base values of the corners as least values over pieces. The base values `0` to `3` are least values, over the corners at the vertex of the cut map, of a value each corner computes from its own indices (`gsBase_eq_cut`, `locOf_eq`), and on data with the corners of the cut path the pieces are these vertices (`pieceAt_eq_iff`, `gsBase_eq_piece`).
- `lean/SsspFlow/CutPathData.lean`: the indices of the corners of the cut path at the nodes, in three phases of the message model: the runs along the parent chain of the dual network at the hosts, one round in which every node sends each neighbour the count of their common dart, capped at `n²`, and whether it is the first dart of `s` or `t`, and the flood of the length `m` from `s` (`cpAlg`). Assuming the Exact SSSP bound, for costs from `1` to `(5 n² + 2) ^ K` and `s ≠ t` on a planar connected network of diameter at most `D`, after `3 C log^c (5 n²) (5 D + 6) + 2 + D` rounds every node holds `m` and, at the corners of its darts, the indices of the corners of a shortest cut path from the first dart of `s` to the first dart of `t` (`cpAlg_spec`).
- `lean/SsspFlow/CutPathGs.lean`: the base values `k ≤ 3` of the cut path at the nodes, as four repetitions of one algorithm (`gsAlg`): the run on the pieces of the data of level `0`, whose value of a corner the head of its dart reads at the copy it hosts, then one round in which the head sends the two values of its corners to the tail (`gsRep_new`). Assuming the Exact SSSP bound, after `4 (3 + C log^c n' (12 D + 16))` rounds every node holds its local data of level `0` with the base values of the corners of its darts, for a shortest cut path with `m < M` (`gsAlg_spec`).
- `lean/SsspFlow/CutPathTheoremD.lean`: **Theorem D from the network** (`RData.theoremD_net`). One algorithm of the message model, fixed before the network, whose nodes start with their rotation list, the capacities of their darts and whether they are `s` or `t`. It computes a shortest cut path with its indices and length (`cpAlg`), its base values (`gsAlg`), and runs the levels of the recursion (`RData.theoremD_from_local`). Assuming the Exact SSSP bound and the cut duality, on every planar connected network of diameter at most `D` with no isolated node, symmetric capacities `c` with `(n² + 1) c + 1 ≤ (5 n² + 2) ^ K` and `s ≠ t`, every node ends with the minimum `st`-cut, after `O(log^c n · D)` rounds with messages of `O(log^c n)` bits. The bound `M` of the levels is `(21 n² + 2) ^ (K + 8)`, above every `λ_t` (`CutPath.lamD_le_card`). With the Exact SSSP bound from the realization of metrics, the distance labels and the names of the faces (`exactSssp_of_cited`), the same holds assuming only these three cited results and the cut duality (`RData.theoremD_net_of_cited`).
  Assuming the Exact SSSP bound, the algorithm of `RData.levelI12_local` started from the sources and targets of the
  annuli of a level holds, capped at $M$, the least index and $m$ minus the greatest index at the target of every
  annulus of the level, for the shortest walk of the annulus that the darts of the chain of the target form
  (`RData.levelI12_roots_run`, with `RData.chain_data`). Its chains are those of the chosen oracle, the same as in
  the runs along the chains of `RData.levelChain_local` from the same offsets.
- `lean/SsspFlow/GHatPhase.lean`: the combinatorics of property (6). Two copies on E_R edges are joined by E_R edges
  exactly when they lie on the path of one piece (`RData.er_comp_iff`), and by E_R and E_C edges exactly when their
  pieces are joined in the token graph (`RData.erc_comp_iff`), whose components are those of the split
  (`RData.tg_comp_iff`). So the global phase finds the paths of the pieces and, with Lemma N, the annuli. Every copy on
  the path of a piece is a copy of an end of a dart of the piece (`RData.owner_end`), so the leader copy belongs to a
  vertex of the piece. For Rule M, the parent of the other token of a pair is the other token of the parent pair
  (`RData.parent_partner`), so arcs of the token graph map to arcs of the level before (`RData.parent_tg`) and a
  component of a level lies in one component of the level before (`RData.parent_comp`): the second part of Claim 3. On
  a run the incisions grow with the level and the cut corners stay fixed (`CutPath.Run.inc_mono`,
  `CutPath.Run.cut_eq`), so this holds for every two consecutive levels (`CutPath.Run.parent_comp`).
- `lean/SsspFlow/GHatSplit.lean`: Lemma N in the split model, which cuts the doubled dual at the digon corners of the
  incised darts and at the cut corners (`RData.dualSplit`). Two tokens lie in one piece exactly when their darts lie
  at one vertex of the split (`RData.piece_eq_iff`), so the pieces are the vertices of the split
  (`RData.vertexEquiv`). The token at the reverse of a dart is the partner of the token at the dart
  (`RData.tokOf_rev`), so the pairs are the edges of the split (`RData.head_tokDart`), and for weights that agree on
  the two darts of an edge the distances of the token graph are those of the split (`RData.ddist_eq`). Every set of
  corners that holds both digon corners of each of its edges is the set of corners of some data
  (`RData.Γ_ofCorners`), and further corners out of the reach of a vertex do not change the distances from it
  (`RotSystem.walkDist_split_split`). Hence the length $\lambda_t$ of a live annulus is the distance between the
  pieces at its corners $\kappa_0(t)$ and $\kappa_1(t)$ in the token graph of its own corners
  (`RData.ddist_live_ofCorners`). For any data whose further corners lie out of the reach of the annulus, it is that
  distance in the token graph and, below $M$, the distance in the repaired graph between copies on the paths of the
  two pieces (`RData.ddist_live`, `RData.gdist_live`).
- `lean/SsspFlow/Annuli.lean`: Lemma N for a whole level. The root of a run of the recursion is the annulus of level
  1, and the annuli at depth $\ell$ are those of level $\ell + 1$ (`CutPath.Run.nodes`). The digon corners of the
  steps of all annuli above them, also of the annuli whose sides are not called, are the incisions of the levels
  before (`CutPath.Run.steps`). Every annulus and every incision below a side of a step lie in the component of that
  side in the cut along the step (`CutPath.Run.inv`), and the two sides lie in different components
  (`Live.not_gcomp_sides`). So the corners of an annulus of a level are corners of the level
  (`CutPath.Run.subset_level`), the other corners of the level lie out of its reach (`CutPath.Run.unreach_level`),
  and from the annulus the walks in the split at all the corners of the level are those in the split at its own
  corners (`CutPath.Run.isWalk_level_iff`): every annulus of a level is a component of the token graph of the level.
  Hence $\lambda_t$ of an annulus of a level is the distance between its two pieces in the token graph of the whole
  level and, below $M$, in its repaired graph (`CutPath.Run.ddist_level`, `CutPath.Run.gdist_level`).
- `lean/SsspFlow/TheoremD.lean`: correctness of Theorem D, with the classical duality of planar minimum cuts and
  shortest paths in the cut along a shortest dual path ([21], [22]) as the hypothesis
  `CutDuality`, which `CutDualityProof.lean` proves. The capacity of a cut and the minimum st-cut are defined on the network itself
  (`cutVal`, `cutVals`), and a minimum st-cut exists for $s \neq t$ (`exists_isLeast_cutVals`). For $K$ larger than
  the number of darts, a minimum cut $v$ for the lengths $K\cdot c+1$ gives the minimum cut $\lfloor v/K \rfloor$ for
  the capacities $c$ (`isLeast_scale`). `theoremD_correct`: if the dual map is planar and connected, the capacities
  agree on the two darts of an edge and the path is shortest for $K\cdot c+1$, a run of the recursion on the cut
  exists, and for every run the least computed length $v$ gives the minimum st-cut $\lfloor v/K \rfloor$ for $c$.
- `lean/SsspFlow/CutUpper.lean`: every walk of the cut along a shortest dual path between the two copies of a vertex of the
  path gives an st-cut of at most its length (`exists_cut_le_walk`), so the minimum st-cut is at most every $\lambda_t$
  (`le_lamD_of_isLeast`), on a planar connected dual map. The proof counts the crossings of the walk with the path and
  takes a level set of a face potential. `le_lamD_instance`: on one edge the hypotheses hold with a positive cut.
- `lean/SsspFlow/CutCount.lean`: a parity count. For a potential that changes along a dart by at most its length, twice
  the number of levels at which a symmetric dart set has an odd number of darts below the level is at most the length of
  the set (`two_mul_card_le`).
- `lean/SsspFlow/CutLower.lean`: every st-cut gives a walk of the cut between the two copies of some vertex of the path of
  at most its capacity (`exists_walk_le_cut`), so some $\lambda_t$ is at most the minimum st-cut (`exists_lamD_le`).
  The boundary of the cut, read on the doubled dual, has odd degree at an odd number of copies of the path; removing one
  edge at a time and walking from an odd copy gives the walk (`CutPath.exists_walk_le_aux`). This direction uses neither
  planarity nor connectedness.
- `lean/SsspFlow/CutDualityProof.lean`: the cut duality (`cutDuality : CutDuality E` for every finite dart type), and
  Theorem D without it: `theoremD_correct_cut` and `RData.theoremD_net_of_cited_cut`. `exists_walk_le_cut_instance`: on one
  edge with unit lengths all hypotheses of `exists_walk_le_cut` hold and the walk has exactly the length of the cut, which
  is positive. `cutDuality_instance`: there the hypotheses of the duality hold, and the minimum cut is positive and equals
  some $\lambda_t$.
- `lean/SsspFlow/CutWeak.lean`: flows on a rotation system, as functions on the darts with `f (rev x) = - f x`.
  `outflow_le_cutVal`, `outflow_le_of_isLeast`: the value of an st-flow below the lengths is at most every st-cut, and
  so at most the minimum st-cut. `outflow_le_cutVal_instance`: on one edge the hypotheses hold with a flow of value 1.
- `lean/SsspFlow/Arborescence.lean`: the arithmetic of the contraction and the halving count of `notes/DMST.md`.
- `lean/SsspFlow/NegScaling.lean`: the arithmetic of the scaling, the alternation, the short paths in a cluster and the arc inequality of `notes/NEGATIVE.md`.
  - `Setup.negCycle_iff`, `Setup.walks` and `Setup.lemmaD` prove it for any graph with the
    face-cycle, dual-dart and star structure of $\hat G$; parallel arcs and loops are allowed.
  - `rotSetup` builds $\hat G$ from a combinatorial map, `rot_pair` shows that both arcs of an
    edge join the same two corners, and `rot_lemmaD` is Lemma D for that graph.
  - Planarity is never used, so the weighting works on any surface.
- `lean/SsspFlow/Tools.lean`: tools of the repair of [1], with walks in multidigraphs and
  "for every walk on one side there is a walk on the other side at most $\lambda$ times as
  long" as the form of $\mathrm{dist}\le\lambda\cdot\mathrm{dist}$.
  - `glue`: the combinatorial core of Lemma R1 (gluing keeps terminal approximation). A walk
    between terminal images cuts into segments of one piece with no terminal image inside
    (`decomp`). The quotient construction is not formalized; its properties are hypotheses.
  - `rounding`: Lemma R6 (capping and rounding up to multiples of $\eta$ costs at most a factor
    $1+\varepsilon$ when $\eta\cdot|V|\le\varepsilon$ and distances are at least 1), with
    `rnd_bounds` for the new weights.
  - `level_step`: the factor $(1+\varepsilon')^3$ per level of Lemma 15′.
  - `params`: $(1+\varepsilon/(2(3H+1)))^{3H+1}\le 1+\varepsilon$ for $\varepsilon\in[0,1]$.
- `lean/SsspFlow/Labels.lean`, theorems `SsspFlow.labelOut` and `SsspFlow.labelIn`: one level
  of Lemma 16′ in both directions, for induced bags (distances inside vertex sets). The
  separation property of the child bags enters as a closure hypothesis on arcs. The region
  form of Lemma 16′ is not formalized.
- `lean/SsspFlow/Boost.lean`, theorem `SsspFlow.Boost.Run.exact`: the discretized boosting of
  [3] with base $\ell_i+\eta$, for a run of $J$ iterations. Lengths stay nonnegative
  (`Run.len_nonneg`), every vertex contracts by a factor $1-1/\alpha$ up to an additive
  $(n-1)\eta$, and the final rounding is exact once the stated bounds hold. `c1_negative` is the
  one-arc instance where base $\ell_i$ gives $-\eta$.

- `lean/SsspFlow/LemmaVRegion.lean`, theorem `SsspFlow.RHierarchy.lemmaV`: Lemma V for region
  bags. Bags carry arc sets, and an arc of a bag between two non-hubs lies in a common child.
- `lean/SsspFlow/LemmaVChain.lean`, theorem `SsspFlow.RHierarchy.lemmaV_chain`: Lemma V in the
  form that fits the labels of [1, Def. 4]. A vertex has estimates only along its chain of bags,
  which stops at the first bag where it is a hub, and each estimate need only lie between the
  distance in G and (1+ε) times the distance in the bag.

- `lean/FourColor/`: the hypermap theory behind the Four Colour Theorem, in the Lean 4 port
  [FourColorTheorem-Lean4](https://github.com/RBarish-UTokyo/FourColorTheorem-Lean4) of the Coq
  development, vendored under its Apache-2.0 licence with its notices; the upstream commit is
  recorded in `lean/FourColor/PORTING.md`, and no file was changed. It provides combinatorial
  maps with their genus, planarity as genus zero, the equivalence of planarity with a contour
  property (`planar_iff_jordan`), cutting a planar map along a ring into two planar maps
  (`Snip`), gluing two maps along a border with additive genus (`Sew`, `Patch`), and dart
  deletion (`Walkup`). It builds unchanged on the pinned toolchain, and
  `lean/FourColor/axioms.txt` lists the axioms of its main results. It is the foundation for
  the planarity statements.
- `lean/SsspFlow/PlanarMap.lean`: the bridge from graphs with a rotation system to those maps.
  `RotSystem` has darts, a reversal and a rotation, `toHypermap` is its plain hypermap, and
  `Planar` means genus zero. `euler` is $V+F=E+2$ for connected planar systems and
  `planar_iff_euler` is the converse. `ofMap` and `toSetup` relate this to the map of
  `LemmaD.lean`.
  - For a simple cycle, `inside` and `outside` are the two sides, read off the cut of the dual
    map. Every dart off the cycle lies on exactly one side (`exactly_one_side`), and both darts
    of an edge off the cycle lie on the same side (`edge_exactly_one_side`).
  - On a planar system, a walk from one side to the other passes through a vertex of the cycle
    (`isWalk_meets_cycle`). Each side is a planar map (`insideMap_planar`, `outsideMap_planar`),
    and reversing the cycle swaps the sides (`mem_outside_reverseCycle_iff`).
  - `triangle` is an instance with a dart on each side, so these statements are not vacuous.
  - Not here: that a side is connected, which side is bounded, and any embedding in the plane.
- `lean/SsspFlow/Splice.lean`: splitting a rotation system at a set of corners, with no drawing.
  `firstReturn f S` is the first return of a permutation to a set. `split` closes the rotation
  at the corners of $\Gamma$, and `skeleton` is the hypermap on $\Gamma$ of the first returns of
  rotation and face. $\psi$ (`psi`) is their product.
  - `genus_split` is the identity
    $g(G)+C(P)+C(\mathrm{skeleton})=g(P)+g(\mathrm{skeleton})+C(G)+\mathrm{orb}(\psi)$, with $P$ the
    split system, $g$ the genus and $C$ the number of components.
  - The components of $P$ are the tiles of Lemma 14′ (`gcomp_split_iff`). For a planar connected
    system and a nonempty connected $\Gamma$, $P$ is planar with exactly one $\psi$-orbit per tile
    (`split_planar`). This is (T3) in combinatorial form.
  - `glue_planar` and `replace_planar` replace the tiles by planar maps with the same ports in the
    same cyclic order and keep planarity. This is Lemma R3 in combinatorial form.
  - `triangle_split_two_tiles` and `triangle_replace` are instances. The instance of the
    replacement has a map replacing itself.
- `lean/SsspFlow/Chord.lean`: adding and removing edges of a rotation system, with no drawing.
  - The transposition lemma: multiplying a permutation by a transposition splits an orbit or
    merges two (`orb_mul_swap_of_fconnect`, `orb_mul_swap_of_not_fconnect`).
  - A chord between two corners of one face keeps the genus and splits the face
    (`genus_chord_of_fconnect`, `fconnect_chord_cases`). A chord between two faces of one
    component raises the genus by one (`genus_chord_of_not_fconnect`).
  - A restriction to a set of darts does not raise the genus (`genus_restrict_le`). Two corners of
    one face of a planar map lie in one face of every connected restriction
    (`fconnect_predIn_of_fconnect`). Two chords between the same two corners in the same order at
    both ends raise the genus (`genus_twisted`).
- `lean/SsspFlow/Crossing.lean`: (G4) for rotation systems. `DiskDrawn` says that darts name corners
  of one face of a connected planar map, in a given cyclic order. Walks between crossing pairs of
  corners share a vertex (`DiskDrawn.crossing`), so distances over walks with dart lengths in
  $[0,\infty]$ satisfy the Monge condition (`DiskDrawn.monge`). `triangle_diskDrawn` is an instance.
- `lean/Cslib/`: the CONGEST model of a fork of CSLib, vendored unchanged under its Apache-2.0
  licence with its notices. The source and the commit are in `lean/Cslib/PORTING.md`.
- `lean/SsspFlow/Congest.lean`: algorithms in this model, with exactly $B$ bits per edge, direction
  and round, and fixed before the network.
  - `run_widen`, `run_seq_lt` and `run_seq` give the semantics of wider messages and of sequential
    composition. `run_keep`, `run_stopAt` and `run_iter` do the same for keeping an input, for
    stopping after a number of rounds and for repeating an algorithm on data that change between
    the repetitions. `run_exch` is one round in which every node tells its neighbours a number of
    at most $B$ bits. `run_congr` says that after $t$ rounds a node depends only on the inputs
    within $t$ hops.
  - `Net` is a graph with rotation lists, and `toRot` is its rotation system on the darts of the
    graph (`tail_eq_iff`, `toRot_connected`). `triNet_planar` is an instance.
- `lean/SsspFlow/LabelHypothesis.lean`: statements in this model.
  - `LabelHypothesis`, for one algorithm per $n,e,D$ on all planar networks with these parameters and
    with arc lengths at most $(n+2)^K$, with the word sizes and the rounds as part of the statement.
    `labelHypothesis_of_boxes` in `lean/SsspFlow/LabelFinal.lean` proves it from the propositions below, and
    `labelHypothesis_of_cited` in `lean/SsspFlow/AggFinal.lean` without `AggBox`.
  - `lemmaV_chain₂` and `LabelWitness.query_bound` prove Lemma V for the values that the labels
    hold. `labelsOK_oneBag` and `labelsOK_triNet` show that correct labels exist on small networks, and
    `not_labelsOK_no_hubs` in `lean/SsspFlow/SmoothRun.lean` that no labels exist when no bag has a hub.
  - The results of the literature that are used are stated as propositions (`RealizationBox`,
    `DistanceLabelBox`, `FaceIdBox`, `EmbeddingBox`, `AggBox`, `SmoothingBox`). `aggBox` in
    `lean/SsspFlow/AggProof.lean` proves `AggBox`, and `smoothingBox` in `lean/SsspFlow/SmoothRun.lean` proves
    `SmoothingBox`; the others are not proved.
    `NegReduction` is a reduction for negative weights, and `negReduction_of_ldd` in
    `lean/SsspFlow/NegFinal.lean` proves it from the decomposition `LDDBox` of
    `lean/SsspFlow/NegBox.lean`. `ExactSsspBound`, `NegSsspBound` and `MaxFlowBound` are the round bounds of
    Theorems A, B and C as definitions, and this file asserts none of them.
    `not_negSsspBound_zero` and `not_maxFlowBound_zero` show that the two randomized definitions
    fail with no rounds, and `not_exactSssp_zero_rounds` in `lean/SsspFlow/SmoothRun.lean` shows the same for
    exact distances: on the triangle, a node has the same input in two instances with different distances.
- `lean/SsspFlow/LabelOracle.lean`, theorem `approxOracle`: `LabelHypothesis` and `AggBox` give a
  $(1+1/e)$-approximate oracle for shortest paths from a virtual source, with polynomial lengths and
  offsets, in $\tilde O(De)$ rounds and with words of polylogarithmically many bits. One aggregation
  over the subgraphs of all bags computes the query of Lemma V (`labelAnswer_eq`). Unreachable nodes
  are found by replacing $\infty$ with a large number (`capped_bounds`).
- `lean/SsspFlow/ExactSssp.lean`, theorem `exactSsspBound`: `LabelHypothesis`, `AggBox` and
  `SmoothingBox` give `ExactSsspBound`, that is exact distances and the parents of a shortest-path
  forest in $\tilde O(D)$ rounds, with words of polylogarithmically many bits, by one fixed algorithm
  per $n$ and $D$ on all planar networks of diameter at most $D$. Lengths and offsets are in
  $\{0,\dots,(n+2)^K,\infty\}$.
  - Lengths are scaled to $(n+1)\ell+1$ (`walk_scale`, `scale_top`, `scale_finite`). This gives a
    strict decrease along parents (`exactSpec_of_ndsrc`).
  - The iterations stay in natural numbers (`itSeq`). `it_main` applies `Boost.Run.exact` to them,
    and `it_bounds` shows that their lengths stay polynomial.
  - `exactAlg` is the algorithm. `itRel_iter` shows that the nodes hold these iterations, and
    `exactAlg_ok` is its correctness.
- `lean/SsspFlow/PlanarDual.lean`, theorem `RotSystem.exists_face_potential`: an integer circulation
  on a connected planar rotation system is the difference of an integer potential on the faces. The
  proof is a count of dimensions from the formula $V+F=E+2$.
- `lean/SsspFlow/NetPad.lean`: `planar_of_count` says that a connected rotation system with enough
  vertices and faces is planar, because the genus is not negative. `padNet` hangs identifiers as
  pendant nodes at chosen nodes, in an order given with the identifiers (`PadMap.order`). It stays planar
  (`padNet_planar`), and its diameter grows by at most two (`padNet_diam`).
- `lean/SsspFlow/DualNet.lean`, `Net.xNet`: a version of $\hat G$ in which all edges of crowns and
  rings are subdivided, so that it is a simple graph for every network. It is planar (`xNet_planar`)
  and has diameter at most $5D+4$ (`xNet_diam`).
- `lean/SsspFlow/DualFlow.lean`: `dualNet` is this network with all remaining identifiers as pendant
  nodes, so that a network with $n$ nodes always has a dual network on $5n^2$ identifiers. Its diameter
  is at most $5D+6$.
  - `no_negCycle_of_flow`: for a unit flow $\sigma$, a flow of value $\beta$ rules out negative cycles
    for the costs $c-\beta\sigma$. `isFlow_of_spec`: distances for these costs give a flow of value
    $\beta$. `hasNegCycle_mono`: a negative cycle stays negative for all larger values.
  - `negIn_eq`, `dual_adj_cross`: a node computes the inputs of the identifiers that it hosts, and the
    edges between different hosts follow the edges of the network, at most two per edge and direction.
- `lean/SsspFlow/Flood.lean`, theorem `unitFlow_of_floods`: two floods of $D$ rounds with messages of
  one bit give a unit of flow from $s$ to $t$.
- `lean/SsspFlow/HostSim.lean`, theorem `Algorithm.run_simulate`: under these conditions the hosts run
  an algorithm on identifiers in the same number of rounds, with messages of twice the width.
- `lean/SsspFlow/HostSimK.lean`, theorem `Algorithm.run_simulateView`: the same with at most $k$ edges between two
  hosts in each direction and messages of $k$ times the width. The slots need not be fixed in advance: each host
  knows the edges at its own identifiers, and both ends of an edge list the pairs between them in the same order.
- `lean/SsspFlow/MaxFlow.lean`: the algorithm and the round count of Theorem C.
  - `negSsspBound_of_reduction`: `ExactSsspBound` and `NegReduction τ` give `NegSsspBound τ`. So,
    given `ExactSsspBound`, `NegReduction` fails with the factor $0$ (`not_negReduction_zero`).
  - `maxFlowBound_of_neg`: `NegSsspBound τ` gives `MaxFlowBound τ'` if $\tau(5n^2+2)$ is at most a
    constant times $\tau'(n+2)$. The nodes find a unit of flow, then run a binary search on the value,
    and each test simulates the algorithm for negative weights on the dual network. `search_inv` is
    the invariant of the search and `whole_correct` its correctness. `maxFlow_count` bounds the
    fraction of bad strings, with the same strings in all tests and a union bound over the values.
  - `negFlow_subpoly`, `negFlow_polylog`: `LabelHypothesis`, `AggBox`, `SmoothingBox` and
    `NegReduction τ` give `NegSsspBound τ` and the matching `MaxFlowBound`. With `tauSubpoly C` these
    are $D\cdot n^{o(1)}$ rounds, and with `tauPolylog c` they are $\tilde O(D)$ rounds.
- `lean/SsspFlow/Tour.lean`: tours of a spanning forest in a planar map, by the formula $V+F=E+2$ alone.
  `fconnect_tour_iff`: the cycles of the tour are the components. `walk_strict`: the corners of a face
  appear on the tour in the order of the face. `exists_balanced`: a cycle with at least four forest darts
  has two corners of one face, such that each arc between them holds about three quarters of these darts
  or less.
- `lean/SsspFlow/Disks.lean`: disks cut along walks up a spanning tree of the map with doubled edges.
  `IsLevel.spanForest`: the marked tree edges at the vertices without a corner in a level are a spanning
  forest of the cone over the level. `side_gcomp`: a larger level with two corners of one face of the
  cone keeps each of its disks on one side of the tour. `npOf_balance`: so a balanced cut leaves about
  three quarters of the forest darts or less in each disk. `IsLevel.next`: corners with their walks up
  the tree form a level again.
- `lean/SsspFlow/Bags.lean`: the bags of a sequence of levels: corners, diameter, the logarithmic depth and the hierarchy they form, with short chains, few hubs and low congestion. The counts use only the pair property and at most two corners per bag; the logarithmic depth uses balanced cuts from some level on (`BalFrom`, `Decomp.final`).
- `lean/SsspFlow/Glue.lean`: distances after gluing the corners of a split. `walkDist_glue`: they are the least
  total weights of walks over the distances before gluing, with free moves on the glued corners.
  `split_faceDrawn`: a cycle of corners lies on one face of the split, in its order.
- `lean/SsspFlow/Compose.lean`: disks composed along their corners. `hubDist_monge`: the composed distances
  satisfy the crossing inequalities on each cycle of a smaller set of corners.
- `lean/SsspFlow/Emulator.lean`: `exists_bagOK`: a metric with the crossing inequalities gives short labels
  with precise values, from `RealizationBox` and `DistanceLabelBox`, with no growth of numbers.
- `lean/SsspFlow/Levels.lean`: values along a sequence of levels. `levelMetric_step`: values at a larger set of
  corners give values at a smaller one by one call per bag, with the factor `((U + 4) / U) ^ 2`.
  `levelMetric_seq`: so errors add up over all levels instead of multiplying large factors.
- `lean/SsspFlow/Hubs.lean`: `est_bounds`: values between the hubs of each bag give estimates from all
  vertices of a bag to its hubs, with no growth over the levels. `bagDist_lo`, `bagDist_hi`: the values
  between hubs from values on the corners, against walks in the graph and along the arcs of a bag.
- `lean/SsspFlow/Witness.lean`: `bagVal_lo`, `bagVal_hi`: these bounds for every bag of a decomposition, with
  values along its levels from the top.
- `lean/SsspFlow/Tau.lean`: `fconnect_tau`: one tour through all darts of the doubled map. `pos_psi_le`: the
  next corner of a bag on its boundary is the next one on this tour. `fconnect_cone_face`: two darts of a bag
  on one face of the map lie on one face of the bag.
- `lean/SsspFlow/Potential.lean`: `pot_spec`, `cyc_spec`: masses on the tour of a bag are differences of
  numbers of the global tour, plus an offset per corner.
- `lean/SsspFlow/Select.lean`: a rule for the cut of each bag in terms of these masses, and
  `decomp_levelSeq`: the levels of this rule form a decomposition. `bal_levelSeq`: every cut of the rule is balanced.
- `lean/SsspFlow/ForcedCut.lean`: a prescribed first cut. `forcedSeq_decomp`: two corners with b = 1 as the first cut,
  followed by the rule, give a decomposition, and `forcedSeq_bal`, `forcedSeq_final`: every later cut is balanced, and
  no vertex is without a corner after 1 + 3k levels when 2n < 2^k. `forced_hub_root`: every vertex on the tree paths from
  the two prescribed corners to the root is a hub of the root bag. `RHierarchy.root_hub_bounds`: the values of the root at
  its hubs lie between the distance in the whole graph and its multiple by the factors of the estimates.
- `lean/SsspFlow/Sector.lean`: `Decomp.dart_span`: any two darts of a bag are joined by a short walk of darts
  inside the bag.
- `lean/SsspFlow/TourNums.lean`: `phi_eq`, `pos_tau_eq`: the numbers on the first tour and on the tour through
  all darts as sums over the blocks of the tree.
- `lean/SsspFlow/Tables.lean`: `massT_eq`, `cycT_eq`: masses on the tour of a bag from a table of its corners.
- `lean/SsspFlow/LevelT.lean`: `candA_eq`, `candY_eq`, `mem_next_iff`: the cut rule and the next level from this
  table and the numbers of a dart.
- `lean/SsspFlow/Machine.lean`: a machine with phases on top of the message model. `mem_relax`, `mem_agg`,
  `run_mach`: each phase leaves its result in a memory that later phases keep.
- `lean/SsspFlow/NetTree.lean`: `treeN`: the tree of shortest walks of a network. `fid_iff`, `sec_iff`: faces and
  sectors in terms of what a node sees.
- `lean/SsspFlow/NetPasses.lean`: `dep_spec`, `up_spec`, `down_spec`: relaxations for the depth and the sums over
  the tree. `constAt_of_run`: after these phases a node knows the numbers of its darts and of their reverses.
- `lean/SsspFlow/NetAgg.lean`: `valid_of`, `AggDone.tab`: calls of the aggregation primitive in which each dart
  of a node holds a name and pairs. The hypotheses of the primitive follow from the shape of the bags, and the
  answers form a table.
- `lean/SsspFlow/NetFlood.lean`: `flood_spec`: after a number of rounds given by the diameter of the bags, each
  dart holds the least code of a corner of its bag.
- `lean/SsspFlow/LevelTab.lean`: the answers of the calls of one level. `isA_iff`, `isY_iff`, `mem_next`: a dart
  reads from them whether it lies on the cut of its bag and whether it belongs to the next level. With a prescribed
  first cut, `isA_frc`, `isY_frc`, `iv_frc`: at depth 0 a dart reads that the cut is the two prescribed corners, and
  `not_np_one`: every ancestor of their vertices has a corner in the first level.
- `lean/SsspFlow/NetLevels.lean`: `corL_eq`, `levels_of_run`: what a node reads from its memory, and that a run of
  the phases of the levels gives each node its corners at all levels, for the levels of the rule and for a prescribed
  first cut, whose two corners a node reads from local flags (`Net.flN`).
- `lean/SsspFlow/EdgeBound.lean`: `card_le_of_planar`: a set of darts closed under reversal in a simple planar map
  has at most eight darts per vertex it touches.
- `lean/SsspFlow/ValueTab.lean`: `vT_ok`, `label_read`, `bagVal_read`: one aggregation call per bag gathers the
  records of its corners in a table. The labels of the ports and the values between the hubs of the bag are
  functions of this table alone, and `vals_metric`, `label_bounds`, `vItems_lt` give their accuracy and their size.
- `lean/SsspFlow/NetValues.lean`: `vItsL_eq`, `values_of_run`, `leaf_card`: what a node submits in the value calls,
  and that a run of these calls gives each node the tables of its bags.
- `lean/SsspFlow/Output.lean`: `labelsOK_of_mem`: correct tables in the memory of the nodes give correct labels, with the
  hierarchy of the bags as the witness. `root_values`: every node reads the values of the root bag between its hubs,
  within the factors of the estimates of the distance in the whole graph. `forced_hub`, `forced_root_values`: with a
  prescribed first cut, this holds for the vertices on the tree paths from its two corners to the root.
- `lean/SsspFlow/LabelProof.lean`: `labels_memL`: the memory of a node after all phases is correct, so it gives correct
  labels. `finalAlg`, `run_finalAlg`: the algorithm of the nodes and what it holds after its rounds.
- `lean/SsspFlow/RootPath.lean`: a path of the network with the root on it and its arcs marked. `par_path`, `anc_path`:
  the tree of least weights runs along the path, so every vertex of the path is an ancestor of one of its two ends, and
  `depN_path_le`: the depth of a node is at most its distance from the root plus the length of the path. `path_values`,
  `run_forcedAlg`: the program with the marks and the two corners of the first cut as local input, after whose rounds
  every node holds the values of the root between any two vertices of the path. `pathValues_of_boxes`: the same from
  `RealizationBox`, `DistanceLabelBox`, `FaceIdBox` and `AggBox`, in `Õ(D)` rounds with polylogarithmic messages.
  `SPath.exists_edge`: every edge of a network is such a path.
- `lean/SsspFlow/StepChain.lean`: the passes of `notes/MAXFLOW.md` on darts with a reversal, faces and the sign of a
  path. `pass_le`, `chain_J`: parts 1 and 2 of the Step Lemma. `chain_inv`: the capacities of every pass are
  nonnegative and satisfy invariant (I). `exact_chain`: after enough passes the rounded quotient is the maximum flow
  value, and the floors of the distances of the reduced lengths are potentials of a flow of that value below the
  capacities. `edgePlane_content`: on one edge the hypotheses hold and the value is sharp.
- `lean/SsspFlow/LeastCost.lean`: the least costs of chains of zero-flow darts between faces. If such chains join any two
  faces of a set $P$ and the costs are nonnegative on them, the least costs satisfy `DistOK`, the hypothesis on the costs
  of the passes in `exact_chain` (`Plane.distOK_least`). `least_content`: on one edge with cost 3 the hypotheses hold and
  the least cost between its two faces is 3.
- `lean/SsspFlow/Zigzag.lean`: the path through the portals. For a simple path R of $L \geq 1$ edges of the network,
  a zigzag list of nodes of the expansion has no repeated node, joins adjacent nodes, has
  at most $8L - 4$ nodes and holds both corners beside every edge of R (`Net.RPath.zig_spec`). Such a list is a rooted
  path (`SPath.ofList`), and so the dual network has one with at most $8L - 5$ edges through these corners
  (`Net.RPath.exists_spath`). `triPath_zig`: on a triangle with the path 0, 1, 2 the hypotheses hold and the two corners
  beside the first edge are different nodes of the list.
- `lean/SsspFlow/PortalCost.lean`: the least costs of the portal system as distances. The dual map is a `Plane`, whose
  chains are its walks (`Net.chain_iff_isWalk`). The darts of the dual map off R join any two faces beside R, by turning
  around the vertices of R (`Net.RPath.gamma_join`), and these faces satisfy the hypothesis of `pass_le` on the faces of
  the darts with nonzero sign (`Net.RPath.hRP`), so the least costs satisfy `DistOK` (`Net.RPath.distOK`,
  `Net.RPath.pass_le`). Arcs of length $M$ in place of missing arcs change no distance below $M$ (`dist_cap`). With
  $M = 1 + \sum g$ on the pairs of R and on missing arcs, the distance in the dual network between corners of two faces
  beside R is the least cost between these faces, and is below $M$ (`Net.RPath.dist_portal`). Along the passes with
  least costs the capacities stay nonnegative and `DistOK` holds at every pass (`Plane.distOK_passes`), and
  `portal_bound` is the arithmetic of Lemma N(6). Instances: `triPath_dist` (on the triangle with cost 3 the least cost
  $d$ between the two faces of the first edge satisfies $3 \leq d < M$ and equals the capped distance),
  `edge0_passes` and `portal_bound_content`.
- `lean/SsspFlow/PortalRound.lean`: Lemma N(6) from the labels. Every walk shortens to one with no repeated node and
  no larger weight (`walk_shorten`), so on $n$ nodes the lengths $k\ell + 1$ give distances $D$ with
  $kd \leq D < kd + n$ (`dist_scale`). Between two portal corners, the least cost $d$ and the distance under
  $18n\ell_M + 1$ satisfy $18nd \leq D < 18nd + n$ (`Net.RPath.dist_scaled`), and a value in
  $[UD, (1 + 1/12)UD]$ rounds to bounds $b$ with $36d \leq 5b$ and $b \leq 9d$ (`roundDown_spec`, `portalB_spec`,
  `Net.RPath.portal_bounds`). `portalBounds_of_boxes`: assuming the cited results, one algorithm of the message model,
  given $n$ and $D$, runs on the dual network of `DualNet.lean` for $O(\log^c n \cdot D)$ rounds, after which every
  node holds values whose bounds satisfy (B) for all pairs of portal corners. Its input at each identifier holds the
  root name and the marks of a zigzag path through the portals and the scaled lengths. Costs vanish off the arcs, and
  $18n(1 + \sum g) + 1 \leq (n+2)^K$ with $K \geq 4$, where $n$ counts the identifiers of the dual network. This is
  the analogue of Lemma N(6) on the dual network, with the zigzag path in place of S. `triPath_portal`: on the triangle with cost 3 per arc all
  hypotheses on the network hold, and for the value $UD$ the bound between the two corners of the first edge is at
  least 22.
- `lean/SsspFlow/PortalChain.lean`: in a connected network the darts off R join every portal face to every face
  (`Net.RPath.gamma_all`), and the capped distance from a portal corner to the corner of any face is the least cost,
  below $M$ (`Net.RPath.dist_face`). Nonnegative integer capacities give natural costs with the same least costs
  (`Net.costZ_natG`, `Net.RPath.dist_pass`). `Net.RPath.exact_chain`: the chain of passes on the dual map with the
  portal faces, with the hypotheses on the portal faces and the least costs discharged; the bounds (B), the largest
  solvable values $J$, the solutions $\psi$, the recursion of the capacities, the cut and the feasibility stay
  hypotheses. `Net.RPath.exact_chain_content`: on any path, with capacity 3 along the path and 0 elsewhere,
  $J_0 = 27$, all hypotheses hold, and a dart with nonzero sign has $C_1 = 27$; there the least costs and the bounds
  vanish. `triPath_exact` is this instance on the triangle.
- `lean/SsspFlow/PassExist.lean`: the passes exist. A solvable value of the portal system is at most 9 times the
  capacity of a closed chain with $\sigma$-sum 1 (`Plane.sys_le_cut`), so a solution of the largest value exists
  (`Plane.exists_largest`, `Plane.pick_ok`), and for any rule that gives bounds with (B) on nonnegative capacities the
  capacities, solutions and largest values of all passes exist (`Plane.exists_passes`). The capacities of pass $i$ are
  nonnegative and sum to $9^i \sum c$ (`Plane.passes_nonneg`, `Plane.sum_passes`). `Plane.exact_passes`: the
  conclusion of `exact_chain` from the first $\tau$ passes, with (B) required only for these.
- `lean/SsspFlow/PortalWire.lean`: the passes driven by the labels. `portalBounds_path` is `portalBounds_of_boxes` with
  the zigzag path and its flags chosen before the costs, so one path and its flags serve all passes, and each pass meets the size
  condition when $18n(1 + 9^\tau \sum c) + 1 \leq (n+2)^K$ (`Net.RPath.size_pass`). `exactFlow_of_boxes`: assuming the
  cited results, passes whose bounds are the rounded values that the labels compute, read at one chosen corner per
  portal face, exist, and any $\tau$ such passes give $\lceil \beta_\tau / 9^\tau \rceil = \lambda$, nonnegative
  reduced lengths, floor potentials of a flow of value $\lambda$ below $c$ from any distances of the reduced lengths
  attained along chains of fewer than $M$ darts, and no larger flow. This holds for a planar connected network of
  diameter at most $D$ with no isolated node, a simple path R of $1 \leq L \leq D$ edges, nonnegative capacities, a
  closed chain of the dual map with $\sigma$-sum 1 whose capacity $\lambda$ is the value of a feasible flow, and
  $M(\Lambda + 1) \leq 5^\tau$ with $1 \leq M$ and $\lambda \leq \Lambda$. `triPath_passes`: on the triangle with capacity 3 on every dart and the bounds $9d$, two
  passes exist, and with $M = 1$ the quotient $\lceil \beta_2/81 \rceil$ is the value 6, the bound between the two
  portal faces in pass 0 is 27, and no flow of value 7 is feasible. `triPath_wire`: there every hypothesis of `exactFlow_of_boxes` other than the cited
  results holds.
- `lean/SsspFlow/ExactPass.lean`: the exact pass. `Plane.least_mul`: $\mathrm{least}(kC) = k \cdot \mathrm{least}(C)$ for $k \geq 0$ and costs
  nonnegative on $\Gamma$.
  `Net.RPath.fill_dsrcTop`: the distances with lengths $9X$ from offsets $\psi$ at one corner per portal face are the
  filled potential at every face, for $X \geq 0$ and $\psi \geq 0$. `exactPass_of_bound`: assuming the Exact SSSP bound, one algorithm of the message
  model computes the filled potential at every corner in $O(\log^c n \cdot D)$ rounds, if
  $1 + \sum 9X \leq (n+2)^K$ and $0 \leq \psi \leq (n+2)^K$. `Plane.sys_offset_le`: a solution with $\psi(p_0) = 0$ is at
  most $9 d(p_0, \cdot)$ on the portals, if the bounds are at most $9d$. `triPath_exactPass`: on the triangle the hypotheses hold, the least cost times 9
  is 27, and the filled potential is 32.
- `lean/SsspFlow/CutChain.lean`: the cut of the maximum flow. For a planar connected network, a simple path R of
  $L \geq 1$ edges and capacities $c \geq 0$ on all darts, there are a feasible flow value $\lambda$ and a closed chain of
  the dual map without repeated darts, with $\sigma$-sum 1 and capacity $\lambda$ (`Net.RPath.exists_cut`), from the
  darts that leave the set reached in the residual network (`Net.RPath.exists_side_chain`); every feasible value is at
  most $\sum c$ (`Net.RPath.feas_le_sum`). `exactFlow_of_boxes_cut` is `exactFlow_of_boxes` without the hypotheses on
  the cut, with $\sum c \leq \Lambda$. `triPath_cut`: on the triangle with capacity 3 on every dart every such value
  is 6; `triPath_wire_cut`: there the hypotheses of `exactFlow_of_boxes_cut` other than the cited results hold, with
  $M = 2$, $\tau = 3$, $\Lambda = 27$ and $K = 5$.
- `lean/SsspFlow/ExactOffsets.lean`: the offsets of the exact pass. Shifting a solution of the portal system by a
  constant keeps the system, its value and the flow, and a
  solution shifted to least value 0 is at most $9d(p_0, \cdot)$ on the portals, if the bounds are at most $9d$
  (`Plane.exists_norm`, `Plane.Passes.normalize`). `exactPass_of_sys`: assuming the Exact SSSP bound, one algorithm of
  the message model computes the normalized filled potential at every corner in $O(\log^c n \cdot D)$ rounds on the
  dual network, for
  $X \geq 0$, $1 + \sum 9X \leq (n+2)^K$ and any solution whose bounds are at most $9d$, with no bound on the
  solution assumed. `triPath_offsets`: on the triangle the potentials 5 and 20 solve the system with value 10, and the
  normalized filled potential of the other face is 15.
- `lean/SsspFlow/ExactDist.lean`: step 3. `Plane.Exact.flow_least`: if `Plane.Exact` holds with $M$ above the number of darts and every face
  is joined to $f_0$, the least costs of the reduced lengths from $f_0$ give floor potentials of a flow of value
  $\lambda$ below $c$. `Net.RPath.dist_all`: capped distances in the dual network are least costs over all chains.
  `exactDist_of_bound`: assuming the Exact SSSP bound, one algorithm of the message model on the dual network computes at
  every corner the least cost of a chain from one face in $O(\log^c n \cdot D)$ rounds, for nonnegative lengths with sum
  below $(n+2)^K$. `exactStep3_of_bound`: if `Plane.Exact` holds with $M$ above the number $m$ of darts, $S > 0$ and
  $1 + S(\sum c + m) \le (n+2)^K$, this run on the reduced lengths gives values whose floors
  $(d(x) - \Phi(f_0) + \Phi(x))/S$ are potentials of a flow of value $\lambda$ below $c$. `triPath_step3`: on the triangle three passes give
  the value 6 with $M = 10$ above the number of darts, and the size condition holds.
- `lean/SsspFlow/ExactSize.lean`: the number of passes. For $m \geq 1$ there is $\tau$ with $m \leq 5^\tau < 5m$
  (`exists_passCount`), and $5^\tau < 5m$, $m \leq (n+2)^a$, $s \leq (n+2)^b$ and $2a + b + 10 \leq K$ give
  $18n(1 + 9^\tau s) + 1 \leq (n+2)^K$ (`size_of_pow`). `exactFlow_of_boxes_poly`: `exactFlow_of_boxes_cut` with
  $K = 3a + 10$ and $\Lambda = \sum c$, for $c \geq 0$, $1 \leq M$, $M(\sum c + 1) \leq (n+2)^a$ and
  $M(\sum c + 1) \leq 5^\tau < 5M(\sum c + 1)$; no cut and no further size condition are assumed. `triPath_poly`: on
  the triangle with $a = 2$, $M = 2$ and $\tau = 3$ the hypotheses other than the cited results hold and the value is 6.
- `lean/SsspFlow/FlowConserve.lean`: the flows of the passes are st-flows of the network. An st-flow of value $y$ is
  a function on the darts with $f(\bar x) = -f(x)$ and net outflow $y$ at $s = v_0$, $-y$ at $t = v_L$ and 0 at every
  other node (`Net.RPath.IsStFlow`). For a simple path R of $L \geq 1$ edges, the flow of any face potentials with
  $J$ units along R is an st-flow of value $J$ (`Net.RPath.flow_isStFlow`), and on a planar connected network an
  st-flow of value $y$ below $c$ gives potentials of the passes for $c$ and $y$ (`Net.RPath.feas_of_stFlow`). Hence a
  largest feasible value in the potential form is the maximum st-flow value (`Net.RPath.isMaxStFlow`); for $c \geq 0$
  the maximum st-flow value exists and is the capacity of a closed chain of the dual map with $\sigma$-sum 1
  (`Net.RPath.exists_maxStFlow`); and under `Plane.Exact`, for distances of the reduced lengths with the triangle inequality,
  attained along chains of fewer than $M$ darts, the flow of the floor potentials is an st-flow of value $\lambda$ below $c$ on every dart,
  and no st-flow below $c$ has a larger value (`Net.RPath.exact_stFlow`). `triPath_stFlow`: on the triangle with
  capacity 3 on every dart there is an st-flow of value 6 below the capacities, and none of value 7. `Plane.Exact.floor_dist`: part 3 of the Exactness Lemma, for $S > 0$ and $M$ above the
  number of darts, if every face is reached from $f_0$ by a chain; `triPath_floor_dist`: on the triangle with three passes,
  `Exact` holds with the value 6 and $M = 10$, and from every face the floor potentials are the distances for $3 - 6\sigma$.
- `lean/SsspFlow/ExactWhole.lean`: the passes and step 3 together. `step3_size`: if $m < M$,
  $M(s+1) \le (n+2)^a$ and $5^\tau < 5M(s+1)$, then $1 + 9^\tau(s + m) \le (n+2)^{3a+5}$.
  `exactFlow_step3_of_boxes`: assuming the cited results and the Exact SSSP bound, for every $a$ there are an
  algorithm whose runs give the bounds of the passes (`exactFlow_of_boxes_poly`) and one for step 3 (`exactStep3_of_bound` with
  $K = 3a + 5$) such that on a planar connected network without isolated nodes of diameter at most $D$, for a simple
  path R of $1 \le L \le D$ edges, $c \geq 0$, $M$ above the number of darts, $M(\sum c + 1) \le (n+2)^a$,
  $M(\sum c + 1) \le 5^\tau < 5M(\sum c + 1)$ and portal corners, there is a value $\lambda$ of a flow below $c$
  in the potential form of the passes, passes exist, and for every run of the passes and every corner $x_0$ step 3 outputs values whose floor
  potentials define an st-flow of value $\lambda$ below $c$ on every dart, with no st-flow below $c$ of larger value.
  `triPath_step3_size`: on the triangle with capacity 3, the numeric hypotheses hold with $n = 45$, $a = 2$, $M = 7$
  and $\tau = 4$.
- `lean/SsspFlow/LabelFinal.lean`: the end of the proof.
  - `labelHypothesis_of_boxes`: `RealizationBox`, `DistanceLabelBox`, `FaceIdBox` and `AggBox` give `LabelHypothesis`.
  - `exp_bounds`, `bits_le`: all numbers of a run are polynomial in $n$, so they fit into polylogarithmically many bits,
    independently of $D$. `labelRounds_le`: the number of rounds. `labelsOK_tiny`: networks with at most one node.
  - `exactSssp_of_boxes`: with `SmoothingBox`, this gives `ExactSsspBound`. `negFlow_polylog_of_boxes`,
    `negFlow_subpoly_of_boxes`: with `NegReduction τ`, this gives `NegSsspBound τ` and the matching `MaxFlowBound`.
- `lean/SsspFlow/NegWalk.lean`: walks with integer weights. `Walk.exists_nodup_le`: if closed walks have nonnegative
  weight, a walk can be replaced by one without repeated vertices that is not heavier and not longer.
- `lean/SsspFlow/NegBox.lean`: `LDDBox`, the low-diameter decomposition of [6, Lemma 4, Cor. 27] with the order of its
  clusters of [6, Lemma 5, Prop. 32, Cor. 33], in the form of Lemma 2 of `notes/NEGATIVE.md` with the repairs of its
  Section 8.
- `lean/SsspFlow/NegAlt.lean`: Lemma 1 of `notes/NEGATIVE.md`. `altD_walk`, `altD_le`: after $t$ steps of oracle calls
  and relaxations over the negative arcs, each value is the weight of a walk and at most the weight of every walk with
  at most $t$ negative arcs.
- `lean/SsspFlow/NegLevels.lean`: the restricted problem of Proposition 4. `short_walk` is Lemma 3. `Good.levPhi_last`:
  if the decompositions behave, the potential of the last level makes all kept arcs nonnegative.
- `lean/SsspFlow/NegScale.lean`: Lemma 5 and Section 5. `scale_all`, `Bseq_nPhase`: the reduced weights stay at least
  $-B$, and the bound reaches $0$ after $O(\log nW)$ phases. `exists_bad_arc`, `negSpec_of`: a negative closed walk
  leaves an arc of negative reduced weight for every potential, and without one the least reduced walks give the
  distances.
- `lean/SsspFlow/NegProb.lean`: the failure probability of Proposition 4. `phaseBad_count`, `anyBad_count`: bad phases
  are rare, also when each phase depends on the strings of the phases before it.
- `lean/SsspFlow/NegCode.lean`, `lean/SsspFlow/NegNet.lean`, `lean/SsspFlow/NegRun.lean`: the program of a node and its
  run on the machine of `Machine.lean`. `negSpec_run`: if no phase is bad, the outputs of the nodes are correct.
- `lean/SsspFlow/NegFinal.lean`: `negReduction_of_ldd`: `LDDBox` gives `NegReduction (tauPolylog c)` for some $c$.
  `negP_nums`, `negP_kp`: all numbers are polynomial in $n$, and the number of steps is $O(\log^{11} n)$.
  `negFlow_of_ldd`: with the propositions of `LabelFinal.lean`, this gives `NegSsspBound` and `MaxFlowBound` with a
  polylogarithmic factor.
- `lean/SsspFlow/AggMux.lean`: `TAlg.run_bits`: an algorithm with typed messages runs with messages of $B$ bits when
  the codes of its messages stay below $2^B$. `run_mux`: blocks of $c$ rounds, in which round $r$ of a block serves the
  $r$-th subgraph of each edge in sorted order, so after $ct$ rounds a node holds the state after $t$ rounds of the run
  on each subgraph.
- `lean/SsspFlow/AggMerge.lean`: a pipelined convergecast of minima per key. A node sends the least key above those it
  has sent once all its children have passed it, with the least value seen, and an end mark when no key is left.
  `streamInv`: each key is sent with its least value over the subtree. `timing`, `stream_full`: a node of height $h$
  has sent the key of rank $r$ by round $h+r+1$, and all keys and the end mark by round $h+k+1$ for $k$ keys in its
  subtree. `ans_eq` reads the minima from a full stream, and `mergeT_rec`, `mergeT_code` give the algorithm and the size
  of its messages.
- `lean/SsspFlow/AggProof.lean`: one subgraph in five phases of $5(s+k+1)$ rounds in all: a leader by flooding the
  least identifier (`ldr_spec`), a breadth-first tree, an exchange of parents, the convergecast to the leader and a
  broadcast of its answer (`perName_run`, `perName_ans`). `aggBox` proves `AggBox` with the constant $5$.
- `lean/SsspFlow/AggFinal.lean`: `labelHypothesis_of_cited` is the Label Hypothesis of `LabelFinal.lean` without
  `AggBox`.
- `lean/SsspFlow/SmoothStep.lean`: the smoothing of [3] in natural numbers. `Smooth` bounds the estimates along walks,
  with a slope and a slack. `step_smooth`: one step with two calls on level graphs, with shifts $0$ and $h$, raises the
  slope by one and halves the slack. `iter_inv`: after $t$ steps the estimates have slope $5t$ and slack $t$, and they
  stay at least $4t$ times the distance. `out_lo`, `out_arc`, `out_off`: the rounded estimates satisfy the three bounds
  of `SmoothingBox`.
- `lean/SsspFlow/SmoothRun.lean`: the smoothing on the machine of `Machine.lean`. `dsrc_eq_ndsrc`: the distance from
  the virtual source in natural numbers. `dG_inv`: the estimates from the answers of the oracle. `dM_eq`: the memory
  of each node holds them. `smoothingBox` proves `SmoothingBox` with $C = 30K + 104$ and $c = 1$.
  `exactSssp_of_cited`, `negFlow_polylog_of_cited`, `negFlow_subpoly_of_cited` and `negFlow_of_cited` are the end
  results of `LabelFinal.lean` and `NegFinal.lean` without `AggBox` and `SmoothingBox`.

Not formalized: the proofs of the cited propositions other than `AggBox` and `SmoothingBox`, among them `LDDBox`, the minimum cut of
Theorem C, Theorem C′, the construction of the tiles and the rest of Lemma 14′, and Lemmas R5 and R7. Of Theorem D,
Lemmas S1 and S2 and the facts of Lemma O that the recursion uses are formalized, in a split model of the incisions on
the cut of a planar map along a shortest path between corners of two different faces: a run of the recursion on the
cut exists, every length it computes is a length $\lambda_t$, and the least of them is the least $\lambda_t$.
Of Lemma R, Definition R, its properties (1), (2) and (5), the hop bound of (4), the refinement in (6) and the
distances on the repaired graph are formalized, for any set of cut corners with modes and any host of the unincised
pairs. Lemma N is formalized in the split model: the pieces and pairs are the vertices and edges of the split, every
annulus of a level is a component of the token graph of the level, and its lengths $\lambda_t$ are distances in that
token graph and, below $M$, in the repaired graph. The planarity (3) is formalized for every level of a run, for any modes
and hosts, and so is the count of copies in (4). The combinatorics of (6) is formalized, and so is the simulation in (4) for nodes that know the edges of the repaired graph at their own copies, and the repaired graph of every level as a planar network of diameter $O(D)$ whose distances between copies are the distances in $\hat G_\ell$, and, assuming the Exact SSSP bound, the computation of these distances and of the components of $\hat G_\ell[E_R]$ and $\hat G_\ell[E_R \cup E_C]$ by the nodes in $O(\log^c n \cdot D)$ rounds. The round count of the whole recursion is formalized as a cost model over the levels, assuming part-wise aggregation (`PartAggBox`). The rotation lists and the inputs of the shortest paths of the network of a level at every identifier are formalized as functions of the data of its host and the records and values $\lambda$ of the darts into it. The distances of a level are formalized as one algorithm of the message model from these local inputs, assuming the Exact SSSP bound (`RData.levelSssp_local`), and so are the components (`RData.levelConn_local`). Rule M is formalized as a local rule: the copy it reads is a copy of the node itself, and tokens of one component read one label of the level before (`RData.ruleM_lab`). The distances and both kinds of components of a level are formalized as one algorithm of the message model (`RData.levelStep_local`). So are the distances from offsets at the copies, one source per annulus (`RData.levelSsspOff_local`). The marking of one shortest walk per annulus, by the parents of the oracle, is formalized on the network of a level from local inputs (`RData.levelMark_local`). So is the least offset of every component, capped at $M$ (`RData.levelMin_local`). The least and the greatest index $i_1$, $i_2$ on the cut path of one shortest walk per annulus are formalized as least values over the marked copies of each component (`RData.level_least_greatest`), and their computation as one algorithm of the message model from local inputs (`RData.levelI12_local`, `RData.levelI12_run`), for all annuli of a level at once (`RData.levelI12_roots_run`). This round bound assumes that the cut path and the indices of its corners at the piece of each copy are given at the nodes. The whole recursion is formalized as one algorithm of the message model (`RData.theoremD_local`): the lengths at the two ends of the cut, all levels with their values, and a flood of the least value, in $O(\log^{c+1} n \cdot D)$ rounds with messages of $O(\log^c n)$ bits, assuming the Exact SSSP bound and the cut duality. Its nodes start with their local data: the costs, modes and hosts of their darts, and the indices of the corners of their darts on a shortest cut path with their base values (`RData.theoremD_from_local`). The nodes compute this cut path, its indices and its base values from the network in the message model (`Congest.cpAlg_spec`, `RData.gsAlg_spec`), so Theorem D is formalized as one algorithm of the message model whose nodes start with their rotation list, the capacities of their darts and whether they are $s$ or $t$, in $O(\log^c n \cdot D)$ rounds with messages of $O(\log^c n)$ bits, assuming the Exact SSSP bound and the cut duality (`RData.theoremD_net`), or the three cited results of Theorem A and the cut duality (`RData.theoremD_net_of_cited`). The cut duality is proved (`cutDuality`), so these hold assuming only the three cited results of Theorem A (`RData.theoremD_net_of_cited_cut`). The reduction of the minimum st-cut to the least computed length is
formalized (`theoremD_correct_cut`).

Of `notes/MAXFLOW.md`, the step from (L3) to the bounds (B) of the portal system is formalized in part: the path through the portals, the least costs between portal faces as capped distances, `DistOK` along the passes and the arithmetic of Lemma N(6) are. So are the run of `pathValues_of_boxes` on this path with the bounds of the scaled distances and the rounding of the computed values, the capped distances from portal faces to all faces, the instance of `exact_chain` on the dual map with its hypotheses on the portal faces and the least costs discharged, the existence of the passes with their largest solvable values, the sum $\sum C_i = 9^i \sum c$ of the capacities of pass $i$, the existence of a closed chain of the dual map with $\sigma$-sum 1 whose capacity is the maximum flow value (`Net.RPath.exists_cut` with `Plane.le_cut`), the passes driven by the bounds that the labels compute, for an integer $M \ge 1$ bounding the number of darts of the chains, $M(\sum c + 1) \le (n+2)^a$ and $M(\sum c + 1) \le 5^\tau < 5M(\sum c + 1)$ (`exactFlow_of_boxes_poly`), the normalization of the offsets of a solution and the exact pass as one algorithm of the message model, assuming the Exact SSSP bound (`exactPass_of_sys`), and the distances of the reduced lengths in step 3 as one such algorithm (`exactStep3_of_bound`). The computation of the input of the labels (the root name, the marks of the path and the cap $1 + \sum C_i$ of the scaled lengths) and the simulation of the dual network on the network, one algorithm of the message model for all passes (the values on R sent to the root, the local computation of the largest solvable values, the broadcast and the local updates) and the rounds of the whole algorithm are not.

## Numerical checks (`sim/`)

Requires Python 3 with `numpy`, `scipy` and `networkx`. Run each script from its own directory.
The arXiv version of the paper (2611.02256v1) refers to the tree at the tag `arxiv-v1`, where some
of these directories have older names.
These scripts test finite families and the sequential meaning of the statements. They do not
test round counts.

- `sim/check.py`: Lemma V, Lemma D, Theorem C and Theorem C′ on random planar instances, in exact
  arithmetic. `python3 check.py 40 1` runs 40 instances with seed 1.
- `sim/tiles/tiles2.py`: the tile construction of Lemma 14′ as written, with child bags shaped
  as in [8]. It checks every claim of §3 per level, the Monge condition on every tile, and the
  planarity of every gluing. Run as `python3 tiles2.py <seeds> [virtual|neg|pend3|pend6]`.
  `tiles.py` is the first version. The `run*.txt` files hold the outputs listed in
  `notes/LEMMA15.md` §3.7: about 2.7 million Monge checks and no failure, while the negative
  controls fail as they should.
- `sim/tiles_check/`: a second check of §3. `walk_check.py` rebuilds the boundary
  order of every tile from port records alone, as the distributed algorithm would, and
  `pendant.py` builds graphs with pendant leaves in every corner, on which the reading with one
  child per outside component fails.
- `sim/tiles_early/`: tests of an earlier form of §3. `run.py` is the driver, `engine.py` the
  construction and its checks, and `s7_rebuild.py` rebuilds the three configurations above. `g1_inconsistency.py` shows that
  one child per outside component is incompatible with the decomposition's properties on
  stars. `g1_grouped.py` repeats that search with the grouping of [8] and finds balanced
  children.
- `sim/lemma14prime/`: tests of Lemma 14′ and of the parts of Lemmas 15′ and 16′ that use it, with
  negative controls. `p6.py` builds the family on which Property 6 fails
  (`python3 -I p6.py 100 u 8 nopost`), and `lp46_demo.py` a step of [8] that adds more than
  one tree component. `sweep.py` and `run.py` drive the sweeps; `logs/` holds their output.
- `sim/s9/`: the region bags of §9. `engine_r.py` is the region form of the engine,
  `post_r.py` its Lemma 15′ and 16′ checks, `rsweep.py` the driver, `big.py` larger
  instances, and `neg.py` the negative controls. 2,450 correctness instances had no failure,
  and every edge lay in at most two region graphs per depth. With `NOSPLIT=1` the engine never
  splits a separator vertex; 1,400 instances of that form also had no failure. Another
  1,750 instances checked Lemmas B2 to B4 with exact hole counts at 86,905
  children without a violation (`logs/e_*.txt`); `logs/` holds all output. `b5.py` runs
  Lemma B5 and checks each separator against an independent side count (4,000 instances, n
  up to 1,842, no failure; `python3 -I b5.py START END`).
- `sim/lemmaB5/`: further tests of Lemma B5. `mine.py` is an independent
  implementation with its own side count, and `harness.py` compares it with `b5.py`.
  `exh.py` and `exh_trees.py` enumerate all instances for small n, `rand.py`, `fams.py` and
  `geo_cmp.py` run larger ones, `hill.py` climbs towards the step bounds, and `negctl.py`
  runs the negative controls.
- `sim/cutduality/check_cutduality.py`: a check of (G8) with the definitions of the Lean files (the doubled dual,
  the split at the corners of the path, `lamD`, the cut values). On random planar maps with loops, parallel edges,
  lengths 0 and paths with `m = 0`, the least `lamD` equals the minimum `st`-cut found by enumeration.
- `sim/thmD/`: simulation of Theorem D. `thmD.py` runs the recursion of [18, Alg. 3],
  driven only by the exact trees of Theorem D, on the literal and the repaired $\hat G_\ell$,
  and checks every distance, tree and final cut against networkx. `minimize.py` shrinks
  failures, `planar_check.py` tests planarity and diameter, `endpoints.py` reruns the three
  endpoint cases of Remark 3.3 on their smallest graphs and counts how often the mirrored copy is
  needed, and `lane1.sh`/`lane2.sh` give the runs. `logs/summary.txt` sums them up. `repair/` checks Lemma R: `formal_ghat.py` builds
  the repaired graph from its written definition, and `test_repair.py` and `witness.py`
  compare it with `thmD.py` and check its properties; `test_mono.py`, `witness_mono.py` and
  `run_mono.sh` rerun them with the monotone I_ℓ and also check Lemma N.
  `testR/` tests Lemma R and Lemma N with code written independently of
  `thmD.py`: `emb.py` enumerates maps, `defr.py` builds Definition R, `abstract18.py` models
  the incisions of [18], `level1.py`, `planar_sweep.py`, `deep.py` and `deep2.py` run the
  checks, `search_e2e.py` and `minimize_e2e.py` find the recursion defect, and
  `confirm_author.py` reruns it on `thmD.py`. `thmD.py --ends 1` adds the repair of Lemma S and
  checks its interval claim (`c24_interval`), the hull of part (b) (`hull_i12`) and the
  separation fact (`sep_fail`). `fix/` checks the smallest instance and reruns the 25 failing
  instances with and without the repair; `lane_ends.sh`, `lane_c24.sh` and `lane_sep.sh` give
  the sweeps. `lemmaO/` checks every part of Lemma O and of its
  invariant at every incision (`patchO.py` turns `thmD.py` into `thmD_O.py`; `lanes*.sh`):
  342,000 instances, 232,868 incisions, no failed check. `testSO/` tests Lemmas S and O:
  every run on all connected loopless maps with at most 8 edges (with a cap of runs per instance),
  hill-climbing and the saved hits (`logs/summary.txt`). `checkND/` is the script test of the naming of
  sides, the cut read from a path, the reading direction and the number of levels: 12,441,126 runs
  with no failure, every negative control fired (`REPORT.md`).
- `sim/s9_stress/`: stress tests of §9. `engine_r9.py` adds exact hole counts,
  closings through holes, greedy separators that aim at the slack of Lemmas B2 to B4, and
  other global trees; `engine_c9.py` draws closings combinatorially; `fams9.py` adds nine
  families (Delaunay with holes, sparse Delaunay, cacti, wheels of wheels and others). Run
  `python3 -I adv.py CONF A:B fam1,fam2 SCALE`. `tight.py` finds the equality cases.
- `sim/counterexamples/`: the counterexamples to [1, Lemma 14], and checks of the analytic layer:
  gluing (`r1_glue.py`), rounding (`r6_round.py`), the error recursion (`l16.py`), the squaring
  in [1, Thm 2] (`s1_square.py`), and tests of Lemma V and Lemma D
  (`lemmaV.py`, `lemmaD_flow.py`). `rot.py` is a small rotation-system library used by the
  others.
- `sim/monge/monge.py`: an instance that satisfies the Monge constraints of [1] for one linear
  reading of the order but not for the circular one, which is why the notes impose them in all
  rotations.

## Notes (`notes/`)

- `notes/NOTES.md`: the state of the art, Theorems A, B, C, C′ and D, Lemmas V and D, and what
  each result gives.
- `notes/GHAT_REPAIR.md`: Lemma R, the repaired auxiliary graph of [18] that Theorem D runs on.
- `notes/RECURSION.md`: Lemma S, the repaired recursion of [18, Alg. 3].
- `notes/LEMMA_O.md`: Lemma O, the sides of one incision, which Lemma S and the exact exchange
  use.
- `notes/LEMMA15.md`: the gaps in [1, Lemmas 14 to 16] and their repair, with Lemma 14′ (§3),
  the analytic layer (§4 to §7), what is settled (§8), and the region bags that repair the
  round count (§9).
- `notes/DISKS.md`: the construction of the labels that is proved in Lean, with disks cut along walks up a
  tree of shortest walks: the cut of a bag, the shape of the bags, the values and the algorithm.

These are working notes. References such as "lty 1762", "adpw 2166" or "adw26 1673" point to
line numbers in plain-text extractions of [1] (arXiv v2), [9] and [18].

## Open questions

- Directed planar global minimum cut is at $\tilde O(D^2)$ [9, Thm 1.5]. It needs the shortest
  cycle of simple darts in the dual. $\hat G$ has cycles of weight 0, so the girth of
  $\hat G$ does not give it.
- Weighted girth of planar digraphs, also at $\tilde O(D^2)$ [19]. If its algorithm uses
  polylogarithmically many exact SSSP calls, Theorem A may improve it; we have not checked.
- Is the component bound of Lemma B1(e) really $\Theta(\log^2 n)$? All runs stayed at
  depth + 1.
- Theorems A, C′ and D are deterministic given an embedding. Is Theorem B? That
  needs a deterministic version of [6]. For maximum flow, `notes/DETFLOW.md` gives a deterministic
  route.
- Can the realization step run in polynomial local time, with a prescribed cyclic order of the
  terminals? [1, Thm 1] claims a polynomial-time construction but promises no order.
- A deterministic maximum st-flow assignment in undirected planar networks in $\tilde O(D)$ is
  claimed in `notes/DETFLOW.md`, which [18] asks for: an undirected network is a directed one with
  two opposite arcs per edge. A machine-checked round bound for it is open.

## Use of AI

Claude Opus 5.5 (Anthropic) was used throughout this research: to search the literature, to
develop and check the proofs, to write the scripts and the Lean formalization, and to draft
the text.

## References

The numbers match those in `notes/`.

1. H. Le, H. Tierno, S. Yang. Planar Embedding of Okamura-Seymour Quasimetrics in Polynomial
   Time with an Application to Distributed SSSP. arXiv:2606.31192 (v2, 2026).
2. N. Cao, J. T. Fineman. Parallel Exact Shortest Paths in Almost Linear Work and Square Root
   Depth. SODA 2023.
3. V. Rozhoň, B. Haeupler, A. Martinsson, C. Grunau, G. Zuzic. Parallel Breadth-First Search
   and Exact Shortest Paths and Stronger Notions for Approximate Distances. STOC 2023,
   arXiv:2210.16351.
4. S. Chechik, D. Mukhtar. Single-source shortest paths in the CONGEST model with improved
   bounds. PODC 2020.
5. N. Cao, J. T. Fineman, K. Russell. Brief announcement: an improved distributed approximate
   SSSP algorithm. PODC 2021.
6. V. Ashvinkumar et al. Parallel, Distributed, and Quantum Exact SSSP with Negative Edge
   Weights. ESA 2024, arXiv:2303.00811.
7. T. de Vos. Minimum Cost Flow in the CONGEST Model. arXiv:2304.01600.
8. J. Li, M. Parter. Planar Diameter via Metric Compression. STOC 2019, arXiv:1912.11491.
9. Y. Abd-Elhaleem, M. Dory, M. Parter, O. Weimann. Distributed Maximum Flow in Planar Graphs.
   PODC 2025, arXiv:2411.11718.
10. Y. Chen, Z. Tan. Paths and Intersections: Characterization of Quasi-metrics in Directed
    Okamura-Seymour Instances. SODA 2025, arXiv:2410.19246.
11. G. L. Miller, J. Naor. Flow in planar graphs with multiple sources and sinks. SIAM J.
    Comput. 24(5), 1995.
12. R. Hassin. Maximum flow in (s,t) planar networks. Inform. Process. Lett. 13(3), 1981.
13. M. Thorup. Compact oracles for reachability and approximate distances in planar digraphs.
    J. ACM 51(6), 2004.
14. M. Ghaffari, M. Parter. Near-Optimal Distributed DFS in Planar Graphs. DISC 2017.
15. M. Ghaffari, B. Haeupler. Distributed Algorithms for Planar Networks I: Planar Embedding.
    PODC 2016.
16. B. Jauregui, P. Montealegre, I. Rapaport. Deterministic Distributed DFS and Other Problems
    via Cycle Separators in Planar Graphs. PODC 2025, arXiv:2504.21620.
17. Y. Abd-Elhaleem, M. Dory, O. Weimann. A Simple Distributed Deterministic Planar Separator.
    SIROCCO 2026, arXiv:2602.22916.
18. Y. Abd-Elhaleem, M. Dory, O. Weimann. Õptimal Distributed Maximum Flow Approximation in
    Undirected Planar Graphs. arXiv:2608.09500, to appear in DISC 2026.
19. M. Parter. Distributed Planar Reachability in Nearly Optimal Time. DISC 2020.
20. M. Ghaffari, B. Haeupler. Low-Congestion Shortcuts for Graphs Excluding Dense Minors.
    arXiv:2008.03091.
21. J. H. Reif. Minimum s-t cut of a planar undirected network in O(n log² n) time. SIAM J.
    Comput. 12(1), 1983.
22. A. Itai, Y. Shiloach. Maximum flow in planar networks. SIAM J. Comput. 8(2), 1979.

## License

Copyright 2026 Sebastian Senge. The code and the documentation in this repository are licensed
under the Apache License 2.0; see `LICENSE`.
