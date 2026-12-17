# Graphic parity networks: a counterexample to Conjecture 1 of [1]

29 Nov 2026

## Setting

A graphic parity network for a graph G on vertices 1, ..., n is a circuit of CNOT gates on n wires such that, for every edge {u, v} of G, some wire holds x_u ⊕ x_v at some point, and every wire holds its input at the end [1]. Such circuits, together with R_z rotations, implement the phase layers of QAOA and other Ising-type algorithms. For a connected graph with m edges every graphic parity network has at least m + n − 1 gates [1, Thm 1.1]. A network of exactly this size is called perfect, and a graph that has one is called perpane.

A perfect cancellation ordering is an ordering σ of V(G) such that, for every vertex v and every component C of G − v, the neighbours of v that come after v and lie in C are consecutive pairwise adjacent when listed in the order σ. Graphs with such an ordering are the perfect cancellation graphs. They include all chordal graphs, and every perfect cancellation graph is perpane [1, Thm 1.4]. Conjecture 1 of [1] states the converse: a graph is perpane if and only if it is a perfect cancellation graph. The paper calls this its main open problem.

## Result

**Theorem.** Let W be the graph K_{3,3} with sides {0, 4, 5} and {1, 2, 3}, together with a vertex 6 adjacent to all six others (n = 7, m = 15). Then W is perpane, and W is not a perfect cancellation graph. So W is a counterexample to Conjecture 1 of [1].

*Perfect network.* The 21 = m + n − 1 gates (control, target)

(0,1) (0,2) (0,6) (3,4) (0,3) (6,1) (6,3) (2,6) (0,2) (2,5) (3,4) (6,5) (5,3) (1,5) (4,1) (6,4) (2,4) (2,6) (4,1) (1,5) (5,3)

produce, on their target wires, the terms

{0,1} {0,2} {0,6} {3,4} {0,3} {1,6} {3,6} {2,6} {2} {2,5} {4,6} {5,6} {3,5} {1,5} {1,4} {2,4} {4} {6} {1} {5} {3}.

All 15 edges of W appear, and the last six gates, together with gate 9, restore every wire. Every term is a singleton or a pair, and wire t always holds x_t, so the network also has properties (C1) and (C3) of [1, Sec. 4].

*No perfect cancellation ordering.* W is biconnected, so G − v is connected for every v and the condition reads: for every v, the later neighbours of v, listed in the order σ, are consecutive pairwise adjacent. Let v be the first vertex of σ. If v ≠ 6, then all four neighbours of v come later, and they induce a star K_{1,3} (vertex 6 and three pairwise non-adjacent vertices of the other side), which has no Hamiltonian path. So v = 6. Let w be the second vertex, which lies in K_{3,3}. Its later neighbours are the three vertices of the other side, and they are pairwise non-adjacent. So no ordering works.

**Corollary (infinitely many counterexamples).** Let G be obtained by gluing W and a perpane connected graph H at one vertex (identify a vertex of W with a vertex of H). Then G is perpane and not a perfect cancellation graph. In particular, for every n ≥ 7 there is a counterexample with n vertices, for instance W with a path attached.

*Proof.* Running a perfect network for W and then a perfect network for H gives a graphic parity network for G, since all wires are restored after the first part. Its size is (m_W + 7 − 1) + (m_H + n_H − 1) = m + n − 1, as G has n = 7 + n_H − 1 vertices and m = m_W + m_H edges. Conversely, let σ be a perfect cancellation ordering of G and let y be the glued vertex. For a vertex v of W other than y, all neighbours of v lie in W, and a simple path in G − v between two vertices of W cannot leave W, since it would have to pass through y twice. Hence the components of W − v are the traces on W of the components of G − v, and the condition for v in W is the condition for v in G. For v = y, every component of W − y is a component of G − y. So σ restricted to W is a perfect cancellation ordering of W, which does not exist.

**Exhaustive check for small graphs.** For every connected graph with at most 6 vertices, perpane and perfect cancellation coincide. These graphs also satisfy (C1), (C2) and (C3) of [1, Sec. 4], each alone and all three in one perfect network. So W has the smallest possible number of vertices for a counterexample.

| n | connected graphs | perpane = perfect cancellation |
|---|---|---|
| 4 | 6 | 5 |
| 5 | 21 | 16 |
| 6 | 112 | 69 |

**Proposition (a second counterexample).** Let G_{a,b} be K_{a,b} together with a vertex adjacent to all a + b others. For a, b ≥ 3, G_{a,b} is not a perfect cancellation graph, and G_{3,4} (n = 8, m = 19) is perpane. So G_{3,4} is a counterexample to Conjecture 1 of [1] that is biconnected and not obtained from W by gluing.

*No perfect cancellation ordering.* The argument for W applies: G_{a,b} is biconnected; if the first vertex v of σ is not the apex, its later neighbours contain the apex and at least three pairwise non-adjacent vertices of the other side, a star with no Hamiltonian path; so v is the apex, and the second vertex has at least three pairwise non-adjacent later neighbours.

*Perfect network for G_{3,4}* (sides {0, 1, 2} and {3, 4, 5, 6}, apex 7). The 26 = m + n − 1 gates (control, target)

(0,3) (0,7) (1,4) (5,1) (0,5) (6,2) (0,6) (7,3) (7,5) (5,1) (1,4) (7,6) (6,2) (1,6) (2,5) (3,1) (2,3) (4,2) (7,4) (0,4) (0,7) (4,2) (2,3) (2,5) (3,1) (1,6)

produce, on their target wires, the terms

{0,3} {0,7} {1,4} {1,5} {0,5} {2,6} {0,6} {3,7} {5,7} {1,7} {4,7} {6,7} {2,7} {1,6} {2,5} {1,3} {2,3} {2,4} {0,4} {4} {7} {2} {3} {5} {1} {6}.

All 19 edges appear, every wire returns to its input, and every term is a singleton or a pair.

**Lemma (parity).** In every perfect network of a connected graph:
- no gate has both an input and an output that are not pairs;
- every term on a wire that is not a pair has odd weight, so terms of weight 4, 6, ... never occur;
- every gate whose input and output are pairs is a triangle gate: input, control and output are the three edges of a triangle.

*Proof.* A gate (c, t) has input the term f on t before the gate, control the term r on c, output o = f + r. Let NB be the number of gates so far whose output is not a pair, P the number of wires that hold a pair, and E the span over F_2 of all even terms that have been on a wire so far. The potential Φ = NB + P − dim E starts at 0 and never decreases. If f and o are pairs, r is even and on a wire, so E does not change. If f is not a pair and o is, P grows by one and dim E by at most one. If f is a pair and o is not, NB grows and P drops by one, and E does not change (o even forces r even, so o ∈ E). If neither is a pair, NB grows by one and dim E by at most one. At the end no wire holds a pair and E contains the edges of a connected graph, so dim E = n − 1 and Φ ≥ 0 gives at least n − 1 outputs that are not pairs (the bound of [1, Lemma 2.2]). A perfect network has m + n − 1 gates and m edges to produce, so it has exactly n − 1 such outputs; each edge first appears as the output of its own gate, so the m pair outputs are the m edges, each produced once, every pair on a wire is an edge, and Φ = 0 at the end. Hence Φ = 0 throughout, so at every gate whose input f is not a pair dim E grows by one: the output o is even and o ∉ E before the gate. Then f is odd, since an even f would make r = f + o even and o = f + r ∈ E. The reversed circuit is again a perfect network of the same graph, with input o and output f at the same gate, so every output that is not a pair is odd. A gate with neither input nor output a pair would have an output both even and odd. Every term that is not a pair is an initial singleton or an output, hence odd. Finally, if f and o are pairs, r = f + o is even and on a wire, so r is a pair, and f, r, o form a triangle. ∎

Terms of weight 3 do occur in perfect networks [1, Fig. 5c]; by the lemma, terms of even weight 4 or more never do. This bears on question (C1) of [1, Sec. 4], whose remark leaves terms of cardinality three or more open.

**Corollary.** At most n − 1 edges of a perpane graph lie in no triangle (the edges produced by triangle gates lie in triangles, and by the lemma applied to the reversed network only n − 1 gates have an input that is not a pair). For a tree, the two gates (p, v), (p, v) for each vertex v with parent p form a perfect network. A connected triangle-free graph is perpane if and only if it is a tree.

**Theorem (characterization).** For a, b ≥ 1, G_{a,b} is perpane if and only if min(a, b) ≤ 2 or {a, b} is {3, 3} or {3, 4}. More generally, if H is triangle-free with N vertices and H plus a universal vertex is perpane, then H has at most 2N − 2 edges.

*Proof.* Let z be the apex. Every triangle of G_{a,b} is {x, y, z} with xy an AB edge. By the lemma, gates are of three kinds: triangle gates, gates from an odd term to an edge, and gates from an edge to an odd term, the last two kinds n − 1 = a + b each. Let α be the number of triangle gates with AB output (their input is a z-edge), ζ the number of other gates with a z-edge as input, and γ the number of gates from an odd term to a z-edge. Each AB edge is produced once, each z-edge consumed once, so ab = α + (a + b − γ) and α + ζ = a + b, hence ab = 2(a + b) − ζ − γ. The first gate with a z-edge output is not a triangle gate (its input or control would be an earlier z-edge), so γ ≥ 1. The last gate with a z-edge input does not output an AB edge (its control would be a z-edge consumed later), so ζ ≥ 1. Therefore ab ≤ 2(a + b) − 2, that is (a − 2)(b − 2) ≤ 2, which for a, b ≥ 3 leaves (3, 3) and (3, 4); both are perpane (above). For a ≤ 2, G_{1,b} is chordal and G_{2,b} has the perfect cancellation ordering b_1, ..., b_b, a_1, z, a_2, so both are perpane [1]. For general triangle-free H the same count applies with the edges of H in place of the AB edges. ∎

## Method

A perfect network has exactly m gates whose new term is a pair, one for each edge, and exactly n − 1 other gates [1, Lemma 2.2]. Applying the same lemma to the inverse network [1, Prop. 2.1] gives exactly n − 1 gates whose target term before the gate is not a pair. The search runs over the wire contents (rows of an invertible matrix over F_2) and the set of edges produced so far, under both budgets. It prunes states in which more wires differ from their input than non-pair outputs are left, merges repeated states, and keeps adjacent commuting gates in sorted order. Every network that the search returns is replayed and checked in Python. Perfect cancellation orderings are tested by brute force over all orderings, and by an incremental backtracking test that agrees with it on all connected graphs with at most 6 vertices.

## Lean

`lean/GraphicParity/Basic.lean` (Lean 4, Mathlib) proves the theorem with the standard axioms only (`lean/axioms.txt`).

- `main`: `IsGPN wAdj wNet ∧ wNet.length = edgeCount wAdj + 7 - 1 ∧ ∀ pos, ¬ IsPCO wAdj pos`.
- `IsGPN adj net`: every gate has two distinct wires, the circuit returns every wire to its input, and for every edge {a, b} the term x_a ⊕ x_b appears on a target wire. Wire contents are bit masks over the inputs.
- `IsPCO adj pos`: `pos` is injective, and for every vertex v, any two later neighbours of v in one component of G − v that are consecutive among the later neighbours of v in that component are adjacent. Components of G − v are given by reachability that avoids v.
- `wNet_isGPN`, `wEdges` (15 edges) and `wNet_length` are checked by `decide`. `no_pco` follows the argument above: `three` shows that three pairwise non-adjacent later neighbours with at most one further later neighbour contradict the ordering, and `fail_at` applies it to the first vertex, or to the second if the first is the apex.
- Non-vacuity: `pco_triangle` (the triangle with the identity order satisfies `IsPCO`), `not_gpn_nil` and `not_gpn_dropLast` (the empty circuit, and the network without its last gate, fail `IsGPN`).

`lean/GraphicParity/Parity.lean` proves the parity lemma and the triangle-free part of the corollary for every n, with the standard axioms only. Hypotheses: `Connected adj` (any two vertices are joined by a path), `IsGPN adj net`, `∀ a, adj a a = false` and `net.length = edgeCount adj + n - 1`; `steps init net` lists the gates as triples (input, control, output), and `popcount` counts the set bits of a mask.

- `gate_lower_bound`: every network of a connected graph has at least `edgeCount adj + n - 1` gates [1, Lemma 2.2].
- `perfect_odd`: every term in `trace init net` with `popcount ≠ 2` has odd `popcount`.
- `perfect_no_double`: every gate has input or output with `popcount = 2`.
- `perfect_triangle` (with `adj` symmetric): a gate with pair input and pair output has input 2^x + 2^y, control 2^y + 2^z and output 2^x + 2^z for a triangle x, y, z of the graph.
- `perfect_triangle_free` (with `adj` symmetric and triangle-free): `edgeCount adj = n - 1`.
- Supporting: `potential_le` and `tight` (the potential of the proof), `isGPN_reverse` (the reversed network), `perfect_steps`.
- Non-vacuity: `k3_perfect`, `w_perfect`, `p3_perfect` (the hypotheses hold for the triangle, for W with its 21 gates, and for the path on three vertices), `k3Net_pair_gate` (the triangle network has a pair-to-pair gate), `k3Long_double` (a network of 6 gates for the triangle violates the conclusion of `perfect_no_double`), `k3_edges`.

`lean/GraphicParity/Family.lean` proves the characterization for a, b ≥ 3 on top of the parity lemma. `gAdj a b` is G_{a,b} on `Fin (a + b + 1)`, with A = {i < a}, B = {a ≤ i < a + b} and apex a + b.

- `family_bound` (with `0 < a + b`): a perfect network of G_{a,b} gives `a * b + 2 ≤ 2 * (a + b)`.
- `family_three`: for `3 ≤ a ≤ b`, a perfect network of G_{a,b} forces (a, b) = (3, 3) or (3, 4).
- `g33_perfect`, `g34_perfect`: the networks of W (relabelled) and of G_{3,4} above are perfect.
- Non-vacuity: `family_bound_tight` (the hypotheses hold for G_{3,4}, and the bound is attained), `g44_not_perfect` (no network of G_{4,4} is perfect), `g00_perfect` (the hypothesis `0 < a + b` is needed).

Build: `cd lean && lake exe cache get && lake build GraphicParity GraphicParity.Axioms`.

## Scope

The theorem is fully machine-checked in Lean, and the script below checks both parts with asserts. The exhaustive table covers n ≤ 6 only and is a numerical result of the search. Graphs with 7 or more vertices are covered only by W, the corollary and G_{3,4}. The proposition is checked by the script `sim/k1_k34.py` and is not formalized in Lean. The parity lemma, the triangle-free part of its corollary and the characterization for a, b ≥ 3 are machine-checked in Lean. The converse for trees, the first part of the corollary, the general triangle-free bound 2N − 2 and the cases min(a, b) ≤ 2 (taken from [1] via chordality and the ordering above) are a written proof. The script `sim/parity_lemma.py` checks the lemma by exhaustive search over all states of perfect networks of every connected graph with at most 5 vertices, on random perfect networks of small G_{a,b} and on the networks of G_{3,3} and G_{3,4}. For G_{a,b} with n ≥ 9 the result rests on the written proof. The corollary is proved above and checked by the script for two graphs; it is not formalized in Lean.

## Files

- `sim/counterexample.py`: plain Python, no dependencies. Replays the 21 gates and checks all 5040 orderings of W, and checks the corollary for W with a path of 1 or 2 vertices attached (all orderings). `python3 sim/counterexample.py`
- `sim/k1_k34.py`: plain Python, no dependencies. Replays the 26 gates for G_{3,4} and checks all 40320 orderings. `python3 sim/k1_k34.py`
- `sim/parity_lemma.py known random exhaustive 5 pairs`: the parity lemma and its corollary, as described in the scope (about 20 s for `known pairs exhaustive 5`).
- `sim/family_checks.py f0`: the bound of at least n − 1 outputs that are not pairs, by exhaustive search for every connected graph with at most 4 vertices; also the generator of random perfect networks. `sim/family_bound.py`: replay of the networks of G_{3,3} and G_{3,4} (needs networkx). `sim/family_search.c`: search for perfect networks of G_{a,b} with a fixed set of untargeted wires.
- `sim/gpn.c`: exhaustive search for perfect networks. Input lines `n m u1 v1 ...`. Mode argument: 1 = only singleton and pair terms (C1), 2 = wire t always holds x_t (C3), 4 = some wire is never a control (C2), 8 = some wire is never a target. Build with `cc -O2 -o sim/gpn_c sim/gpn.c`.
- `sim/gpn.py`: replay check of a network, and the two tests for perfect cancellation orderings.
- `sim/gpn_run.py n`: perpane against perfect cancellation on all connected graphs with n vertices (networkx graph atlas).
- `sim/ctest.py n`: properties (C1) to (C3) on every perpane connected graph with n vertices.

## References

1. Y. Cao, Y. Lu, J. Nie, X. Sun, G. Tian. Toward minimum graphic parity networks. arXiv:2509.10070 (2025).

## Use of AI

The search, the scripts and this text were developed with Claude Opus 5.5.
