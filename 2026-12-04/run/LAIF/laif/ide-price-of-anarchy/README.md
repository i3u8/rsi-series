# Price of anarchy of instantaneous dynamic equilibria in terms of depth

Posted 2026-12-01.

## Result

| Setting | Previous bound | Our bound | Status |
|---|---|---|---|
| Instantaneous dynamic equilibria (reactive routing on current shortest paths), Vickrey queues, single sink, integer transit times τ_e and capacities ν_e, total inflow U | Makespan and total travel time price of anarchy O(U·τ) with τ = Σ_e τ_e, and Ω(U·log τ) [1] | O(U·(d_max + τ_max)), where d_max is the largest physical distance to the sink and τ_max the longest transit time; for unit transit times O(U·d_max), at most O(U·n), where the previous bound gives O(U·m) | Claim |

The bound depends on the depth of the network instead of its total length. It is never weaker than the bound of
[1], and it is much stronger on wide, shallow networks.

## Model

A network G = (V, E) with one sink t, integer transit times τ_e ≥ 1 and integer capacities ν_e ≥ 1, and the Vickrey
point queue on every edge. Inflow at the sources has total volume U and ends at time θ₀. In an instantaneous dynamic
equilibrium (IDE) flow, each particle enters at every node an edge on a currently shortest path to t, measured by
transit times plus current waiting times. The makespan Θ(f) is the time at which the last particle reaches t, and
Ξ(f) is the total travel time. The price of anarchy compares them with a system optimum, as in [1].

Let d_v be the physical distance from v to t (transit times only), d_max := max_v d_v, τ_max := max_e τ_e and

  D₊ := max(d_max, max_{vw ∈ E} (τ_vw + d_w)) ≤ d_max + τ_max.

Group the nodes into *levels* by their distance. For a level L (all v with d_v = δ) let T be the set of nodes closer
to t, and put c_e := τ_e + 1/(2ν_e) and

  s_L := max { c_e : e enters L from T ∪ L } + max { c_e : e leaves L into T },     W(G) := Σ_L s_L.

Let G' be G with every edge e replaced by a path of τ_e unit edges of capacity ν_e, and W := min(W(G), W(G')).

## Theorem

**Theorem 1.** Every IDE flow in a single-sink network satisfies

  Θ(f) ≤ θ₀ + 2U·W + D₊ + 1/2   and   Ξ(f) ≤ ⌈3U⌉·U·(2D₊ + 1 + W),

with W ≤ Σ_e (τ_e + 1/(2ν_e)) and W ≤ (2 + 1/ν_min)·max(d_max, D₊ − 1). Since a system optimum has makespan at
least θ₀ + 1 and total travel time at least U, the makespan and total travel time prices of anarchy are
O(U·(d_max + τ_max)).

For comparison, [1, Theorem 3.9] gives Θ(f) ≤ θ₀ + 2U Σ_e (τ_e + 1/(2ν_e)) + τ(P_max) + 1/2, with τ(P_max) the
length of a longest path. With unit transit times the new window W is at most (2 + 1/ν_min)·d_max.

## Proof

The proof follows the window argument of [1, Section 3] and changes two steps. Notation and Lemmas 3.1, 3.2, 3.6
and Definition 3.5 (sink-like subgraphs) are those of [1].

**Step 1 (a whole level at once).** Let T = {v : d_v < δ} be sink-like on [θ₁, θ₂] and L the level δ. Put
θ_L := θ₂ − max{c_e : e from L into T} and θ₂' := θ_L − max{c_e : e into L from T ∪ L}. Then T' := T ∪ L is sink-like
on [θ₁, θ₂'].

- *Edges from L into T.* An edge holding volume x < 1/2 at a time θ is empty by θ + τ_e + x/ν_e ≤ θ + c_e
  (Lemma 3.1). So if these edges held 1/2 or more together at some time of [θ₁, θ_L], at least 1/2 would enter T by
  θ₂, against vol_T(θ₁, θ₂) < 1/2. Their volume stays below 1/2 on [θ₁, θ_L], and their content reaches T by θ₂.
- *Nodes of L.* For v ∈ L, every physically shortest v-t path consists of an edge into T and a shortest path inside
  T, since edges inside L are not on shortest paths. Such a path carries less than 1/2 + 1/2 = 1 ≤ τ_Δ ν_min (the
  previous item and Lemma 3.6 for T), so by [2, Lemma 4.4] only edges from L into T on shortest paths are active
  at v on [θ₁, θ_L]. All flow that reaches L in this interval, or starts there, enters these edges, and no new flow
  enters edges from T or L into L.
- *Edges from T ∪ L into L.* If they held 1/2 or more at θ₁, at least 1/2 would reach L by θ₁ + max c_e ≤ θ_L and go
  on into T by θ₂ (previous items), a contradiction. So their content reaches L by θ_L.

Every particle counted in vol_{T'}(θ₁, θ₂') is therefore in T at θ₁ or enters T during [θ₁, θ₂], so
vol_{T'}(θ₁, θ₂') ≤ vol_T(θ₁, θ₂) < 1/2. All shortest paths from nodes of L lie in T', so T' is sink-like.
Starting from T = {t} and adding the levels in order: if the sink receives less than 1/2 during [a, a + W(G)],
the whole graph is sink-like at a.

**Step 2 (after the graph is sink-like).** Let G be sink-like at θ̃. By Lemma 3.6 no flow enters an edge off the
physically shortest paths after θ̃. A particle on such an edge vw at θ̃ finishes it and then follows the acyclic
subgraph H of shortest-path edges from w. Replace each such edge by a fresh copy of it starting at a new node with
no incoming edge. This gives an acyclic network that carries the flow after θ̃, whose longest path to t has length
at most D₊. Lemma 3.2, applied from time θ̃ with volume vol_G(θ̃, θ̃) < 1/2, gives termination before
θ̃ + D₊ + 1/2, and inequality (11) of [1] with τ(P_max) replaced by D₊.

**Counting.** As in the proof of [1, Theorem 3.9], with Step 1 in place of Claim 5 and Step 2 in place of
Corollary 3.7, at most 2U disjoint windows of length W(G) can bring 1/2 or more into the sink, which gives the
makespan bound with W(G), and the partition into ⌈3U⌉ intervals gives the total travel time bound. Splitting each
edge into unit edges of the same capacity does not change the IDE flow, U, θ₀ or D₊, so the bounds hold with
W(G') as well. In G' every level has s_L ≤ 2 + 1/ν_min, and its levels are the distances 1, ..., max(d_max, D₊ − 1).
Finally s_L ≤ Σ of c_e over the edges entering L from T ∪ L and leaving L into T, and every edge is counted at most
once over all levels, so W(G) ≤ Σ_e c_e. ∎

## Checks

`sim/check_depth.py` simulates IDE flows exactly (rational arithmetic, water-filling at the nodes, three
tie-breaking rules) on random single-sink networks with cycles, up to eight nodes, transit times 1 to 5,
capacities 1 to 3 and inflow on [0, θ₀]. It asserts both bounds on W, the makespan and total travel time bounds of
Theorem 1, and the window statement of Step 1 together with Step 2: after every interval [a, a + W(G)] with
a ≥ θ₀ in which the sink receives less than 1/2, the flow terminates before a + D₊ + 1/2.
`python check_depth.py 2 300` checks 900 flows and 905 such windows.

## Files

- `sim/ide_sim.py`: exact IDE simulator (Python 3).
- `sim/check_depth.py`: the checks above.

## References

1. L. Graf, T. Harks. The price of anarchy for instantaneous dynamic equilibria. Mathematics of Operations
   Research 48(4) (2023). arXiv:2007.07794.
2. L. Graf, T. Harks, L. Sering. Dynamic flows with adaptive route choice. Mathematical Programming.
   arXiv:1811.07381.

## Use of AI

Claude Opus 5.5 was used to develop the proofs, write the code, and draft this text.
