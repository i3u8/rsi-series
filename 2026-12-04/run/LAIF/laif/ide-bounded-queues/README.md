# Bounded queues of instantaneous dynamic equilibria under constant inflow

Posted 2026-11-30.

## Result

| Setting | Previous result | Our result | Status |
|---|---|---|---|
| Instantaneous dynamic equilibria (reactive routing on current shortest paths), Vickrey queues, single sink, constant inflow lasting for ever | A steady state need not be reached; whether queue lengths stay bounded when the inflow is at most the minimum cut capacity is stated as open in [2] | Bounded: if the inflow is strictly below the minimum cut capacity, there is a constant B such that every such equilibrium holds at most B volume at all times, on every single-sink network, with cycles and several sources allowed (Theorem 1). At the minimum cut capacity the volume grows sublinearly and the sink receives the full inflow in the long run (Theorem 2), and it stays bounded, with an explicit bound, on every network of parallel paths, which includes the cycling instance of [2] (Theorem 3), and on every chain of such blocks in series, where blocks with a larger minimum cut may be arbitrary (Theorem 4). More generally it stays bounded on every network built from such blocks by series composition and by fans, in which parallel paths from the source merge in groups and each group continues through such a network (Theorem 5), and on free trees, where the paths may branch behind edges of capacity at least κ (Theorem 6), and on trees whose branches sit behind edges that can queue, provided these segments are strictly loose and all queueing segments and leaves are simple (bottleneck on the first edge), at depth 2 (Theorem 6b), at any depth with one such segment per route (Theorem 6c), and with several under explicit capacity conditions (Theorem 6d) | Claim |

## Model

The flow-over-time model of [1]. A directed graph has a sink t; edge e has a transit time τ_e > 0 and a
capacity ν_e > 0, and a point queue at its tail that is served at rate ν_e. Constant inflow rates u_v enter at
the nodes for ever. The current travel time of e is c_e = τ_e + q_e/ν_e, where q_e is its queue, and the labels
ℓ_t = 0, ℓ_v = min_{e = vw} (c_e + ℓ_w) are the current shortest travel times to t. A flow is an instantaneous
dynamic equilibrium (IDE) if, at every time, flow enters an edge only when the edge lies on a currently
shortest path, i.e. ℓ_v = c_e + ℓ_w. Particles thus react to the queues they see now, as a distributed router
that measures current delays does, instead of anticipating future queues as in a dynamic (Nash) equilibrium.

For one source s with rate u and minimum s-t cut capacity κ, the strict cut condition is u < κ and the weak one
is u ≤ κ; with several sources the conditions ask that every cut separating some inflow from t have capacity
above (strict) or at least (weak) the inflow on its far side.

For dynamic equilibria, queues stay bounded and a steady state is reached in finite time when u ≤ κ [3]. For
IDE, a steady state need not be reached: [2] gives a network with u = κ in which the flow cycles for ever,
with queues that grow in every cycle but stay below 3, and asks whether queue lengths stay bounded in general.

## Theorems

**Theorem 1 (bounded queues below the minimum cut).** On every single-sink network with constant inflow rates
that satisfy the strict cut condition (one source: u < κ) there is a constant B, depending only on the network
and the rates, such that every IDE flow holds total volume at most B at every time. In particular all queues of
all IDE flows are bounded by B.

**Theorem 2 (at the minimum cut).** Under the weak cut condition (one source: u ≤ κ) every IDE flow holds volume
o(θ) at time θ: queues grow sublinearly, and the long-run rate into the sink equals the total inflow.

**Theorem 3 (parallel paths at the minimum cut).** If the network consists of m internally disjoint s-t paths
and u = κ, every IDE flow holds volume at most an explicit constant B(m, τ, ν) at all times, and the volume is
non-decreasing, so it converges. The network of Theorem 4.5 of [2], whose IDE never becomes periodic, is of this
kind (B = 94 there; in the exact simulation the volume stays below 8).

**Theorem 4 (chains at the minimum cut).** Let the network be a chain of blocks in series, s = w_0, w_1, …,
w_r = t, where every s-t path passes w_1, …, w_{r−1} in order and block i lies between w_{i−1} and w_i. Let u = κ
and let every block whose own minimum cut equals κ be a network of parallel paths; the other blocks are arbitrary
(cycles allowed). Then every IDE flow holds bounded volume at all times. The bound is explicit when every block has
minimum cut κ. The proof extends Theorems 1 and 3 to inflows that stay within a bounded distance of a constant rate
(Theorems 1a and 3a in [PROOFS.md](PROOFS.md)) and feeds each block the outflow of the one before.

**Theorem 3b (parallel paths with pausing inflow).** On a network of parallel paths with minimum cut κ, let the
inflow at the source have a bounded rate and satisfy only G(b) − G(a) ≤ κ(b − a) + C over every window, so that it
may pause for arbitrarily long. Then every IDE flow from the empty network holds at most an explicit constant
B3b(m, τ, ν, ḡ, C) at all times, where ḡ bounds the inflow rate. The proof works at times of record volume and does not need the bound of the volume
by the source label used for Theorem 3; with constant inflow κ it gives a second proof of Theorem 3.

**Theorem 5 (fans at the minimum cut).** Call a network window-stable at rate r if for every bound ḡ on the inflow
rate and every C there is one constant that bounds the volume of every IDE flow from the empty network whose inflow
satisfies G(b) − G(a) ≤ r(b − a) + C over every window. Networks of parallel paths with minimum cut at least r and
networks with minimum cut above r are window-stable at rate r, and so are series compositions of networks that are
window-stable at rate r, and *fans*: m internally disjoint paths from the source whose end nodes w_1, …, w_k are
each followed by a network R_j to the sink (disjoint except at the sink) that has minimum cut at least the sum κ_j
of the bottlenecks of the paths ending at w_j and is window-stable at rate κ_j; a fan is window-stable at every
rate up to the sum of the bottlenecks of its paths. The
construction may be applied recursively. If u = κ, every IDE flow on such a network has bounded volume. The paths
feed each R_j at a rate of at most κ_j, so R_j stays bounded and only shifts the labels the source sees by a bounded
amount, which the proof of Theorem 3b absorbs.

**Theorem 6 (free trees).** The paths of a fan may branch on the way. In an out-tree of paths from the source in
which every path that leads to a branching node has bottleneck at least the largest inflow rate (κ for constant
inflow), those paths never hold a queue and act as fixed delays. With u = κ, the sum of the bottlenecks of the final
paths, every IDE flow has volume at most an explicit constant, and Theorem 5 holds with such trees in place of the
paths of a fan. This covers a block of minimum cut below the capacity of the edge before it, for example an edge of
capacity 3 into two paths with minimum cut 2, beside a path of bottleneck 1, at u = 3.

**Theorem 6b (depth-2 trees whose inner segments can queue).** At u = κ the volume also stays bounded on trees of
depth 2 whose inner segments have a bottleneck below κ, so that they can hold queues, provided each inner bottleneck
is larger than the sum of the leaf bottlenecks below it and every segment has its smallest capacity on its first
edge (single edges qualify). The key step bounds how long an inner segment can drain into its leaves after it was
last chosen: two potentials, one per root route, never decrease, and while a drain lasts they must stay under a line
of slope −1, so the routes absorb only a bounded amount while the source keeps sending at rate κ.

**Theorem 6c (any depth, one queueing segment per route).** The depth restriction of Theorem 6b can be dropped when
every route from the source to a leaf passes at most one inner segment that can queue. Inner segments whose
capacity is at least the largest rate that can reach them never queue and act as fixed delays; the others must be
simple and strictly loose, and the leaves simple. Then the volume stays bounded at u = κ on trees of any depth. The
proof replaces the derivative bounds of Theorem 6b by integrated ones, which tolerate the transit times of the inner
segments.

**Theorem 6d (several queueing segments on a route).** The restriction to one queueing segment per route can be
replaced by two explicit conditions on the capacities: every queueing segment is wider than the combined route
capacity β of its children (defined in Section 15), and a product of rate ratios along the routes, weighted by the slack 1 − κ/S of the
root routes, stays below 1. Under these conditions the volume stays bounded at u = κ on trees of any depth with
any number of queueing segments per route. The conditions hold automatically in the class of Theorem 6c.

**Proposition 7 (no steady state below the minimum cut).** Bounded queues do not mean that the flow settles. On the
network of [2] with u = 3/2 < κ = 2 the IDE flow (computed by water-filling, which has no free choice there) becomes periodic with period 4 and never reaches a steady state, and
with u = 9/5 it never even becomes periodic: its queues converge to a periodic orbit of length 18/5, getting closer
by the factor 4/9 per cycle. In [2] the absence of a periodic state is shown for u = κ.

**Proposition 8 (several sinks, one bottleneck layer).** With several commodities, each with its own source and
sink, all sharing the FIFO queues, let the inflow be strictly feasible: some static multicommodity flow uses at
most a fraction 1 − ε of every capacity. If every route crosses exactly one layer of bottleneck edges, between access
and exit edges that are wide enough never to queue, then every IDE flow has bounded volume. This covers several
origin-destination pairs that share a pool of parallel links. The proof shows that Σ_e q_e²/(2ν_e) decreases at rate
at least ε times the volume in the fluid limit.

The bound B of Theorem 1 is not explicit. For general networks with u = κ, Theorem 2 gives sublinear growth.

## Proof sketch

1. **Fluid limit.** If volumes were unbounded, rescale time and volume by a factor M around the first time the
   volume reaches M. All rates are bounded, so by the Arzelà-Ascoli theorem a subsequence converges as M → ∞.
   The limit is a *fluid IDE*: the same model with all transit times zero, in which an edge that is strictly
   longer than a shortest path receives no flow. Being inactive is an open condition, so it survives the limit.
2. **Drift.** In a fluid IDE let Z be the set of nodes with fluid label 0. For almost every time the rate into
   the sink equals the inflow inside Z plus the capacities of all queued edges that end in Z. Every edge that
   enters Z from outside carries a queue, so these edges contain a cut. Under the strict cut condition the
   volume therefore falls at rate at least min(κ − u, ν_min) whenever it is positive.
3. **Contradiction.** The rescaled volume equals 1 at time 0 and is at most 1 just before, yet it falls at a
   positive rate on that window.

Theorem 2 follows from the same drift bound with the weak cut condition: the fluid limit of V(θ)/θ is a
non-negative function that starts at 0 and never increases while positive. Full proofs: [PROOFS.md](PROOFS.md).

## Checks

- `sim/ide_sim.py` is an exact event-driven simulator in rational arithmetic. In every phase it distributes the
  inflow of each node over the currently shortest edges by water-filling and asserts all IDE conditions. It
  reproduces Figure 4 and Table 1 of [2] for k = 0 to 13, with all queues below 3 (`python ide_sim.py`).
- `sim/check_fluid.py` checks the drift of Lemma 2 at finite scale. From large random initial queues with u < κ,
  on acyclic and cyclic random networks, the volume falls at rate δ = min(κ − u, ν_min) up to a start-up
  constant; the smallest observed ratio of rate to δ on 300 instances is 0.97 (`python check_fluid.py 1 300`).
  The script also asserts that from the empty network the largest queue volume on [200, 400] is at most 5% above
  that on [0, 200].
- `sim/check_bounded_lt.py` runs 347 random networks (acyclic and cyclic) from the empty network with u equal to
  1/2, 3/4, 9/10 and 99/100 of κ and asserts that the largest queue on [960, 1920] is at most 5/4 of the largest
  queue on [0, 960] (`python check_bounded_lt.py 1 400`).
- `sim/check_parallel.py` asserts every step of the proof of Theorem 3 at all phase boundaries of exact
  simulations: the instance of [2] and 300 random networks of 2 to 4 parallel paths, with three tie-breaking rules
  (`python check_parallel.py 1 300`; the largest ratio of volume to B is 0.21).
- **Lean** (`lean/`, Lean 4 with Mathlib, standard axioms only, `lean/axioms.txt`): the pointwise core of Lemma 2.
  `IdeDrift.sink_rate` takes the rate facts of a fluid IDE at one time point (flow conservation, a queued edge
  departs at capacity, an edge without queue passes its inflow on, edges leaving the label-0 set Z other than
  unqueued edges inside Z receive nothing, edges entering Z are queued) and proves that the rate into the sink is
  the inflow inside Z plus the capacities of the queued edges ending in Z. `drift_eq` and `drift_le` give the
  volume drift and the bound by minus the cut slack. `drift_le_nonvacuous` shows that all hypotheses of
  `drift_le` hold together on a two-node network with a strictly negative drift.
  `IdeDrift/Tree.lean` checks the inequality steps of Theorems 6b to 6d (Sections 13 to 15 of PROOFS.md), with the
  facts about the flow at single time points (activity of a fed segment, Lipschitz bounds of labels, the timing of a
  simple segment, queue dynamics) as hypotheses on real numbers: the node step (`node_step`, through
  `exists_ratio_ge`) and the segment steps (`queue_out_ge`, `segment_step`, `delay_step`) of Lemma R*, Lemma Ab
  (`absorption`) and Lemma Ab' (`ab_pin`), Lemma TT (`travel_time`, `travel_gap`), Lemma TT* (`travel_time_star`, by
  induction along the route), Lemma TT2 (`tt2_solve`) and the last step of Lemma OLB (`olb_drain`). The theorems
  `node_step_nonvacuous`, `segment_step_nonvacuous`, `absorption_nonvacuous` and `travel_time_star_nonvacuous`
  instantiate all hypotheses of the four main steps at concrete values where each bound holds with equality.
- `sim/check_chain.py` simulates 300 random chains of 2 to 4 blocks (parallel-path blocks and Wheatstone blocks)
  exactly from the empty network. At every phase boundary it asserts that the labels split block by block as in
  the proof of Theorem 4 and that block inflow rates obey their bound, and it asserts the bound of Theorem 3a for
  every block with minimum cut κ (`python check_chain.py 1 300 400`; the largest ratio of block volume to bound is
  0.33, and the peak volume on [200, 400] is at most 1.4% above that on [0, 200]).
- `sim/check_window.py` asserts every step of the proof of Theorem 3b on exact simulations of 2 and 3 parallel paths
  whose inflow is on at the largest rate up to ḡ that the window bound allows, and switches on by a coin flip, only
  when a single first edge is active, or only when the source label is small (`python check_window.py 11 8 400`;
  38445 instances of the drain inequality of Lemma Y).
- `sim/check_fan.py` simulates 300 random fans exactly from the empty network with u = κ (2 to 4 paths, one or two
  groups, each followed by a chain of one or two blocks) and asserts at every phase boundary the label decomposition
  of each block after a group, the bound κ_j on the rate into w_j, the bound B3b(Λ) on the volume of the paths with Λ
  the largest observed label of a w_j, and B3b for every tight block after a group (`python check_fan.py 1 300 400`;
  the largest ratio of volume to bound is 0.33). The blocks after a group are parallel-path networks.
- `sim/check_tree.py` simulates the example of Theorem 6 and random free trees of depth up to 3 exactly from the
  empty network and asserts that the paths before a branching node never queue, the chain inequality of the proof,
  the inequality that bounds the last-fed path, and the bound of Theorem 6 (`python check_tree.py 1 40 300 3`).
- `sim/check_depth2.py` simulates random depth-2 trees of Theorem 6b with queueing inner segments exactly from the
  empty network and asserts the two monotone potentials and the drain and label bounds of the proof at every phase
  start (`python check_depth2.py 11 10 150`).
- `sim/check_depth3.py` simulates random depth-3 trees of Theorems 6c and 6d exactly and asserts the integrated
  potentials, the absorption inequality at the source, the travel-time inequalities and the segment bound of their
  proofs (`python check_depth3.py 3 6 150`).
- `sim/check_aperiodic.py` proves Proposition 7 by exact computation. One cycle of the flow at u = 9/5 is simulated in
  arithmetic that is affine in a parameter ε, for all ε in (0, 1] at once, and shown to map the state S(ε) to S(4ε/9).
- `sim/check_multisink.py` approximates IDE with several sinks in discrete time on 40 random instances of
  Proposition 8 and asserts the decrease of the potential of the proof, draining within its time bound, and bounded
  volume from the empty network (`python check_multisink.py 2 40`).
- **Not formalized:** the fluid limit (Lemma 1), the derivation of the pointwise rate facts for a fluid IDE, the
  derivation of the flow facts that enter `Tree.lean` as hypotheses, and the record argument of Theorem 3b.
  Theorems 1 to 6, Theorems 6b to 6d and Proposition 8 are written proofs, with the Lean parts above; Proposition 7
  is computer-assisted.
- A remark in [PROOFS.md](PROOFS.md) notes one entry of Table 1 of [2] that appears to differ from the value
  forced by the neighbouring rows.

## Files

- `PROOFS.md`: model, fluid limit (Lemma 1), drift (Lemma 2), proofs of Theorems 1 to 6 (with Theorems 1a, 3a, 3b, 6b to 6d and Lemma W) and of Propositions 7 and 8.
- `lean/IdeDrift/Drift.lean`: the drift identity and bound of Lemma 2; `lean/IdeDrift/Tree.lean`: the inequality steps of Theorems 6b to 6d; `lean/IdeDrift/Axioms.lean`, `lean/axioms.txt`.
- `sim/ide_sim.py`, `sim/instances.py`, `sim/check_fluid.py`, `sim/check_bounded_lt.py`, `sim/check_parallel.py`, `sim/check_chain.py`, `sim/check_window.py`, `sim/check_fan.py`, `sim/check_tree.py`, `sim/check_depth2.py`, `sim/check_depth3.py`, `sim/check_aperiodic.py`, `sim/check_multisink.py` (Python 3, networkx; the last also numpy and scipy).

## References

1. L. Graf, T. Harks, L. Sering. Dynamic flows with adaptive route choice. Mathematical Programming.
   arXiv:1811.07381.
2. L. Graf, T. Harks. A finite time combinatorial algorithm for instantaneous dynamic equilibrium flows.
   Mathematical Programming. arXiv:2007.07808.
3. R. Cominetti, J. Correa, N. Olver. Long term behavior of dynamic equilibria in fluid queuing networks.
   Operations Research, 2022. arXiv:2112.10412.

## Use of AI

Claude Opus 5.5 and Claude Fable 5.2 were used to develop the proofs, write the code, and draft this text.
