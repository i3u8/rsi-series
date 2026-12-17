# Proofs

This page proves Lemma 3 and Theorems 2 and 5 of the [README](README.md). Theorem 3 is computer-assisted; its method is
in [sim/CERT.md](sim/CERT.md).

## 1. Model

A finite directed acyclic graph has junctions V and links L; link l runs from σ(l) to τ(l), and entry links
r ∈ R have no tail. I_v and O_v are the links into and out of v; a junction without out-links is a sink, and every
link reaches a sink. Link l holds x_l ∈ [0, x̄_l]. Its demand φ_l is strictly increasing and Lipschitz with
φ_l(0) = 0, its supply s_l is strictly decreasing and Lipschitz with s_l(x̄_l) = 0, and they cross at the
critical density x^crit_l, where both equal the capacity Φcrit_l. Splits β_l > 0 are given for non-entry links,
the same for every in-link of σ(l), with Σ_{l∈O_v} β_l ≤ 1. Write

- D_v(x) = Σ_{k∈I_v} φ_k(x_k), m_v(x) = min_{l∈O_v} s_l(x_l)/β_l (m_v = ∞ at a sink), y_v = min(D_v, m_v);
- out_k = φ_k(x_k) y_v / D_v for k ∈ I_v (out_k = φ_k(x_k) if D_v = 0);
- in_l = β_l y_{σ(l)} for non-entry l, in_r = min(d_r, s_r(x_r)) for entries, with constants d_r ≥ 0;
- ẋ_l = F_l(x) = in_l − out_l.

The equilibrium flows are f^e_r = d_r and f^e_l = β_l F^e_{σ(l)} with F^e_v = Σ_{k∈I_v} f^e_k. The demand is
strictly feasible if f^e_l < Φcrit_l for every l; then x^e_l = φ_l^{-1}(f^e_l) < x^crit_l is the free-flow
equilibrium. ξ_l > x^crit_l denotes the density with s_l(ξ_l) = f^e_l; a link with x_l ≥ ξ_l is heavy.

## 2. Basic facts

**Lemma 1.** F is Lipschitz on the box B = Π_l [0, x̄_l], and B is forward invariant.

*Proof.* out_k = g(φ_k, D_v, m_v) with g(a, D, m) = a min(1, m/D) on 0 ≤ a ≤ D; g is continuous, positively
homogeneous and piecewise smooth with partial derivatives bounded by 1, hence Lipschitz, and its arguments are
Lipschitz in x. The inflows are minima of Lipschitz functions. At x_l = 0 the outflow is 0 and the inflow is at
least 0. At x_l = x̄_l the inflow is at most s_l(x̄_l) = 0, since β_l y_{σ(l)} ≤ β_l m_{σ(l)} ≤ s_l(x_l).
Nagumo's condition gives invariance. ∎

So every trajectory has a non-empty, compact, invariant ω-limit set.

**Lemma 2 (backward argument).** Let x be a solution in B defined for all t ∈ ℝ, l a link, c > 0 and a a level
with ẋ_l ≤ −c whenever x_l ≥ a. Then x_l(t) ≤ a for all t. The same holds with all inequalities reversed.

*Proof.* If x_l(0) > a, then going backward in time x_l stays above a and grows at rate at least c, so it
leaves the bounded box. ∎

**Lemma 3.** x^e is the only equilibrium in B.

*Proof.* Let x be an equilibrium and g_k = out_k(x) = in_k(x). Then g_r ≤ d_r on entries and
g_l = β_l Σ_{k∈I_{σ(l)}} g_k, so g ≤ f^e by induction in topological order. Now show x_k ≤ x^e_k for k ∈ I_v by
induction in reverse topological order. If it holds for all out-links l of v, then
s_l(x_l) ≥ s_l(x^e_l) > Φcrit_l > f^e_l, so m_v > F^e_v ≥ Σ_{k∈I_v} g_k = y_v. Hence y_v = D_v,
φ_k(x_k) = g_k ≤ f^e_k and x_k ≤ x^e_k. So x ≤ x^e, every entry has s_r(x_r) > d_r and in_r = d_r, and
g = f^e, which gives φ_k(x_k) = f^e_k for every k. ∎

## 3. Theorem 2: a Lyapunov certificate

Assume f^e_k > 0 for every link. Let r_k(x_k) = φ_k(x_k)/f^e_k, which is strictly increasing with
r_k(x^e_k) = 1, and h_k = r_k(ξ_k) > 1. Let e_k = out_k − f^e_k and E_v = y_v − F^e_v = Σ_{k∈I_v} e_k.

**Prices.** For every junction v let P_v be a non-decreasing step function on (0, ∞) with finitely many jumps,
negative on (0, 1) and positive on (1, ∞). All in-links of v use it: p_k = P_{τ(k)}(r_k(x_k)). Let
G_k(x) = ∫_{x^e_k}^{x} P_{τ(k)}(r_k(s)) ds, which is convex, non-negative and zero only at x^e_k, and
L(x) = Σ_k G_k(x_k).

**Conditions**, for every junction v that is not a sink:

- (i) Σ_{l∈O_v} β_l P_{τ(l)}(h_l −) < P_v(1+);
- (ii) Σ_{l∈O_v} β_l P_{τ(l)}(0+) > P_v(1−);
- (iii) for every l ∈ O_v: β_l P_{τ(l)}(h_l +) + Σ_{l'∈O_v, l'≠l} β_{l'} P_{τ(l')}(0+) > sup P_v.

**Theorem 2.** If (i), (ii) and (iii) hold, then L does not increase along any trajectory, and every trajectory
converges to x^e. The same holds for splits β_l(t) that are continuous, positive, node-level, with
Σ_{l∈O_v} β_l(t) ≤ 1 and β_l(t) → β*_l > 0, when (i), (ii) and (iii) hold for the limit splits β*.

*Proof.* (1) L is Lipschitz, so L(x(t)) is absolutely continuous, and for almost every t its derivative is
Σ_k p_k F_k(x), where at a jump of a price any value of p_k between the two one-sided limits may be used (on the
set of times where x_k sits at a jump point, ẋ_k = 0 almost everywhere). So it suffices to show
Σ_k p_k F_k(x) ≤ 0 at every state and for every such choice.

(2) Since in_l − f^e_l = β_l E_{σ(l)} for non-entry l,

    Σ_k p_k F_k = Σ_{r∈R} p_r (in_r − d_r) + Σ_v T_v,   T_v = q_v E_v − Σ_{k∈I_v} p_k e_k,
    q_v = Σ_{l∈O_v} β_l p_l   (q_v = 0 at a sink).

The entry terms are at most 0: in_r < d_r forces s_r(x_r) < d_r < Φcrit_r, so x_r > x^e_r and p_r > 0.

(3) Let λ = D_v / y_v ≥ 1 (λ = 1 if D_v = 0, λ = ∞ if y_v = 0 < D_v). Then e_k = f^e_k (r_k/λ − 1), so
e_k > 0 exactly when r_k > λ. For any P° between the one-sided limits of P_v at λ (P° = sup P_v if λ = ∞),
monotonicity of P_v gives (p_k − P°) e_k ≥ 0 for every k ∈ I_v, hence

    T_v = (q_v − P°) E_v − Σ_k (p_k − P°) e_k ≤ (q_v − P°) E_v.

(4) At a sink take P° = 0; then T_v = −Σ_k p_k e_k ≤ 0, with equality only if x_k = x^e_k for all k ∈ I_v.
Otherwise:
- if E_v > 0, then m_v ≥ y_v > F^e_v, so every out-link has s_l(x_l) > f^e_l, hence r_l < h_l and
  p_l ≤ P_{τ(l)}(h_l −). By (i), q_v < P_v(1+) ≤ P_v(λ+) =: P°, and T_v < 0;
- if E_v < 0 and y_v = D_v, then λ = 1; with P° = P_v(1−), (ii) gives q_v > P°, and T_v < 0;
- if E_v < 0 and y_v = m_v < D_v, the binding out-link l* has s_{l*}(x_{l*}) = β_{l*} m_v < f^e_{l*}, so it is
  heavy and p_{l*} ≥ P_{τ(l*)}(h_{l*} +); the other out-links have p_l ≥ P_{τ(l)}(0+). By (iii), q_v > sup P_v ≥ P°,
  and T_v < 0;
- if E_v = 0, then T_v ≤ 0.

So Σ_k p_k F_k ≤ 0 everywhere, with equality only if E_v = 0 at every junction that is not a sink and every link
into a sink sits at x^e.

(5) L is non-increasing and bounded below, so it is constant on the ω-limit set K of a trajectory. Along a
solution in K defined for all t, the derivative of L vanishes almost everywhere, so by (4) and continuity
E_v = 0 at every non-sink junction and x_k = x^e_k for every link into a sink, at all times. In reverse
topological order: if all out-links of a non-sink junction v sit at x^e, then m_v > F^e_v = y_v, so y_v = D_v,
out_k = φ_k(x_k) for k ∈ I_v, in_k = f^e_k for non-entry k (E = 0 at the tail) and in_r = min(d_r, s_r(x_r))
for entries. Then ẋ_k ≤ −c(a) < 0 where x_k ≥ a > x^e_k and ẋ_k ≥ c(a) > 0 where x_k ≤ a < x^e_k (for an entry,
s_r(x_r) > Φcrit_r > d_r below x^e_r), and Lemma 2 gives x_k ≡ x^e_k. So K = {x^e}. Any compact invariant set K' is also {x^e}: for a solution in K' defined for all t,
L is constant on its α- and ω-limit sets, which are both {x^e}, so L ≡ 0 and the solution is x^e.

(6) Converging splits. The vector field F(x; β) is continuous on B × {β : β_l ≥ β*_l/2} and Lipschitz in x
uniformly there, so F(x; β(t)) → F(x; β*) uniformly on B. Take t_n → ∞ with x(t_n) → p. By the Arzelà-Ascoli
theorem the shifted solutions x(t_n + ·) converge locally uniformly on ℝ, along a subsequence, to a solution of
the system with splits β* through p that stays in the ω-limit set. So the ω-limit set is compact and invariant
for the limit system, and by (5) it is {x^e}. ∎

**Proposition 2a (polytrees).** If the undirected graph of the non-entry links has no cycle, the conditions
(i), (ii) and (iii) can be satisfied.

*Proof.* Take P_v = −a_v on (0, 1) with a_v = 1 at sinks and a_v = 1 + Σ_{l∈O_v} β_l a_{τ(l)} otherwise; this gives
(ii). Order the in-links of v by h and let c^v_0 ≤ c^v_1 ≤ … ≤ c^v_{m_v} be the values of P_v on (1, ∞) between
consecutive jumps, where i(l) is the position of l among the in-links of its head, so that P(h_l −) = c_{i(l)−1}
and P(h_l +) = c_{i(l)}. Conditions (i) and (iii) follow from the per-link conditions, for each non-entry link
l from u to w:

    (L1) c^u_0 > |O_u| β_l c^w_{i(l)−1},    (L2) c^w_{i(l)} > (c^u_{m_u} + A_u)/β_l,   A_u = Σ_{l'∈O_u} β_{l'} a_{τ(l')}.

Each bounds one level from below by an increasing affine function of another. Write x ≺ y if y is bounded below
through x, including c^v_j ≺ c^v_{j+1}. If ≺ has no cycle, the levels can be assigned in a topological order of
≺, each larger than all its lower bounds. A polytree has no parallel links, and on a polytree there is no
≺-chain from a level c^v_j with j ≥ i to a level c^v_{j'} with j' ≤ i − 1 of the same junction. Take a shortest
such chain over all (v, i); it does not revisit v, so it leaves v along one link and, the graph being a tree,
returns along the same link. Through a link u_j → v into v it leaves from c^v_{j−1}, so j − 1 ≥ i, and returns at
c^v_j, which is not below i. Through a link v → w out of v it enters w at c^w_{i(l)} and must leave w from
c^w_{i(l)−1}, which gives a shorter chain of the forbidden kind at w. A cycle of ≺ through a single junction is an
excursion of this kind, so ≺ has no cycle. ∎

The conditions are a finite system of strict linear inequalities in the levels of the P_v. The script
`sim/certE.py` solves it by linear programming and verifies every inequality in rational arithmetic, with
the coefficients taken exactly from the floating-point data.

## 4. Theorem 3: crossed diverges

The network, the data and the statement are in the README; the proof, a tube of time-dependent boxes with
outward-rounded interval arithmetic and the mirror symmetry of the network, is in
[sim/CERT.md](sim/CERT.md), and `sim/certify.py` runs it (about 75 s on one core, prints PASS).
The certified set S is forward invariant and keeps max(x_{e1}, x_{e2}) > 1, while x^e_{e1} = x^e_{e2} =
ln(6/5) < 0.1824. By Lemma 3, trajectories in S do not approach any equilibrium. `sim/cex.py` integrates the
system from x^e with a full first entry and asserts the periodic behaviour described in the README.

## 5. Theorem 5: proportional diamonds

**Setting.** A chain of entry-side links e_1 → … → e_n ends at junction u (n ≥ 1, demand d on e_1, every other
link of the chain receives the throughput of its tail junction); links 1, …, k run from u to v with splits
β_i > 0, Σ_i β_i = 1; one link c runs from v to a sink. The demand is strictly feasible. The bundle links have
proportional demand curves: φ_i(x) = β_i ψ(x/β_i) for one strictly increasing Lipschitz ψ with ψ(0) = 0. The
supplies, and all curves on the chain and on c, are arbitrary within the model.

**Theorem 5.** Every trajectory converges to x^e.

*Notation.* u_i = x_i/β_i (content per unit split), z_i = φ_i(x_i)/β_i = ψ(u_i), S_i = s_i(x_i)/β_i,
D = Σ_i φ_i(x_i) = Σ_i β_i z_i, y = y_u = min(φ_{e_n}(x_{e_n}), min_i S_i), r = min(1, s_c(x_c)/D) (r = 1 if
D = 0), I_1 = min(d, s_{e_1}(x_{e_1})), Q = Σ_l x_{e_l}. All bundle links share u^e := ψ^{-1}(d), and
x^e_i = β_i u^e. Since every junction of the chain passes its whole throughput to the next link, the inner flows
cancel in Q, and

  Q' = I_1 − y,   u_i' = y − r z_i,   x_c' = r D − φ_c(x_c).

Adding the first two equations gives the identity

  (Q + u_i)' = I_1 − r z_i   for every i:                                                        (5.1)

the throughput y of u, which carries the whole first-in first-out coupling, drops out, because every bundle link
receives the same inflow per unit split.

Let K be the ω-limit set of a trajectory. It is compact and invariant (Lemma 1), so through every point of K
runs a solution defined for all t ∈ ℝ that stays in K; Lemma 2 applies to it.

**Step 0 (a priori bounds on K).** (a) x_{e_l} ≥ x^e_{e_l} for every l. (b) x_c ≤ x^crit_c, so s_c(x_c) ≥ Φcrit_c > d.
(c) max_i u_i ≥ u^e.

(a) By induction along the chain. Let a < x^e_{e_1}. When x_{e_1} ≤ a, the supply of e_1 exceeds its capacity,
which exceeds d, so its inflow is d, and its outflow is at most φ_{e_1}(a) < d; Lemma 2 (reversed) gives
x_{e_1} ≥ a on K, and a was arbitrary. For l ≥ 2, on K the link e_{l−1} has demand at least d; when
x_{e_l} ≤ a < x^e_{e_l} the inflow of e_l is min(φ_{e_{l−1}}, s_{e_l}) ≥ d and its outflow at most φ_{e_l}(a) < d.
(b) When x_c ≥ a > x^crit_c, the outflow φ_c(x_c) ≥ φ_c(a) exceeds the capacity, and the inflow rD ≤ s_c(x_c) ≤
s_c(a) is below it; Lemma 2. (c) Let m_0 = min_K max_i u_i be attained at p and suppose m_0 < a < u^e. While
max_i u_i ≤ a: every z_j ≤ ψ(a) < d, so D < d < s_c and r = 1; every bundle link is below x^e_j < x^crit_j, so
S_j > Φcrit_j/β_j > d; with (a), φ_{e_n} ≥ d, hence y ≥ d and u_j' ≥ d − ψ(a) > 0 for all j. Along the solution
through p, max_i u_i was then smaller than m_0 shortly before time 0, a contradiction.

**Step 1 (the leader).** At a point of K let i maximize u_i (equivalently z_i, since ψ is increasing and all
bundle links share u^e). Then r z_i ≥ d ≥ I_1, and r z_i > d if u_i > u^e. Indeed D = Σ_j β_j ψ(u_j) ≤ ψ(u_i) = z_i.
If u_i = u^e, all z_j ≤ d, D ≤ d < s_c, r = 1 and r z_i = d. If u_i > u^e then z_i > d; if r = 1, r z_i = z_i > d,
and if r < 1, r z_i = s_c z_i/D ≥ s_c > d by Step 0(b).

**Step 2.** G = Q + max_i u_i is non-increasing along every solution in K: it is the maximum of the C¹ functions
Q + u_i, its right derivative is the largest derivative among the active ones, and each of them is
I_1 − r z_i ≤ 0 by (5.1) and Step 1.

**Step 3.** Let G* = max_K G, attained at p. Along the solution through p, G ≥ G* for t ≤ 0 by Step 2, so
G ≡ G* on (−∞, 0], and at each such time some active i has I_1 = r z_i. By Step 1, u_i = u^e and I_1 = d; so
max_j u_j = u^e, every z_j ≤ d, r = 1, every bundle link is below its critical density and min_j S_j > d. Then Q
is constant, so y = I_1 = d, and y = min(φ_{e_n}, min_j S_j) forces φ_{e_n}(x_{e_n}) = d, i.e. x_{e_n} = x^e_{e_n}
for all t ≤ 0. Then x_{e_n}' = 0 gives inflow d into e_n, and since s_{e_n}(x^e_{e_n}) > d, φ_{e_{n−1}} = d; going up
the chain, every x_{e_l} = x^e_{e_l}. Hence G* = Q^e + u^e.

**Step 4 (K = {x^e}).** On K, G ≥ Q^e + u^e by Step 0(a),(c) and G ≤ G* = Q^e + u^e. So Q ≡ Q^e with every term
at least its equilibrium value, i.e. the chain is at x^e, and max_j u_j ≡ u^e. As in Step 3, r = 1 and y = d on
K, so u_j' = d − ψ(u_j) ≥ 0. At a point of K where u_j is minimal, the solution through it has u_j non-decreasing,
so u_j is constant for t ≤ 0 and ψ(u_j) = d there; hence u_j ≡ u^e on K. Finally x_c' = d − φ_c(x_c) on K, and
Lemma 2 in both directions gives x_c ≡ x^e_c. So K = {x^e}, and every trajectory converges to x^e. ∎

`sim/diamond.py` checks (5.1) and Step 1 at random states of random proportional diamonds with chains, and the
convergence from several initial states.
