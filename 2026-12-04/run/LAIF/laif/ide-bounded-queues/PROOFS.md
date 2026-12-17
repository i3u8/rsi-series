# Proofs

This page proves Theorems 1 to 6, Theorems 6b to 6d and Propositions 7 and 8 of the [README](README.md). Model and notation follow [1] and [2] of the README
(Vickrey point queues, single sink).

## 1. Setting

Network: directed graph G = (V, E) with a sink t, edge e = vw with transit
time τ_e > 0 and capacity ν_e > 0, constant network inflow rates u_v ≥ 0 at the nodes v ≠ t,
lasting for ever, U := Σ_v u_v. A feasible flow has edge inflow rates f⁺_e and outflow rates f⁻_e
(cumulative F⁺_e, F⁻_e) with

- (2) flow conservation Σ_{e∈δ⁺(v)} f⁺_e(θ) − Σ_{e∈δ⁻(v)} f⁻_e(θ) = u_v for v ≠ t,
- (5) queues at capacity: f⁻_e(θ+τ_e) = ν_e if q_e(θ) > 0 and min{f⁺_e(θ), ν_e} otherwise,
  where q_e(θ) = F⁺_e(θ) − F⁻_e(θ+τ_e).

Current travel time c_e = τ_e + q_e/ν_e, labels ℓ_t = 0, ℓ_v = min_{e=vw} (c_e + ℓ_w); e = vw is
active if ℓ_v = c_e + ℓ_w. The flow is an IDE if f⁺_e(θ) > 0 only for active e. (Edges leaving t
are never active, so they carry no flow.) Nodes from which t cannot be reached have label ∞ and never receive
flow, so we delete them and assume that t is reachable from every node.

Volume in the network: V(θ) := Σ_e (F⁺_e(θ) − F⁻_e(θ)) = U·θ − (volume that has reached t).
It satisfies Σ_e q_e ≤ V ≤ Σ_e q_e + Σ_e ν_e τ_e, so "queues bounded" and "V bounded" are the
same statement.

Cut condition. For Z ⊆ V with t ∈ Z let δ⁻(Z) be the edges entering Z and U(V∖Z) the inflow
outside Z.

- weak: ν(δ⁻(Z)) ≥ U(V∖Z) for all such Z;
- strict: γ := min { ν(δ⁻(Z)) − U(V∖Z) : t ∈ Z, U(V∖Z) > 0 } > 0.

For a single source s with rate u and minimum s-t cut capacity κ: weak is u ≤ κ, strict is
u < κ, and γ = κ − u.

## 2. Results

**Theorem 1 (bounded queues below the min cut).** Let the network be an arbitrary single-sink
network (cycles allowed, several sources allowed) with constant inflow rates satisfying the
strict cut condition; for one source: u < κ. Then there is a constant B, depending only on the
network and the inflow rates, such that every IDE flow satisfies V(θ) ≤ B for all θ. In
particular all queue lengths of all IDE flows are bounded by B.

**Theorem 2 (the boundary case).** Under the weak cut condition (one source: u ≤ κ) every IDE
flow satisfies V(θ) = o(θ): queue lengths grow sublinearly and the long-run throughput at the
sink equals U.

The proof is non-constructive (a compactness argument); it gives no explicit B.

## 3. Fluid IDE (the scaling limit)

Let I be a compact interval. A *fluid IDE* on I is a family of Lipschitz functions
(A_e, D_e, q_e)_{e∈E} on I (arrivals into the queue, departures from the queue, queue) with

- (F1) q_e ≥ 0 and q_e(σ) − q_e(σ') = (A_e(σ) − A_e(σ')) − (D_e(σ) − D_e(σ'));
- (F2) A_e, D_e are non-decreasing, D_e' ≤ ν_e a.e., and D_e' = ν_e a.e. on {q_e > 0};
- (F3) Σ_{e∈δ⁺(v)} A_e' = Σ_{e∈δ⁻(v)} D_e' + u_v a.e. for v ≠ t, and A_e is constant for e ∈ δ⁺(t);
- (F4) with fluid labels λ_t = 0, λ_v(σ) := min over v-t paths P of Σ_{e∈P} q_e(σ)/ν_e:
  A_e is constant on every interval on which e = vw is fluid-inactive, i.e.
  λ_v < q_e/ν_e + λ_w.

This is the Vickrey model with all transit times zero and the IDE condition; v := Σ_e q_e is
its volume.

**Lemma 1 (scaling limits are fluid IDE).** Let f^n be IDE flows of the same network, b_n ≥ 0
times, M_n → ∞ scales and I = [α, β] with b_n + M_n α ≥ 0. Assume
sup_n sup_{σ∈I} V^n(b_n + M_n σ)/M_n < ∞. Put

  A^n_e(σ) := (F⁺_e(b_n+M_nσ) − F⁺_e(b_n+M_nα))/M_n,
  D^n_e(σ) := (F⁻_e(b_n+M_nσ+τ_e) − F⁻_e(b_n+M_nα+τ_e))/M_n,
  q^n_e(σ) := q_e(b_n+M_nσ)/M_n

(all for the flow f^n). Then a subsequence converges uniformly on I to a fluid IDE, and
V^n(b_n + M_n σ)/M_n → v(σ) = Σ_e q_e(σ) uniformly.

*Proof.* Rates are bounded: f⁻_e ≤ ν_e by (5), hence f⁺_e ≤ ρ := U + Σ_e ν_e by (2). So A^n_e,
D^n_e, q^n_e are ρ-Lipschitz (2ρ for q), A^n, D^n vanish at α and q^n_e(α) is bounded by
assumption. By Arzelà-Ascoli a subsequence converges uniformly; the limits are Lipschitz.

(F1) holds for every n exactly (definition of q_e) and passes to the limit; q ≥ 0 too.

(F2) D^n_e is non-decreasing and ν_e-Lipschitz; this passes to the limit. If q_e(σ₀) > 0 in the
limit, then by uniform convergence q^n_e > 0 on a neighbourhood J of σ₀ for large n, so by (5)
D^n_e has slope exactly ν_e on J, and so has the limit. Hence D_e' = ν_e on the open set
{q_e > 0}.

(F3) Integrating (2) over [b_n+M_nα, b_n+M_nσ] and dividing by M_n gives
Σ_{δ⁺(v)} A^n_e(σ) = Σ_{δ⁻(v)} (F⁻_e(b_n+M_nσ) − F⁻_e(b_n+M_nα))/M_n + u_v(σ−α). The sum on the
right differs from Σ_{δ⁻(v)} D^n_e(σ) by at most 2 Σ_e ν_e τ_e / M_n → 0. So the integrated
form of (F3) holds in the limit, and differentiating gives (F3). For e ∈ δ⁺(t), A^n_e ≡ 0.

(F4) The rescaled labels ℓ^n_v(b_n+M_nσ)/M_n = min_P Σ_{e∈P} (τ_e/M_n + q^n_e(σ)/ν_e) (minimum
over simple v-t paths) converge uniformly to λ_v(σ). Let e = vw be fluid-inactive at σ₀. By
continuity of the limit and uniform convergence there are a neighbourhood J of σ₀ and N such
that for n ≥ N and σ ∈ J the edge e is inactive in f^n at time b_n+M_nσ. By the IDE condition
A^n_e is constant on J for n ≥ N, hence A_e is constant on J. Any interval of fluid-inactivity
is covered by such J.

Volume: V = Σ_e q_e + Σ_e (F⁻_e(·+τ_e) − F⁻_e(·)) and the second sum lies in [0, Σ ν_e τ_e]. ∎

**Lemma 2 (drift of the fluid volume).** Let (A, D, q) be a fluid IDE on I, v = Σ_e q_e,
ν_min := min_e ν_e. For almost every σ ∈ I with v(σ) > 0:

  v'(σ) = U(V∖Z) − Σ { ν_e : q_e(σ) > 0, head of e in Z },   Z := {x ∈ V : λ_x(σ) = 0},

and therefore
- under the weak cut condition v'(σ) ≤ 0;
- under the strict cut condition v'(σ) ≤ −δ with δ := min(γ, ν_min) > 0.

*Proof.* Fix σ outside the null set where some derivative fails to exist, (F2) or (F3) fails, or
q_e(σ) = 0 but q_e'(σ) ≠ 0 for some e (a Lipschitz function has derivative 0 almost everywhere
on each of its level sets). Write a_e := A_e'(σ), d_e := D_e'(σ).

Classification of edges e = xy at σ.
1. q_e > 0: d_e = ν_e by (F2).
2. q_e = 0: then q_e' = 0, so a_e = d_e by (F1).
3. x ∈ Z and (y ∉ Z or q_e > 0): then λ_x = 0 < q_e/ν_e + λ_y, the edge is fluid-inactive at σ
   and, by continuity, on a neighbourhood; by (F4) a_e = 0.
4. x ∉ Z and y ∈ Z: then q_e > 0, since q_e = 0 would give λ_x ≤ λ_y = 0.

Let E₀ := {e = xy : x, y ∈ Z, q_e = 0}. Summing (F3) over x ∈ Z∖{t}: by 3 the left side is
Σ_{e∈E₀, tail≠t} a_e, and edges of E₀ with tail t have a_e = 0 by (F3), so the left side is
Σ_{e∈E₀} a_e = Σ_{e∈E₀} d_e by 2. The right side is Σ_{head ∈ Z∖{t}} d_e + U(Z); by 4 an edge
with head in Z is either in E₀ or has q_e > 0, so the right side is
Σ_{e∈E₀, head≠t} d_e + Σ_{q_e>0, head∈Z∖{t}} ν_e + U(Z). Cancelling,

  Σ_{e∈E₀, head=t} d_e = Σ_{q_e>0, head∈Z∖{t}} ν_e + U(Z).

(This identity is linear, so it also holds if the zero-queue edges inside Z contain cycles.)
The rate into the sink is Σ_{head=t} d_e = Σ_{e∈E₀, head=t} d_e + Σ_{q_e>0, head=t} ν_e
= U(Z) + Σ_{q_e>0, head∈Z} ν_e. Summing (F1) over all edges and (F3) over all v ≠ t gives
v' = U − Σ_{head=t} d_e, which is the displayed formula.

Bounds. If U(V∖Z) > 0, then by 4 the queued edges with head in Z contain δ⁻(Z), so
v' ≤ U(V∖Z) − ν(δ⁻(Z)), which is ≤ 0 (weak) or ≤ −γ (strict). If U(V∖Z) = 0, then v' ≤ 0, and
if v(σ) > 0 there is a queued edge with head in Z: among the edges with q_e > 0 take e* = xy with
λ_y minimal; if λ_y > 0, a path from y attaining λ_y contains an edge x'y' with q > 0 and
λ_{y'} < λ_y, a contradiction. So v' ≤ −ν_min. ∎

## 4. Proof of Theorem 1

Suppose there are IDE flows f^n of the network with sup_θ V^n(θ) → ∞ (a single flow with
unbounded V is the special case f^n = f). Pick M_n → ∞ with M_n < sup V^n and let b_n be the
first time with V^n(b_n) = M_n (V^n is continuous, V^n(0) = 0). Then V^n ≤ M_n on [0, b_n].
Since V^n grows at rate at most U, b_n ≥ M_n/U. Take I = [−a, 0] with a := 1/(2U), so
b_n + M_n σ ≥ 0 on I and V^n(b_n+M_nσ)/M_n ≤ 1 there.

By Lemma 1 a subsequence converges to a fluid IDE on I with volume v, where v(0) = 1, v ≤ 1 on
I, and v(σ) ≥ 1 − U|σ| ≥ 1/2 > 0 on I (again because V^n grows at rate at most U). By Lemma 2,
v' ≤ −δ a.e. on I, hence v(−a) ≥ v(0) + δa = 1 + δa > 1, contradicting v ≤ 1. ∎

## 5. Proof of Theorem 2

Let f be an IDE flow and θ_n → ∞. Apply Lemma 1 with b_n = 0, M_n = θ_n, I = [0, 1]; the
assumption holds since V(θ) ≤ Uθ. The limit volume v is Lipschitz with v(0) = 0, v ≥ 0, and by
Lemma 2 (weak cut condition) v' ≤ 0 a.e. on {v > 0}; on {v = 0} also v' = 0 a.e. So v ≡ 0, i.e.
V(θ_n)/θ_n → 0 along the subsequence. As the sequence was arbitrary, V(θ)/θ → 0. ∎

## 6. Remarks

- **u = κ.** Around times of record volume the fluid limit has v' = 0, so by Lemma 2 the source lies outside Z at
  almost every time, δ⁻(Z) is a minimum cut, every edge of δ⁻(Z) carries a positive queue at fluid scale, and no
  other queued edge ends in Z. Unbounded growth would therefore have to come from effects of the order of the
  transit times, as in the instance of Theorem 4.5 of [2], where the gains per cycle are 2^{-k}.
- **Time-varying inflow.** For one source, Theorem 1a in Section 8 covers bounded measurable inflow rates whose
  cumulative excess over a rate u < κ stays bounded.
- **Table 1 of [2].** In the row θ = 4k+2 the queue q_vt should, as far as we can see, read 3 − 2^{1−k}: the
  neighbouring rows and Figure 4 of [2] force this value, and `sim/ide_sim.py` reproduces all other entries.

## 7. Theorem 3: parallel paths at the minimum cut

A *parallel-path network* consists of m ≥ 1 internally node-disjoint s-t paths. Path j has the edges
e_{j1}, …, e_{j m_j} (in this order) with transit times τ_{jk} > 0 and capacities ν_{jk} > 0. Put

- c_j := min_k ν_{jk} (bottleneck), T_j := Σ_k τ_{jk}, P_j := Σ_k ν_{jk} τ_{jk};
- κ := Σ_j c_j (the minimum s-t cut capacity), ν̄ := max ν_{jk}, c_min := min_j c_j,
  D := max_j T_j, P := Σ_j P_j, K₁ := max_j m_j T_j;
- g := 1 + ν̄/c_min, h := ν̄ D + P.

**Theorem 3.** Let u = κ. Every IDE flow in a parallel-path network, starting from the empty network, satisfies,
for all θ ≥ 0,

  V(θ) ≤ B := g^{m−1} (ν̄ K₁ + P) + h (g^{m−1} − 1)/(g − 1) + u D,

where V(θ) is the total flow volume in the network at time θ. In particular every queue length is at
most B at all times. Moreover V is non-decreasing, so V(θ) converges.

The class contains the network of Figure 4 of [2] (the instance of Theorem 4.5 there,
u = κ = 2, an IDE flow that never becomes periodic and whose queues grow in every cycle): it is two
parallel paths with edge lists [(1,2),(1,1)] and [(1,2),(1,1),(1,1)] as (τ, ν). Theorem 3 gives B = 94
for it; in the exact simulation V stays below 8 and approaches 8 (queues below 3 plus 5 units in transit).

**Lemma X (volume against source label).** Under the assumptions of Theorem 3, for all b ≥ 0,

  V(b) ≤ g^{m−1} (ν̄ L(b) + P) + h (g^{m−1} − 1)/(g − 1),  L(b) := ℓ_s(b).

So the source label can only be small when the whole network holds little flow. Since V is
non-decreasing, this also bounds how far the source label can fall back: for a ≤ b, every path has
label_j(a) ≥ L(a), so by (2) below V(a) ≥ Σ_j c_j (L(a) − T_j) ≥ κ (L(a) − D), hence
L(a) ≤ D + V(a)/κ ≤ D + V(b)/κ, and Lemma X at b bounds V(b) by an affine function of L(b).

### Proof

Fix an IDE flow. For path j write x_j := f⁺_{j1} (inflow rate at s), e_j := f⁻_{j m_j} (arrival rate
at t), X_j, E_j for the cumulative versions, and

- Ψ_j(θ) := X_j(θ) − E_j(θ), the volume on path j; V = Σ_j Ψ_j;
- W_j(θ) := Σ_k q_{jk}(θ)/ν_{jk}, the current waiting time; label_j := T_j + W_j.

An inner node of path j has one outgoing edge, so its label is the sum of the current travel times of
the remaining edges. Hence L = ℓ_s = min_j label_j, the first edge of path j is active iff
label_j = L, and the IDE condition reads: x_j(θ) > 0 only if label_j(θ) = L(θ) (for a.e. θ). Flow
conservation gives Σ_j x_j = u and f⁺_{j,k+1} = f⁻_{jk}. All q_{jk}, hence all labels, are continuous.

**Step 1 (exit rates).** e_j ≤ c_j a.e. Let k* be an edge of path j with ν_{jk*} = c_j. Its outflow rate is
at most c_j. For k > k* inductively the inflow rate of e_{jk} is at most c_j ≤ ν_{jk}; a queue with
q(0) = 0 whose inflow rate never exceeds its capacity stays empty (q' ≤ 0 wherever q > 0), so the
outflow of e_{jk} is its inflow shifted by τ_{jk}, again at most c_j.

Consequently, for every set R of paths, with V_R := Σ_{i∈R} Ψ_i:

  (1) if x_k = 0 a.e. on [a, b] for all k ∉ R, then V_R' = u − Σ_{i∈R} e_i ≥ u − Σ_{i∈R} c_i ≥ 0 on [a, b].

For R = all paths: V' = Σ_j (c_j − e_j) ≥ 0. V grows exactly while some path delivers less than its
bottleneck rate ("idles").

**Step 2 (volume and waiting time of one path).** For all θ:

  (2) c_j W_j(θ) ≤ Ψ_j(θ) ≤ ν̄ W_j(θ) + P_j.

Indeed Ψ_j = Σ_k (F⁺_{jk}(θ) − F⁻_{jk}(θ)) = Σ_k q_{jk}(θ) + Σ_k (F⁻_{jk}(θ+τ_{jk}) − F⁻_{jk}(θ)); the
second sum lies in [0, P_j], and c_j Σ_k q_{jk}/ν_{jk} ≤ Σ_k q_{jk} ≤ ν̄ Σ_k q_{jk}/ν_{jk}.

**Step 3 (idling starts at a small source label).** Let θ ≥ T_j with e_j(θ) < c_j. Then
label_j(θ − T_j) ≤ m_j T_j, hence L(θ − T_j) ≤ K₁.

Put θ_k := θ − (τ_{jk} + … + τ_{j m_j}), so θ_1 = θ − T_j. By (5) for the last edge:
f⁻_{j m}(θ) < c_j ≤ ν_{jm} forces q_{jm}(θ_m) = 0 and f⁺_{jm}(θ_m) = e_j(θ). This inflow rate is the
outflow rate of the edge before, and it is below c_j ≤ ν_{j,m−1}; repeating the argument,
q_{jk}(θ_k) = 0 for every k. A queue decreases at rate at most its capacity, so
q_{jk}(θ_1) ≤ ν_{jk} (θ_k − θ_1) = ν_{jk}(τ_{j1} + … + τ_{j,k−1}) ≤ ν_{jk} T_j, and
W_j(θ_1) ≤ (m_j − 1) T_j. (Condition (5) holds for a.e. time; the finitely many shifts keep null sets
null, so the claim holds for a.e. θ with e_j(θ) < c_j.)

**Step 4 (proof of Lemma X).** Fix b > 0 (b = 0 is trivial). For each path i let

  θ_i := inf { θ ∈ [0, b] : X_i(θ) = X_i(b) },

the last time up to b at which path i receives inflow. Then x_i = 0 a.e. on [θ_i, b], and if θ_i > 0,
then path i has positive inflow on a set of positive measure in every interval (θ, θ_i), so it is
active at times converging to θ_i and, by continuity of the labels,

  (3) label_i(θ_i) = L(θ_i), hence by (2) Ψ_i(θ_i) ≤ ν̄ L(θ_i) + P_i.

If θ_i = 0 then Ψ_i(θ_i) = 0 and the bound in (3) holds too. Since Σ_i (X_i(b) − X_i(θ)) = u (b − θ) > 0
for θ < b, some path has θ_i = b (otherwise, at θ = max_i θ_i < b every X_i would already equal X_i(b)). Number the paths so that t_1 ≤ t_2 ≤ … ≤ t_m = b with t_l := θ_{i_l},
and put R_l := {i_l, …, i_m}, v_l := V_{R_l}(t_l).

- v_m = Ψ_{i_m}(b) ≤ ν̄ L(b) + P by (3).
- Let l < m. On [t_l, t_{l+1}] only paths of R_{l+1} receive inflow, so by (1)
  V_{R_{l+1}}(t_l) ≤ V_{R_{l+1}}(t_{l+1}) = v_{l+1}. Every path i has label_i(t_l) ≥ L(t_l), so by (2)
  Ψ_i(t_l) ≥ c_i (L(t_l) − T_i), and summing over the non-empty set R_{l+1}:
  L(t_l) ≤ D + V_{R_{l+1}}(t_l)/c_min ≤ D + v_{l+1}/c_min. With (3):

   (4) Ψ_{i_l}(t_l) ≤ ν̄ L(t_l) + P ≤ (g − 1) v_{l+1} + h,  and  v_l ≤ g v_{l+1} + h.

  Hence v_{m−r} ≤ g^r v_m + h (g^r − 1)/(g − 1).
- Path i_l receives nothing after t_l, so Ψ_{i_l}(b) ≤ Ψ_{i_l}(t_l). Therefore

   V(b) ≤ v_m + Σ_{l<m} ((g − 1) v_{l+1} + h) ≤ g^{m−1} v_m + h (g^{m−1} − 1)/(g − 1)

  (insert the bound for v_{l+1} and sum the geometric series; the terms h cancel against the −1). ∎

**Step 5 (proof of Theorem 3).** V is absolutely continuous with V(0) = 0 and 0 ≤ V' ≤ u. Let
N := {θ : Σ_j e_j(θ) < u}; V is constant on every interval that meets N in a null set. Fix θ. If
N ∩ [0, θ] is null, V(θ) = 0. Otherwise let θ* be the essential supremum of N ∩ [0, θ], so
V(θ) = V(θ*), and there are θ' ∈ N arbitrarily close to θ*. For a.e. such θ' some path j has
e_j(θ') < c_j. If θ' < T_j, then V(θ') ≤ u θ' ≤ u D. Otherwise Step 3 gives L(θ' − T_j) ≤ K₁, Lemma X
gives V(θ' − T_j) ≤ g^{m−1}(ν̄ K₁ + P) + h (g^{m−1} − 1)/(g − 1), and V(θ') ≤ V(θ' − T_j) + u T_j ≤ B.
By continuity V(θ) = V(θ*) ≤ B. Queues are part of the volume. ∎

`sim/check_parallel.py` asserts Steps 1 and 3, inequality (2), Lemma X and the bound B at every phase boundary
of exact simulations.

## 8. Theorem 4: chains of blocks at the minimum cut

### 8.1 Inflow that is only close to constant

In a chain of blocks, a block receives the outflow of the block before it, which is not constant. Theorems 1 and 3
extend to inflows that stay within a bounded distance of a constant rate. Let a single source s receive inflow at
a measurable rate g with 0 ≤ g ≤ ḡ and cumulative inflow G(θ) = ∫₀^θ g.

**Theorem 1a.** Let u < κ and C ≥ 0. There is a constant B₁(network, u, ḡ, C) such that every IDE flow from the
empty network whose inflow satisfies G(b) − G(a) ≤ u (b − a) + C for all 0 ≤ a ≤ b holds volume V(θ) ≤ B₁ at all
times.

*Proof.* As in Section 4, with the flows f^n allowed to have different inflows g^n of this kind, and with U
replaced by ḡ as the bound on the growth rate of V (so ρ = ḡ + Σ_e ν_e in Lemma 1). In Lemma 1 the inflow term
u_v (σ − α) of (F3) becomes (G^n(b_n + M_nσ) − G^n(b_n + M_nα))/M_n. These functions are ḡ-Lipschitz and vanish
at α, so a further subsequence converges uniformly to some Ḡ, and Ḡ(σ) − Ḡ(σ') ≤ u (σ − σ') for σ' ≤ σ because
C/M_n → 0. The limit is a fluid IDE in which (F3) at s has the inflow rate ū := Ḡ' ∈ [0, u] in place of u_s. The
proof of Lemma 2 uses the inflow only through (F3), so v' = ū [s ∉ Z] − Σ {ν_e : q_e > 0, head of e in Z}, and the
two bounds hold as before: if s ∉ Z and ū > 0, then v' ≤ ū − ν(δ⁻(Z)) ≤ u − κ; otherwise v' ≤ −ν_min whenever
v > 0. The contradiction of Section 4 follows verbatim. ∎

**Theorem 3a.** Let the network consist of m internally disjoint s-t paths, let κ = Σ_j c_j and C ≥ 0, and let the
inflow satisfy |G(θ) − κθ| ≤ C for all θ ≥ 0 (this forces ḡ ≥ κ). With the notation of Section 7, ρ := max(ḡ, ν̄),
Λ := ρ max_j m_j / ν_min (ν_min the smallest capacity) and h' := h + 2Cg, every IDE flow from the empty network
satisfies, for all θ ≥ 0,

  V(θ) ≤ B' := g^{m−1} (ν̄ (K₁ + 2CΛ/κ) + P) + h' (g^{m−1} − 1)/(g − 1) + κ D + 4C.

For C = 0 and constant inflow this is the bound B of Theorem 3.

*Proof.* Steps 1 to 3 of Section 7 do not use the inflow and hold unchanged. Three changes are needed.

(i) In place of (1): if x_k = 0 a.e. on [a, b] for all k ∉ R, then
V_R(b) − V_R(a) = G(b) − G(a) − ∫_a^b Σ_{i∈R} e_i ≥ κ(b − a) − 2C − Σ_{i∈R} c_i (b − a) ≥ −2C.

(ii) Labels are Lipschitz. The first edge of path j receives at most ḡ, a later edge at most ν̄ (the outflow of
the edge before it), and a queue is served at rate at most its capacity, so |q_{jk}'| ≤ ρ, |label_j'| ≤ m_j ρ/ν_min
and L = min_j label_j is Λ-Lipschitz.

(iii) Lemma X becomes: for every b ≥ 0,

  V(b) ≤ g^{m−1} (ν̄ (L(b) + 2CΛ/κ) + P) + h' (g^{m−1} − 1)/(g − 1).

If no path has received inflow by time b, then V(b) = 0. Otherwise let θ_i be as in Step 4 and b̂ := max_i θ_i.
No path receives inflow on [b̂, b], so G(b̂) = G(b), and V(b) ≤ V(b̂) because V' = −Σ_j e_j ≤ 0 there. From
|G − κθ| ≤ C we get κ(b − b̂) ≤ 2C, hence L(b̂) ≤ L(b) + 2CΛ/κ by (ii). Now run Step 4 at time b̂, at which some
path has θ_i = b̂ (the θ_i for b̂ and for b coincide). The only change is that (i) gives
V_{R_{l+1}}(t_l) ≤ v_{l+1} + 2C, hence L(t_l) ≤ D + (v_{l+1} + 2C)/c_min,
Ψ_{i_l}(t_l) ≤ (g − 1)(v_{l+1} + 2C) + h ≤ (g − 1) v_{l+1} + h' and v_l ≤ g v_{l+1} + h'. The algebra of Step 4
with h' in place of h gives V(b̂) ≤ g^{m−1} v_m + h'(g^{m−1} − 1)/(g − 1) with v_m ≤ ν̄ L(b̂) + P.

Step 5 then reads as follows. Let N := {θ : Σ_j e_j(θ) < κ}. If N ∩ [0, θ] is null, V(θ) = G(θ) − κθ ≤ C.
Otherwise, with θ* the essential supremum of N ∩ [0, θ], V(θ) − V(θ*) = G(θ) − G(θ*) − κ(θ − θ*) ≤ 2C. For θ' ∈ N
close to θ* some path j idles at θ'. If θ' < T_j, then V(θ') ≤ G(θ') ≤ κD + C. Otherwise, with b := θ' − T_j,
Step 3 gives L(b) ≤ K₁, the new Lemma X bounds V(b), and V(θ') ≤ V(b) + G(θ') − G(b) ≤ V(b) + κD + 2C. Letting
θ' → θ* and adding 2C gives V(θ) ≤ B'. ∎

### 8.2 Chains

A *chain of blocks* consists of nodes s = w_0, w_1, …, w_r = t and networks H_1, …, H_r, where H_i has source
w_{i−1} and sink w_i, H_i ∩ H_{i+1} = {w_i}, blocks that are not consecutive are disjoint, every edge
lies in exactly one block, and no edge of H_i leaves w_i. Every s-t path passes w_1, …, w_{r−1} in this order, and
with κ_i the minimum w_{i−1}-w_i cut capacity in H_i the minimum s-t cut capacity is κ = min_i κ_i. A block is
*tight* if κ_i = κ. As in Section 1, nodes that cannot reach t are deleted; then every node of H_i reaches w_i
inside H_i.

**Theorem 4.** Let u = κ and let every tight block be a parallel-path network (internally disjoint
w_{i−1}-w_i paths). Then every IDE flow from the empty network has bounded volume:
V(θ) ≤ S_r for all θ, where S_0 := 0, S_i := S_{i−1} + B_i, ḡ_1 := κ, ḡ_i := sum of the capacities of the edges of H_{i−1} entering w_{i−1} for i ≥ 2,
and B_i is the bound B' of Theorem 3a for H_i with C = S_{i−1} and ḡ = ḡ_i if H_i is tight, and the bound B₁ of
Theorem 1a for H_i with u = κ, C = S_{i−1} and ḡ = ḡ_i otherwise. If all blocks are tight, S_r is explicit.

*Proof.* Let V_{<i} be the volume in H_1, …, H_{i−1} and G_i(θ) := κθ − V_{<i}(θ) the volume that has reached
w_{i−1} by time θ.

Restriction. A path from a node x of H_i other than w_i stays in H_i until it first meets w_i: the only other
exit is w_{i−1}, and all edges leaving w_{i−1} lie in H_i. After w_i it never returns to H_i. Hence ℓ_x is the
shortest current travel time from x to w_i inside H_i plus ℓ_{w_i}, an edge of H_i is active exactly when it is
active for the sink w_i of H_i, and the flow restricted to H_i is an IDE
of H_i with sink w_i, network inflow at w_{i−1} at rate g_i = G_i' ≤ ḡ_i (outflow rates are bounded by the
capacities), from the empty state.

Induction on i. Suppose V_{<i} ≤ S_{i−1} at all times (true for i = 1). Then 0 ≤ κθ − G_i(θ) ≤ S_{i−1}, so
|G_i(θ) − κθ| ≤ S_{i−1} and G_i(b) − G_i(a) = κ(b − a) − (V_{<i}(b) − V_{<i}(a)) ≤ κ(b − a) + S_{i−1}. If H_i
is tight, Theorem 3a applies; otherwise κ < κ_i and Theorem 1a applies with u = κ. Either way the volume in H_i is
at most B_i, so V_{<i+1} ≤ S_i. ∎

The class contains chains of parallel paths in which every block has minimum cut κ, and series compositions of
such blocks with arbitrary blocks of larger minimum cut (cycles allowed inside those). `sim/check_chain.py`
simulates such chains exactly from the empty network, asserts at every phase boundary that the labels decompose
block by block as in the proof and that the inflow rate into each block is at most ḡ_i, and asserts the bound
B' of Theorem 3a for every tight block with C the largest volume of the blocks before it.

### 8.3 Inflow with only an upper window bound

Theorem 3a asks the inflow to stay within C of κθ from both sides. The lower side is not needed: the inflow may
pause for arbitrarily long.

**Theorem 3b.** Let the network consist of m internally disjoint s-t paths (notation of Section 7), empty at time 0,
and let the inflow at s have a measurable rate 0 ≤ g ≤ ḡ whose cumulative inflow satisfies only

  G(b) − G(a) ≤ κ (b − a) + C  for all 0 ≤ a ≤ b.

Put K₀ := max_i (ν̄ (m_i − 1) T_i + P_i + ḡ T_i), δ := 2C + κD and, for s = 0, …, m − 2,

  K_{s+1} := max(K_s, ν̄ (D + K₀/c_min + ((m − 1) K_s + δ)/c_min) + P).

Then every IDE flow satisfies V(θ) ≤ B3b := m K_{m−1} + δ for all θ ≥ 0.

*Proof.* Steps 1 to 3 and inequality (2) of Section 7 use only the queue dynamics of the paths from the empty
network, so they hold unchanged. V is ρ-Lipschitz with ρ := max(ḡ, κ), since V' = g − Σ_i e_i ∈ [−κ, ḡ].

Fact F (a path that idles holds little). For a.e. s with e_i(s) < c_i, Ψ_i(s) ≤ K₀. If s ≥ T_i, Step 3 gives
W_i(s − T_i) ≤ (m_i − 1) T_i, so Ψ_i(s − T_i) ≤ ν̄ (m_i − 1) T_i + P_i by (2), and the path receives at most ḡ T_i on
[s − T_i, s]. If s < T_i, then Ψ_i(s) ≤ X_i(s) ≤ ḡ T_i.

Lemma Y (near a record, one small path bounds all). Let b ≥ 0, M ≥ max_{[0,b]} V and δ' ≥ M − V(b), and let some
path j satisfy Ψ_j(b) ≤ K₀. Then V(b) ≤ m K_{m−1}, where the K_s are built with δ' in place of δ.

For each path i let θ_i be its last feed time before b as in Step 4. Path i is unfed on [θ_i, b], so Ψ_i is
non-increasing there, and if X_i(b) > 0 then θ_i > 0 and label_i(θ_i) = L(θ_i) as in (3). Put
I_s := {i : Ψ_i(b) > K_s}. Then j ∉ I_s, so |I_0| ≤ m − 1. Suppose I_s ≠ ∅ and let τ := max_{i∈I_s} θ_i, attained
at i*; every path of I_s was fed, so τ > 0.

(Y1) Every i ∈ I_s is unfed on [τ, b] and holds Ψ_i ≥ Ψ_i(b) > K₀ there, so by Fact F and Step 1 it exits at rate
c_i a.e. on [τ, b]. Hence Σ_{i∈I_s} Ψ_i(b) = Σ_{i∈I_s} Ψ_i(τ) − (b − τ) Σ_{i∈I_s} c_i ≤ M − c_min (b − τ). The at most
m − 1 paths outside I_s hold at most K_s each, and V(b) ≥ M − δ', so b − τ ≤ ((m − 1) K_s + δ')/c_min.

(Y2) Path j exits at rate at most c_j, so Ψ_j(τ) ≤ Ψ_j(b) + c_j (b − τ), and by (2)
label_j(τ) ≤ T_j + Ψ_j(τ)/c_j ≤ D + K₀/c_min + (b − τ). Since label_{i*}(τ) = L(τ) ≤ label_j(τ),

  Ψ_{i*}(b) ≤ Ψ_{i*}(τ) ≤ ν̄ label_{i*}(τ) + P ≤ ν̄ (D + K₀/c_min + ((m − 1) K_s + δ')/c_min) + P ≤ K_{s+1}.

So I_{s+1} ⊆ I_s ∖ {i*}. After at most m − 1 rounds no path holds more than K_{m−1}, and V(b) ≤ m K_{m−1}.

Record argument. Fix θ, let M := max_{[0,θ]} V = V(θ₀) with θ₀ ≤ θ, and N := {s : Σ_i e_i(s) < κ}. If N ∩ [0, θ₀]
is null, then M = G(θ₀) − κθ₀ ≤ C. Otherwise let θ* be the essential supremum of N ∩ [0, θ₀]. No path idles on
[θ*, θ₀], so M − V(θ*) = G(θ₀) − G(θ*) − κ(θ₀ − θ*) ≤ C. For ε > 0 pick θ' ∈ N ∩ (θ* − ε, θ*] at which some path j
idles and Step 3 holds; then V(θ') ≥ M − C − ρε. If θ' < T_j, then M ≤ G(θ') + C + ρε ≤ κD + 2C + ρε. Otherwise
put b := θ' − T_j. Step 3 and (2) give Ψ_j(b) ≤ K₀, and V(θ') ≤ V(b) + G(θ') − G(b) ≤ V(b) + κ T_j + C gives
V(b) ≥ M − (δ + ρε), while max_{[0,b]} V ≤ M. Lemma Y with δ' = δ + ρε gives M ≤ m K_{m−1} + δ + ρε, with K_{m−1}
built from δ'. K_{m−1} depends continuously on δ', so ε → 0 gives V(θ) ≤ M ≤ B3b. ∎

The window bound enters only twice: M − V(θ*) ≤ C and G(θ') − G(b) ≤ κT_j + C. With C = 0 and g ≡ κ the argument
is a second proof of Theorem 3 that does not use Lemma X, with the bound B3b in place of B; for the instance of [2]
B3b = 232.

**Label perturbation.** The proof uses the source labels only in (Y2), through label_{i*}(τ) ≤ label_j(τ). Suppose
path i ends at a node w(i) instead of t, the source sees label_i + β_i with β_i(θ) := ℓ_{w(i)}(θ), path i is active
at s iff label_i + β_i = L, and 0 ≤ β_i ≤ Λ with each β_i continuous. Then (Y2) holds with D + Λ in place of D, and
Theorem 3b holds for the volume on the paths with K_{s+1} := max(K_s, ν̄ (D + Λ + K₀/c_min + ((m − 1) K_s + δ)/c_min)
+ P), which defines B3b(Λ).

## 9. Theorem 5: fans and series compositions

A two-terminal network H with source a and sink b is *window-stable at rate r* if for all ḡ, C ≥ 0 there is a
constant B such that every IDE flow of H from the empty network, with inflow at a of rate in [0, ḡ] and
G(y) − G(x) ≤ r (y − x) + C for all x ≤ y, holds volume at most B at all times.

**Lemma W.**

1. A network whose minimum a-b cut exceeds r is window-stable at r.
2. A parallel-path network whose minimum cut is at least r is window-stable at r.
3. (Series) A chain of blocks H_1, …, H_k (as in Section 8.2) whose blocks are all window-stable at r is
   window-stable at r.
4. (Fans) Let H consist of m internally disjoint paths π_1, …, π_m from a, where π_i ends at a node w(i), together
   with networks R_1, …, R_k, where R_j runs from w_j to b, the R_j are pairwise disjoint except for b, a lies in
   no R_j, every path ends at some w_j or at b (w(i) ∈ {w_1, …, w_k, b}), and paths and networks R_j share no
   nodes other than these end nodes. Let c_i be the bottleneck of π_i,
   κ_j := Σ_{i : w(i) = w_j} c_i, and let R_j be window-stable at κ_j with minimum w_j-b cut at least κ_j. Then the
   minimum a-b cut of H is Σ_i c_i, and H is window-stable at every r ≤ Σ_i c_i.

*Proof.* 1 is Theorem 1a. 2 is Theorem 3b, since a window bound at rate r ≤ κ is also one at rate κ.

3. As in the proof of Theorem 4: the flow restricted to H_i is an IDE of H_i from the empty network whose inflow
rate is at most the capacity entering w_{i−1}, and if the blocks before H_i hold at most S_{i−1}, then
G_i(y) − G_i(x) = G(y) − G(x) − (V_{<i}(y) − V_{<i}(x)) ≤ r (y − x) + C + S_{i−1}. Induction on i.

4. The cut through the bottleneck edges has capacity Σ_i c_i, and c_i along every π_i followed by a flow of value
κ_j through each R_j is an a-b flow of that value, so the minimum cut is Σ_i c_i. Every edge leaving a node of
R_j other than b lies in R_j, so the labels in R_j are its own labels towards b, and the flow restricted to R_j is
an IDE of R_j from the empty network with inflow at w_j equal to the total exit rate of the paths ending there.
By Step 1 this rate is at most κ_j at all times, a window bound at rate κ_j with C = 0, so R_j holds at most some
B_j, every queue of R_j is at most B_j, and 0 ≤ ℓ_{w_j} ≤ Λ_j := Σ_{e∈R_j} τ_e + B_j/min_{e∈R_j} ν_e. The paths then
form a parallel-path network with label perturbations β_i = ℓ_{w(i)} ∈ [0, Λ], Λ := max_j Λ_j, and inflow with a
window bound at rate r ≤ Σ_i c_i. By Section 8.3 they hold at most B3b(Λ), and H holds at most
B3b(Λ) + Σ_j B_j. ∎

**Theorem 5.** Let u = κ and let the network be built from blocks of minimum cut larger than the rate they
carry and from parallel-path networks by series composition and fans as in Lemma W (applied recursively, so the
networks R_j of a fan may themselves be chains of fans). Then every IDE flow from the empty network has bounded
volume.

*Proof.* Constant inflow κ satisfies the window bound at rate κ with C = 0. ∎

Theorem 5 contains Theorems 3 and 4. It also covers networks in which parallel paths from the source merge in
groups and each group continues through its own chain of blocks, for example two paths of bottleneck 1 that merge
and continue through a parallel-path block of minimum cut 2, beside a third path straight to the sink.
`sim/check_window.py` asserts Fact F, (Y1), (Y2) and B3b on exact simulations of 2 and 3 parallel paths with on/off
inflow that respects the window bound. `sim/check_fan.py` simulates 300 random fans exactly from the empty network
(2 to 4 paths, one or two groups, each followed by a chain of one or two blocks, with u = κ) and asserts at every
phase boundary the label decomposition of each tail block, the bound κ_j on the rate into w_j, the bound B3b(Λ) on
the volume of the paths (with Λ the largest label of a w_j observed), and B3b for every tight tail block.

## 10. Theorem 6: free trees of paths

The paths of a fan may branch on the way, provided that they branch behind edges that can never hold a queue.

An *out-tree of segments* rooted at s consists of paths σ (segments) from a node a_σ to a node w_σ, internally
disjoint, such that every segment starts at s or at the end node of exactly one other segment (its parent), and
every segment ends at t or at a node w (a *leaf*, carrying a label perturbation β_σ = ℓ_w ∈ [0, Λ] as in Section
8.3) or at a node from which further segments start (an *inner* segment). Notation of Section 7 per segment. The
inflow at s has rate g ∈ [0, ḡ] with the window bound G(y) − G(x) ≤ κ(y − x) + C, where κ := Σ_{leaves} c_λ, and
the tree is *free* if every inner segment has bottleneck at least ḡ. (For constant inflow u = κ this asks
c_σ ≥ κ.) If ḡ ≥ κ, every inner bottleneck is at least the sum of the leaf bottlenecks below it, and the minimum
s-t cut is κ.

Constants: on the leaves ν̄, c_min, D_L := max T_λ, P := Σ_λ P_λ and n_L leaves; T_in := Σ_{inner} T_σ; H := the
largest transit time of the inner segments above a leaf; d := the largest number of inner segments above a leaf;
ρ := max_λ Σ_k ḡ/ν_{λk}; K₀ := max_λ (ν̄ (m_λ − 1) T_λ + P_λ + ḡ T_λ), δ := 2C + κ D_L and

  K_{q+1} := max(K_q, ν̄ (D_L + (ρ + 2) H + (d + 1) Λ + K₀/c_min + ((n_L − 1) K_q + ḡ T_in + δ)/c_min) + P).

**Theorem 6.** In a free out-tree of segments, empty at time 0, every IDE flow satisfies, for all θ,

  V(θ) ≤ B_T := n_L K_{n_L−1} + ḡ T_in + δ,

where V is the volume on the segments. Consequently Lemma W.4 and Theorem 5 hold with the paths of a fan replaced
by the leaves of a free tree (κ_j the sum of the bottlenecks of the leaves ending at w_j).

*Proof.* Claim 0 (inner segments are delay lines). A root segment receives at most ḡ, which is at most each of
its capacities, so by the argument of Step 1 none of its edges ever holds a queue and its outflow is its inflow
shifted by T_σ; by induction the same holds for every inner segment and every leaf receives at most ḡ. So the
inner segments hold V_in ≤ ḡ T_in, every inner label equals the transit time, and

  (T1) ℓ_v = min over leaves λ below v of (T(v → a_λ) + label_λ + β_λ).

Each leaf is a path fed at rate at most ḡ from the empty state, so Steps 1 and 3, (2) and Fact F hold for it.

Lipschitz bound. An edge of a leaf receives at most ḡ (an edge with capacity below ḡ outputs at most its capacity,
one with capacity at least ḡ never queues), so W_λ grows at rate at most ρ, β_λ changes by at most Λ, and by (T1)

  (T2) ℓ_v(θ₂) ≤ ℓ_v(θ₁) + ρ (θ₂ − θ₁) + Λ  for θ₁ ≤ θ₂.

Chain inequality. Let leaf i start at node a, reached from s through the inner segments σ_1, …, σ_r with nodes
s = v_0, …, v_r = a, and H_a := T(s → a). If a sends flow into i at θ, then by Claim 0 the segment σ_k receives flow
at θ_{k−1} := θ − T(v_{k−1} → a), so it is active there: ℓ_{v_{k−1}}(θ_{k−1}) = T_{σ_k} + ℓ_{v_k}(θ_{k−1}). With (T2),
ℓ_{v_k}(θ_k) ≤ ℓ_{v_{k−1}}(θ_{k−1}) + (ρ − 1) T_{σ_k} + Λ, and summing (fixed shifts keep null sets null, labels are
continuous) gives at a last feed time τ of i

  (T3) label_i(τ) ≤ ℓ_a(τ) ≤ ℓ_s(τ − H_a) + (ρ − 1) H_a + d Λ.

Lemma Y_T. Let b ≥ 0, M ≥ max_{[0,b]} V, δ' ≥ M − V(b), and let some leaf j satisfy Ψ_j(b) ≤ K₀. Then
V(b) ≤ n_L K_{n_L−1} + ḡ T_in (with δ' in place of δ in the K_q). The units are the leaves: I_q := {λ : Ψ_λ(b) > K_q},
τ the largest last feed time in I_q, attained at i*. (Y1) holds as in Section 8.3, with the inner volume added:
b − τ ≤ ((n_L − 1) K_q + ḡ T_in + δ')/c_min. For (Y2), put θ₀ := τ − H_{a_{i*}} ≥ 0; by (T1) along the route to j,
ℓ_s(θ₀) ≤ H + T_j + Ψ_j(θ₀)/c_j + Λ and Ψ_j(θ₀) ≤ Ψ_j(b) + c_j (b − τ + H), so by (T3)
label_{i*}(τ) ≤ D_L + (ρ + 2) H + (d + 1) Λ + K₀/c_min + (b − τ), and Ψ_{i*}(b) ≤ Ψ_{i*}(τ) ≤ ν̄ label_{i*}(τ) + P ≤ K_{q+1}.
Hence I_{q+1} ⊆ I_q ∖ {i*}, and after at most n_L − 1 rounds V(b) ≤ n_L K_{n_L−1} + V_in(b).

The record argument of Section 8.3 applies word for word with leaves in place of paths (V' = g − Σ_λ e_λ, and a
leaf that idles at θ' gives b = θ' − T_j with Ψ_j(b) ≤ K₀). The consequence for fans is the proof of Lemma W.4 with
Theorem 6 in place of Theorem 3b: the rate into w_j is at most κ_j by Step 1, so R_j is bounded and β ≤ Λ. ∎

Example: a path of bottleneck 1 from s to t beside an edge of capacity 3 from s to a node w, followed by the two
paths [capacity 1] and [capacity 2, capacity 1] from w to t, with u = κ = 3. The block behind w has minimum cut 2,
below the capacity 3 of the edge before it, so it is not a fan, but it is a free tree, and its volume is bounded.
`sim/check_tree.py` simulates this network and random free trees of depth up to 3 exactly from the empty network and
asserts that inner segments never queue, the chain inequality (T3), the inequality of (Y2) and the bound B_T.

## 11. Proposition 7: no steady or periodic state below the minimum cut

Theorem 4.5 of [2] gives a network with u = κ on which the IDE flow never reaches a periodic state (queue lengths
q_e(θ + kp) = q_e(θ) for all θ after some time). Theorem 1 bounds the queues when u < κ; they still need not settle.

**Proposition 7.** On the network of [2, Theorem 4.5] (edges sv, sw with (τ, ν) = (1, 2) and vt, wx, xt with
(1, 1); κ = 2), consider the IDE flow computed by water-filling at the nodes, which in these instances never has a free
choice of the split.

1. For u = 3/2 the flow is periodic with period 4 from time 3 on, with non-constant queues, so it never reaches a
   steady state, although a steady state exists (flow 1 on s, v, t and 1/2 on s, w, x, t with no queues).
2. For u = 9/5 the flow never reaches a periodic state. Its queues converge to a periodic orbit of length 18/5, and
   the distance to it shrinks by the factor 4/9 per cycle.

*Proof (computer-assisted, exact arithmetic).* 1. The exact simulation shows that the queues and edge inflow rates of
the 6 phases in [3, 7) repeat in [7, 11). All transit times are 1 < 4, so the state at time 7 (queues and the inflow
of the last time unit on every edge) equals that at time 3, and the flow is periodic from time 3 on.

2. Let cycle k start when the edge sv is switched on for the k-th time. The exact simulation reaches the start of
cycle 3. Write the state at a cycle start (queues and, relative to the start, the times and rates of the recent edge
outflow pieces) as an affine function S(ε) through the states of cycles 3 and 4, with S(1) the state of cycle 3 and
S(4/9) that of cycle 4. The simulator of `sim/ide_sim.py` is run for one cycle from S(ε) with numbers a + bε, for all
ε ∈ (0, 1] at once: every comparison it makes, including all IDE conditions it asserts, must have the same outcome
on the whole interval (an affine function has constant sign on (0, 1] if it does at the ends), and no product or
quotient of two ε-dependent numbers occurs. The cycle has 9 phases, length 18/5 − (1792/295245) ε, and ends in
S(4ε/9). By induction the start of cycle 3 + j is S((4/9)^j) for all j. In every phase of the cycle q_vt is below
52/25, and its value at one phase boundary is 52/25 − cε with c > 0. So sup_{θ ≥ θ̃} q_vt(θ) = 52/25 is not attained
for any θ̃. A periodic continuous function attains its supremum, so no periodic state is reached. ∎

`sim/check_aperiodic.py` carries out both parts with asserts, including the absence of free choices in the
water-filling.

## 12. Several sinks: one bottleneck layer

Commodities i have a source s_i, a sink t_i and a constant rate r_i for ever, U := Σ_i r_i. All commodities share
the FIFO point queues; ℓ^i_v is the current shortest travel time from v to t_i, and commodity i enters edge vw
only if it lies on a current shortest v-t_i path. The inflow is *strictly feasible* if a static multicommodity flow
x^i routes r_i from s_i to t_i with Σ_i x^i_e ≤ (1 − ε) ν_e on every edge, for some ε > 0.

**Lemma 1' (fluid limits, several sinks).** The proof of Lemma 1 applied to each commodity gives fluid limits with
cumulative inflows A_{e,i}, outflows D_{e,i} and queues q_{e,i}, q_e = Σ_i q_{e,i}, such that: q_{e,i} = q_{e,i}(α) +
A_{e,i} − D_{e,i} ≥ 0; Σ_i D'_{e,i} ≤ ν_e with equality a.e. on {q_e > 0}; flow conservation of each commodity at
every node other than t_i with inflow r_i at s_i; and A_{e,i} is constant on every interval on which e = vw is
inactive for i in the fluid labels λ^i (λ^i_v < q_e/ν_e + λ^i_w), an open condition as in Lemma 1.

**Lemma A (fluid stability gives bounded queues).** Suppose there is T₀ such that every fluid limit as in Lemma 1'
with volume v(0) ≤ 1 has v(T₀) ≤ 1/2. Then there is B such that every IDE flow from the empty network has
V(θ) ≤ B for all θ.

*Proof.* There is M₀ such that V(θ) ≤ M with M ≥ M₀ implies V(θ + T₀M) ≤ 3M/4 for every IDE flow and θ. Otherwise
flows f^n, times θ_n and M_n → ∞ violate it; V^n ≤ (1 + UT₀)M_n on the window, and Lemma 1' (shift θ_n, scale
M_n) gives a fluid limit with v(0) ≤ 1 and v(T₀) ≥ 3/4. Fix M ≥ M₀ and θ_k := kT₀M. Then V(0) = 0, by induction
V(θ_k) ≤ M for all k, and V ≤ (1 + UT₀)M in between, since V grows at rate at most U. ∎

**Proposition 8 (one bottleneck layer).** Let the nodes form layers S, A, B, T with edges only from S to A
(access), from A to B (bottlenecks) and from B to T (egress), parallel edges allowed, sources in S and sinks in T.
Let every access edge leaving s have capacity at least the total rate of the commodities with source s, and every
egress edge leaving b capacity at least the total capacity of the bottleneck edges entering b. If the inflow is
strictly feasible, every IDE flow from the empty network has bounded volume.

*Proof.* An access edge receives at most its capacity and an egress edge at most the capacity entering its tail, so
neither ever holds a queue. Commodity i can only use an egress edge into t_i (other sinks have no outgoing edges), so
in a fluid limit λ^i_b = 0 at every node b that commodity i can reach, and λ^i_{s_i} = λ^i_a whenever commodity i
passes through a. Let Ψ := Σ_e q_e²/(2ν_e) and W_e := q_e/ν_e. Then Ψ' = Σ_e W_e A'_e − v a.e., with v = Σ_e q_e,
since D'_e = ν_e where q_e > 0. A bottleneck edge e = ab that commodity i enters is active for i, so
W_e = λ^i_a − λ^i_b = λ^i_{s_i}, and every unit of commodity i enters exactly one bottleneck edge, so
Σ_e W_e A'_e = Σ_i r_i λ^i_{s_i}. Each label is at most the waiting time along any path, so
Σ_i r_i λ^i_{s_i} ≤ Σ_{i,e} x^i_e W_e ≤ (1 − ε) Σ_e ν_e W_e = (1 − ε) v. Hence Ψ' ≤ −ε v. As Ψ ≤ v²/(2ν_min),
(√Ψ)' ≤ −ε (ν_min/2)^{1/2} while Ψ > 0, so a fluid limit with v(0) ≤ 1 is empty from time 1/(ε ν_min) on, and
Lemma A applies. ∎

The class contains several origin-destination pairs that share a pool of parallel links, each pair with its own
access and egress edges. `sim/check_multisink.py` approximates IDE in discrete time (step 0.1, FIFO point queues,
labels recomputed every step) on 40 random layered instances with two to four commodities at 0.8 of the largest
concurrent flow, and asserts that Ψ never rises beyond transit slack from large initial queues, that the queues drain
within the time bound of the proof, and that the volume from the empty network stops growing.

## 13. Theorem 6b: depth-2 trees whose inner segments can queue

Out-trees of segments as in Section 10, with constant inflow u = κ = Σ_{leaves} c_λ, leaves ending at t, and every
inner segment *strictly loose*: κ_σ < c_σ, where κ_σ is the sum of the leaf bottlenecks below σ. Unlike Section 10,
c_σ < κ is allowed, so inner segments can hold queues. The tree has *depth 2* (every inner segment starts at s and
all its children are leaves), and every segment is *simple*: its first edge has the smallest capacity, ν_{σ1} = c_σ
(single edges are simple). W_σ is the waiting time of σ, label_σ = T_σ + W_σ, x_σ its inflow rate, X_σ the
cumulative inflow, and for an inner segment R_σ := label_σ + ℓ_{w_σ} is its route label.

**Facts for a simple segment.** (S1) Only the first edge ever queues, since every later edge receives at most
ν_{σ1} ≤ its own capacity; so W_σ = q_{σ1}/c_σ and c_σ W_σ ≤ Ψ_σ ≤ c_σ W_σ + P_σ. (S2) a.e. W_σ' = x_σ/c_σ − 1 where
W_σ > 0, and W_σ' = 0, x_σ ≤ c_σ where W_σ = 0; hence W_σ' ≥ −1 and W_σ' + 1 ≥ x_σ/c_σ. (S3) Flow entering at θ
leaves at θ + label_σ(θ), and the exit rate at θ is c_σ if W_σ(θ − T_σ) > 0 and x_σ(θ − T_σ) otherwise.

**Lemma N (the node below an inner segment).** Let σ be inner, w = w_σ, a the arrival rate at w and
ρ_σ := max(0, c_σ/min_k c_k − 1) over the children k. Then a.e. ℓ_w' ≥ a/κ_σ − 1, ℓ_w' ≥ −1 and ℓ_w' ≤ ρ_σ.

*Proof.* At a.e. θ every child k with label_k = ℓ_w has label_k' = ℓ_w', and only these active children receive
flow. If all of them have a queue, x_k = c_k (1 + ℓ_w') by (S2), so a = c_A (1 + ℓ_w') with c_A ≤ κ_σ the sum of their
bottlenecks. Otherwise ℓ_w' = 0, the queued active children receive exactly c_k and the others at most c_k, so
a ≤ c_A ≤ κ_σ. In both cases ℓ_w' ≥ a/κ_σ − 1. The other two bounds follow from (S2) and a ≤ c_σ (S3). ∎

**Lemma G (two monotone potentials).** For a root leaf λ, g_λ(θ) := label_λ(θ) + θ − X_λ(θ)/c_λ is non-decreasing.
For an inner σ, Γ_σ(θ) := W_σ(θ − T_σ) + ℓ_{w_σ}(θ) + θ − X_σ(θ − T_σ)/c_σ is non-decreasing (W, X := 0 at
negative times).

*Proof.* g_λ' = W_λ' + 1 − x_λ/c_λ ≥ 0 by (S2). For Γ_σ: if W_σ(θ − T_σ) > 0, then a(θ) = c_σ > κ_σ by (S3), so
ℓ_w' ≥ 0 by Lemma N, and the remaining terms cancel by (S2). If W_σ(θ − T_σ) = 0, then a(θ) = x_σ(θ − T_σ) and
Γ_σ' ≥ a/κ_σ − 1 + 1 − a/c_σ ≥ 0. ∎

**Lemma P.** For θ₁ ≤ θ₂: label_λ(θ₁) ≤ label_λ(θ₂) + (θ₂ − θ₁) for a leaf, and
R_σ(θ₁) ≤ R_σ(θ₂) + (θ₂ − θ₁) + κ T_σ/c_σ for an inner σ.

*Proof.* The first from W' ≥ −1. For the second, W_σ(θ − T_σ) + ℓ_w(θ) + θ is non-decreasing by Lemma G, and
W_σ(θ) − W_σ(θ − T_σ) lies in [−T_σ, max(0, κ/c_σ − 1) T_σ] by (S2) and x_σ ≤ κ (if c_σ ≥ κ, then W_σ ≡ 0). ∎

**Lemma OL (an inner segment above a small leaf).** Let σ be inner and suppose a child j has Ψ_j(b) ≤ K. Then
Ψ_σ(b) ≤ B_OL(K), an explicit constant of the network and K.

*Proof.* Let ε := c_σ − κ_σ > 0 and let K₀ be the constant of Fact F (Section 8.3) taken over σ and its children, so
that Fact F applies to σ as well. Put h := (Ψ_σ(b) − K₀)/u; if h ≤ 0 we
are done. As Ψ_σ' ≤ u, Ψ_σ > K₀ on (b − h, b], so σ exits at rate c_σ there (Fact F), and h ≤ b. Peel the children:
I^q := {k : Ψ_k(b) > K'_q}, τ_q the last feed time of a child in I^q, attained by i*. On (max(τ_q, b − h), b] the
other children receive all the inflow of w, at least κ_σ + ε, and exit at most κ_σ − c(I^q), so they gain at least
ε per unit time and hold at most n_σ K'_q at b (n_σ children). Hence either h ≤ n_σ K'_q/ε, or
b − τ_q ≤ n_σ K'_q/ε, and then label_{i*}(τ_q) = ℓ_w(τ_q) ≤ label_j(τ_q) ≤ T_j + K/c_j + (b − τ_q), so
Ψ_{i*}(b) ≤ K'_{q+1} := max(K'_q, ν̄ (D + K/c_min + n_σ K'_q/ε) + P) with K'_0 := max(K, K₀) and I^{q+1} ⊆ I^q ∖ {i*}.
If I^q becomes empty, the volume of the children is at most n_σ K'_{n_σ−1} at b, while it grew by at least εh on
(b − h, b]. In all cases h ≤ n_σ K'_{n_σ−1}/ε, and B_OL := K₀ + u n_σ K'_{n_σ−1}/ε. ∎

**Proposition 6c (the drain behind an inner segment is short).** Let b ≥ 0 and A ≥ 0 with

  ℓ_s(θ) ≤ A + b − θ   for all θ ∈ [0, b].                                                           (*)

Let r be an inner segment with an arrival at w_r in [0, b], τ ≤ b the last such arrival, and y the time at which
the flow arriving at τ entered r (r is active at y). With S the sum of the bottlenecks of all root segments and
C_in := Σ_{inner σ} c_σ (1 + ρ_σ) T_σ,

  b − y ≤ (S (A + b − τ) + C_in)/κ   and   ℓ_{w_r}(τ) ≤ A + (b − τ) + ρ_r (τ − y).

*Proof.* By (S3) τ − y = label_r(y) ≤ ℓ_s(y), so G := A + b − y − ℓ_s(y) ≤ A + b − τ. A root leaf λ fed in [y, b],
last at θ_λ, is active there, so label_λ(θ_λ) + θ_λ = ℓ_s(θ_λ) + θ_λ ≤ A + b by (*), while label_λ(y) ≥ ℓ_s(y). By
Lemma G, X_λ(θ_λ) − X_λ(y) ≤ c_λ (label_λ(θ_λ) + θ_λ − label_λ(y) − y) ≤ c_λ G. For an inner σ fed in [y, b], last at
θ_σ, Lemma G between y + T_σ and θ_σ + T_σ, with ℓ_w(θ_σ + T_σ) ≤ ℓ_w(θ_σ) + ρ_σ T_σ and ℓ_w(y + T_σ) ≥ ℓ_w(y) − T_σ
(Lemma N), gives X_σ(θ_σ) − X_σ(y) ≤ c_σ ((R_σ(θ_σ) + θ_σ) − (R_σ(y) + y) + (1 + ρ_σ) T_σ) ≤ c_σ (G + (1 + ρ_σ) T_σ),
since R_σ(θ_σ) = ℓ_s(θ_σ) and R_σ(y) ≥ ℓ_s(y). The source sends κ (b − y) into the root segments during [y, b], so
κ (b − y) ≤ S G + C_in. Finally ℓ_{w_r}(y) = ℓ_s(y) − (τ − y) ≤ A + b − τ by (*), and ℓ_{w_r} rises at rate at most
ρ_r (Lemma N). ∎

**Theorem 6b.** Let the tree have depth 2, simple segments and strictly loose inner segments, and u = κ. Then
every IDE flow from the empty network has bounded volume, with an explicit bound in terms of the network.

*Proof.* Run the record argument of Theorem 3b (Section 8.3) with all n segments as units: Steps 1 to 3, (2) and
Fact F hold for every segment, since each is a path fed at rate at most u from the empty state, and (Y1) holds
because a big unit that is not fed exits at its bottleneck, and its exit leaves the volume of the big units: every
child that is big is not fed after τ either. This gives a
record time b, a leaf j with Ψ_j(b) ≤ K₀, and for each peeling level q a unit i* fed last at τ with
b − τ ≤ Δ_q := ((n − 1) K_q + δ')/c_min. First, (*) holds with A* := (largest transit time of a route) +
(K₀ + B_OL(K₀))/c_min + max_σ κ T_σ/c_σ: if j is a root leaf, ℓ_s(θ) ≤ T_j + Ψ_j(θ)/c_j ≤ T_j + K₀/c_j + (b − θ),
since a leaf loses volume at rate at most c_j; if j lies below r₀, use Lemma P for r₀ and
R_{r₀}(b) ≤ T_{r₀} + B_OL(K₀)/c_{r₀} + T_j + K₀/c_j (Lemma OL). Then (Y2) holds with a constant:
- i* fed at s: label_{i*}(τ) ≤ ℓ_s(τ) ≤ A* + Δ_q.
- i* fed at w_r while some child k of r is not big: label_{i*}(τ) ≤ label_k(τ) ≤ D + K_q/c_min + Δ_q.
- i* fed at w_r and all children of r big: no flow reaches w_r after τ (it would feed a child later), so
  Proposition 6c gives label_{i*}(τ) = ℓ_{w_r}(τ) ≤ A* + Δ_q + ρ̄ (S (A* + Δ_q) + C_in)/κ.
In all cases Ψ_{i*}(b) ≤ Ψ_{i*}(τ) ≤ ν̄ label_{i*}(τ) + P, which defines K_{q+1}, and the rest of the proof of
Theorem 3b applies word for word. ∎

`sim/check_depth2.py` simulates random depth-2 trees of simple segments with strictly loose inner segments that
queue (c_σ < κ), exactly, from the empty network, and asserts the monotonicity of Lemma G, the drain bound and the
label bound of Proposition 6c at every phase start.

## 14. Theorem 6c: any depth, one queue-capable segment per route

Out-trees of segments as in Section 13 (constant inflow u = κ, leaves end at t), now of any depth. For a node v let
the *rate bound* be ā_s := κ and ā_{w_σ} := min(c_σ, ā_{a_σ}). By (S3) and induction, the arrival rate at v and the
inflow of every segment starting at v are at most ā_v. An inner segment σ is a *delay line* if c_σ ≥ ā_{a_σ}: its
inflow never exceeds any of its capacities, so it never queues, label_σ ≡ T_σ, and its exit at θ is x_σ(θ − T_σ).
Otherwise σ is *queue-capable*.

**Theorem 6c.** Let u = κ, let every leaf and every queue-capable segment be simple, let every queue-capable
segment be strictly loose (κ_σ < c_σ), and let every route from s to a leaf contain at most one queue-capable
segment. Then every IDE flow from the empty network has bounded volume, with an explicit bound in terms of the
network.

This contains Theorem 6b and, at u = κ with simple leaves, Theorem 6, and adds for example queue-capable root segments above
subtrees of delay lines of any depth, and queue-capable segments at any depth below delay lines.

**Constants (from the leaves up).** Leaf λ: β_λ := c_λ, e_λ := 0. For an inner σ with end w: b_w := Σ_{children k}
β_k and E_w := 2 max_k e_k; for a delay line β_σ := b_w and e_σ := ā_{a_σ} T_σ/b_w + E_w; for a queue-capable σ,
γ_σ := c_σ/ā_{a_σ} < 1, 1/β_σ := (1 − γ_σ)/c_σ + γ_σ/b_w and e_σ := c_σ T_σ/b_w + E_w. Under the assumptions of
Theorem 6c, the subtree below a queue-capable σ has only delay lines and leaves, so b_w = κ_w at every node w in it
(induction), and therefore

  (B')  b_{w_σ} ≤ c_σ for every queue-capable σ,   hence b_{w_σ} ≤ β_σ ≤ c_σ.

ρ̄ is the largest sum, over a route from s, of (ā_{a_σ}/c_σ − 1)⁺ over its queue-capable segment and its leaf. By
(S2), every route label and hence every ℓ_v satisfies ℓ_v(θ₂) ≤ ℓ_v(θ₁) + ρ̄ (θ₂ − θ₁) for θ₁ ≤ θ₂. H is the largest
transit time of a route.

**Lemma R\* (integrated potentials).** Assume (B'). For every segment k (route label R_k := label_k + ℓ_{w_k},
ℓ_t := 0) and every inner node w (cumulative arrivals A_w), and θ₁ ≤ θ₂,

  R_k(θ₂) + θ₂ − R_k(θ₁) − θ₁ ≥ (X_k(θ₂) − X_k(θ₁))/β_k − e_k,
  ℓ_w(θ₂) + θ₂ − ℓ_w(θ₁) − θ₁ ≥ (A_w(θ₂) − A_w(θ₁))/b_w − E_w.

*Proof.* Induction on height. For a leaf this is Lemma G (g_λ is non-decreasing). Node w whose children satisfy the
first inequality: (i) since X_k is non-decreasing, R_k + θ falls by at most e_k, so ℓ_w + θ = min_k (R_k + θ) falls by
at most ε := max_k e_k (take the minimizer at the later time). (ii) Let J be the children fed in [θ₁, θ₂] and t_k the
essential supremum of the feed times of k there. By activity and continuity R_k(t_k) = ℓ_w(t_k), so
ℓ_w(t_k) + t_k ≥ R_k(θ₁) + θ₁ + ΔX_k/β_k − e_k ≥ ℓ_w(θ₁) + θ₁ + ΔX_k/β_k − e_k, and ℓ_w(θ₂) + θ₂ ≥ ℓ_w(t_k) + t_k − ε by
(i). For the k ∈ J with the largest ΔX_k/β_k, this ratio is at least Σ_J ΔX_k/Σ_J β_k ≥ ΔA_w/b_w, since every arrival at
w in [θ₁, θ₂] enters a child in J. This is the second inequality with E_w = 2ε (if J is empty, ΔA_w = 0 and (i)
suffices).
Inner σ with end w, given the second inequality at w: let O_σ := X_σ − c_σ W_σ be the cumulative outflow of its queue
(S1). It is non-decreasing with rate at most c' (c' := c_σ if σ is queue-capable, c' := ā_{a_σ} for a delay line, where
O_σ = X_σ), and A_w(θ) = O_σ(θ − T_σ) by (S3), so ΔA_w ≥ ΔO_σ − c' T_σ. With W_σ = (X_σ − O_σ)/c_σ,

  Δ(R_σ + θ) = Δ(W_σ + θ) + Δℓ_w ≥ ΔX_σ/c_σ + ΔO_σ (1/b_w − 1/c_σ) − c' T_σ/b_w − E_w.

For a delay line O_σ = X_σ and W_σ = 0, which gives ΔX_σ/b_w − e_σ. For a queue-capable σ the coefficient of ΔO_σ is
non-negative by (B'), and ΔO_σ ≥ γ_σ ΔX_σ: if t* is the last time in [θ₁, θ₂] with an empty queue, O_σ gains at least
the inflow on [θ₁, t*] and grows at rate c_σ ≥ γ_σ x_σ on [t*, θ₂] (x_σ ≤ ā_{a_σ}); if there is no such time,
ΔO_σ = c_σ Δθ ≥ γ_σ ΔX_σ. This gives the first inequality for σ. ∎

**Lemma Ab (absorption at the source).** Assume (B') and (*) ℓ_s(θ) ≤ A + b − θ on [0, b]. Then for every y ∈ [0, b],
with S := Σ_{root σ} β_σ and C := Σ_{root σ} β_σ e_σ,

  κ (b − y) ≤ S (A + b − y − ℓ_s(y)) + C.

*Proof.* A root segment σ fed in [y, b], last at θ_σ, has R_σ(θ_σ) = ℓ_s(θ_σ) ≤ A + b − θ_σ and R_σ(y) ≥ ℓ_s(y), so Lemma R\*
gives X_σ(θ_σ) − X_σ(y) ≤ β_σ (A + b − y − ℓ_s(y) + e_σ). The source sends κ (b − y) into the root segments. ∎

**Lemma TT (travel time against the label).** Let flow that leaves s at y_s pass the segments σ₁, ..., σ_m and then
σ_{m+1} = q, entering σ_i at t_{i−1} (t₀ = y_s, t_i = t_{i−1} + label_{σ_i}(t_{i−1}) by (S3)), and reach w_q at τ; let
y_q := t_m. If several entry times lead to the same exit time (a segment holding a queue with no inflow), take
the one at which the segment is active, a limit of feed times. Then

  ℓ_{w_q}(τ) ≤ ℓ_s(y_s) + (ρ̄ − 1)(τ − y_s)   and   (τ − y_s) − ℓ_s(y_s) ≤ ρ̄ (y_q − y_s).

*Proof.* Activity gives ℓ_{v_{i−1}}(t_{i−1}) = (t_i − t_{i−1}) + ℓ_{v_i}(t_{i−1}). With ℓ_{v_i}(t_i) ≤ ℓ_{v_i}(t_{i−1}) +
ρ̄ (t_i − t_{i−1}), summing over all m + 1 segments gives the first inequality. Reading the Lipschitz bound the other way
for i ≤ m gives ℓ_s(y_s) ≥ ℓ_{v_m}(y_q) + (1 − ρ̄)(y_q − y_s), and ℓ_{v_m}(y_q) = label_q(y_q) + ℓ_{w_q}(y_q) ≥ τ − y_q. ∎

**Lemma OL\*.** Let q be queue-capable with ε := c_q − κ_q > 0, let the subtree below w_q consist of delay lines (total
transit time T_in(q)) and n_q leaves, and let a leaf j below q have Ψ_j(b) ≤ K. With K₀ the constant of Fact F over q and the segments below it,
Ψ_q(b) ≤ K₀ + ā_{a_q} (n_q K'_{n_q−1} + c_q T_in(q))/ε with K'_0 := max(K, K₀) and
K'_{p+1} := max(K'_p, ν̄ (D + K/c_min + (ρ̄ + 2) H + (n_q K'_p + c_q T_in(q))/ε) + P).

*Proof.* As Lemma OL (Section 13), with h := (Ψ_q(b) − K₀)/ā_{a_q}, and two changes. On (max(τ_p, b − h), b] the node w_q
receives c_q (Fact F and (S3)), the leaves in I^p receive nothing, and the other leaves exit at most κ_q − c(I^p), so
the volume of the delay lines (at most c_q T_in(q)) and of the leaves outside I^p grows at rate at least ε. And for
i* fed at τ_p from a node a of the subtree, the first inequality of Lemma TT along the delay lines from w_q and the
route to j give label_{i*}(τ_p) ≤ ℓ_a(τ_p) ≤ T_j + K/c_j + (b − τ_p) + (ρ̄ + 2) H. ∎

*Proof of Theorem 6c.* Run the record argument of Theorem 6b with all n segments as units (a delay line holds at most
ā T ≤ K₀ and is never big): a record time b, a leaf j with Ψ_j(b) ≤ K₀, and at level p the unit i* fed last at τ from
a node a, with b − τ ≤ Δ_p := ((n − 1) K_p + δ')/c_min.
*The pin (*).* Let σ₁ be the root segment on the route to j. By Lemma R\*, ℓ_s(θ) ≤ R_{σ₁}(θ) ≤ R_{σ₁}(b) + (b − θ) + e_{σ₁},
and R_{σ₁}(b) is at most the route label to j at b: transit times, at most one queue-capable q₀ with
W_{q₀}(b) ≤ B_{OL\*}(K₀)/c_{q₀} (Lemma OL\*), and label_j(b) ≤ T_j + K₀/c_j. So (*) holds with
A* := H + D + (K₀ + B_{OL\*}(K₀))/c_min + max_σ e_σ.
*(Y2) with a constant.* If the route from s to a has no queue-capable segment, Lemma TT along delay lines (y_s = τ minus
the transit time from s to a) gives label_{i*}(τ) ≤ ℓ_a(τ) ≤ A* + Δ_p + ρ̄ H. Otherwise let q be the queue-capable
segment on it. The flow feeding i* at τ reached w_q at τ' := τ − H(w_q → a) and left s at y_s with y_q − y_s ≤ H. By
Lemma TT, ℓ_s(y_s) ≥ τ' − y_s − ρ̄ H, so Lemma Ab with y = y_s gives

  b − y_s ≤ Y_p := (S (A* + Δ_p + (ρ̄ + 1) H) + C)/κ,

and the first inequality of Lemma TT with ℓ_s(y_s) ≤ A* + (b − y_s), followed by the delay lines from w_q to a, gives
label_{i*}(τ) ≤ ℓ_a(τ) ≤ Λ_p := A* + (1 + (ρ̄ − 1)⁺) Y_p + ρ̄ H. In all cases Ψ_{i*}(b) ≤ Ψ_{i*}(τ) ≤ ν̄ Λ_p + P, which
defines K_{p+1} (with the maximum with K_p), and the rest of the proof of Theorem 3b applies word for word. ∎

`sim/check_depth3.py` simulates random trees of depth 3 in the class of Theorem 6c exactly from the empty network and
asserts both inequalities of Lemma R\* (as drawdowns of the potentials), Lemma Ab for all pairs y ≤ b, and both
inequalities of Lemma TT, after tracing the flow back to the source.

## 15. Theorem 6d: several queue-capable segments on a route

Setting and constants of Section 14 (leaves and queue-capable segments simple, queue-capable segments strictly loose,
u = κ), now with any number of queue-capable segments on a route. For a node v let ρ_v be the largest sum, over a
route from v, of (ā_{a_σ}/c_σ − 1)⁺ over its queue-capable segments and its leaf, so that
ℓ_v(θ₂) ≤ ℓ_v(θ₁) + ρ_v (θ₂ − θ₁) for θ₁ ≤ θ₂, and ρ_v ≤ ρ̄. For a queue-capable q let π_q be the product of (1 + ρ_{w_σ})
over the queue-capable σ strictly above q (1 if there is none), π̄ := max_q π_q, and λ := 1 − κ/S with S, C as in
Lemma Ab (S ≥ κ, since b_w ≥ κ_w by induction). Two conditions:

- **(B'ₛ)** b_{w_σ} < c_σ for every queue-capable σ;
- **(C)** λ π̄ < 1.

Both hold automatically in the class of Theorem 6c (π̄ = 1, and b_w = κ_w < c_σ there).

**Theorem 6d.** Let u = κ, let every leaf and every queue-capable segment be simple, let every queue-capable segment
be strictly loose, and let (B'ₛ) and (C) hold. Then every IDE flow from the empty network has bounded volume, with an
explicit bound in terms of the network.

**Lemma Ab'.** Under the hypotheses of Lemma Ab, ℓ_s(y) ≤ A + C/S + λ (b − y) for all y ∈ [0, b].
*Proof.* Rearrange κ (b − y) ≤ S (A + b − y − ℓ_s(y)) + C. ∎

**Lemma TT\*.** Let flow that leaves s at y_s = t₀ pass σ₁, ..., σ_m and then the queue-capable q, entering σ_i at
t_{i−1}, entering q at t_m and reaching w_q at τ' (entry times chosen as in Lemma TT), and let H_dl be the transit
time of the delay lines among σ₁, ..., σ_m. Then

  τ' − y_s ≤ π_q (ℓ_s(y_s) + ρ̄ H_dl)   and   ℓ_{w_q}(τ') ≤ max(1, ρ̄) π_q (ℓ_s(y_s) + ρ̄ H_dl).

*Proof.* Put e_i := (t_i − t₀) + ℓ_{v_i}(t_i), so e₀ = ℓ_s(y_s). Activity gives ℓ_{v_{i−1}}(t_{i−1}) = (t_i − t_{i−1}) +
ℓ_{v_i}(t_{i−1}), hence e_i ≤ e_{i−1} + ρ_{v_i} (t_i − t_{i−1}). For a delay line t_i − t_{i−1} = T_{σ_i}. For a
queue-capable σ_i, t_i − t_{i−1} = label_{σ_i}(t_{i−1}) ≤ ℓ_{v_{i−1}}(t_{i−1}) ≤ e_{i−1}, so e_i ≤ (1 + ρ_{v_i}) e_{i−1}. By
induction e_m ≤ π_q (e₀ + ρ̄ H_dl). Activity at a_q gives τ' − t_m = label_q(t_m) ≤ ℓ_{a_q}(t_m), so τ' − y_s ≤ e_m, and
ℓ_{w_q}(τ') ≤ ℓ_{w_q}(t_m) + ρ̄ (τ' − t_m) = ℓ_{a_q}(t_m) + (ρ̄ − 1) label_q(t_m) ≤ max(1, ρ̄) e_m. ∎

**Lemma TT2.** Assume (B'), (C), (*) on [0, b] with constant A, and the flow of Lemma TT\* with τ' ≤ b. Then

  ℓ_s(y_s) ≤ (A + C/S + λ (b − τ') + λ π_q ρ̄ H_dl)/(1 − λ π_q).

*Proof.* With L := ℓ_s(y_s), Lemma Ab' at y = y_s and Lemma TT\* give
L ≤ A + C/S + λ ((b − τ') + (τ' − y_s)) ≤ A + C/S + λ (b − τ') + λ π_q (L + ρ̄ H_dl). Solve for L, using λ π_q < 1. ∎

**Lemma OLB (a queue-capable segment above a pinned node).** Let u be queue-capable and simple with
b_w < c_u for w := w_u, let (B') hold below w, let k be a child of w and C_w := Σ_{children k' of w} β_{k'} e_{k'}. Then

  Ψ_u(b) ≤ c_u T_u + ā_{a_u} (T_u + (b_w (R_k(b) + e_k) + C_w)/(c_u − b_w)).

*Proof.* The volume of u outside the queue of its first edge has left that queue during the last T_u at rate at most
c_u (S1, S3), so Ψ_u ≤ c_u W_u + c_u T_u. Put h := (Ψ_u(b) − c_u T_u)/ā_{a_u} and assume h > T_u. As Ψ_u' ≤ ā_{a_u} and
Ψ_u(0) = 0, W_u > 0 on (b − h, b] and h ≤ b, so by (S3) the node w receives exactly c_u on [y, b], y := b − h + T_u. By
Lemma R\* for k, ℓ_w(θ) ≤ R_k(θ) ≤ A_w + b − θ for θ ≤ b, with A_w := R_k(b) + e_k. A child k' of w fed in [y, b], last at
θ_{k'}, has R_{k'}(θ_{k'}) = ℓ_w(θ_{k'}) ≤ A_w + b − θ_{k'} and R_{k'}(y) ≥ 0, so Lemma R\* gives
ΔX_{k'} ≤ β_{k'} (A_w + b − y + e_{k'}). Every arrival at w in [y, b] enters such a child, so
c_u (b − y) ≤ b_w (A_w + b − y) + C_w, that is (c_u − b_w)(h − T_u) ≤ b_w A_w + C_w. ∎

**The pin for any leaf.** Let j be a leaf with Ψ_j(b) ≤ K on the route s = v₀ →σ₁→ ... →σ_r = j. Put B_r := T_j + K/c_j
and, for i = r − 1, ..., 1, B_i := T_{σ_i} + B_{i+1} for a delay line and B_i := T_{σ_i} + Ψ̄_i/c_{σ_i} + B_{i+1} for a
queue-capable σ_i, where Ψ̄_i is the bound of Lemma OLB for u = σ_i, k = σ_{i+1} and R_k(b) ≤ B_{i+1}. Since W ≤ Ψ/c (S1),
R_{σ_i}(b) ≤ B_i for all i, and Lemma R\* for σ₁ gives (*) with A*(K) := B₁ + e_{σ₁}.

*Proof of Theorem 6d.* As the proof of Theorem 6c, with two changes. The pin (*) holds with A* := A*(K₀). For the unit
i* fed last at τ from a node a with b − τ ≤ Δ_p: if the route from s to a has no queue-capable segment, as in
Theorem 6c. Otherwise let q be the lowest queue-capable segment on it and τ' := τ − H(w_q → a), so b − τ' ≤ Δ_p + H.
Lemma TT2 gives L_p := ℓ_s(y_s) ≤ (A* + C/S + λ (Δ_p + H) + λ π̄ ρ̄ H)/(1 − λ π̄), Lemma TT\* gives
ℓ_{w_q}(τ') ≤ max(1, ρ̄) π̄ (L_p + ρ̄ H), and the delay lines from w_q to a give
label_{i*}(τ) ≤ ℓ_a(τ) ≤ Λ_p := max(1, ρ̄) π̄ (L_p + ρ̄ H) + (ρ̄ − 1)⁺ H. Then
K_{p+1} := max(K_p, ν̄ Λ_p + P, ν̄ (A* + Δ_p + ρ̄ H) + P), and the rest of the proof of Theorem 3b applies word for
word. ∎

`sim/check_depth3.py` also simulates random depth-3 trees with two queue-capable segments on a route that satisfy
(B'ₛ) and (C), and asserts there, besides the inequalities of Section 14, Lemma TT\*, the bound of Lemma TT2 and
Lemma OLB.
