import SsspFlow.ExactSize
import SsspFlow.ExactDist

/-!
# The flows of the passes are st-flows of the network

For a planar network `N` with a simple path `R` from `s = v 0` to `t = v L`, the passes work with face potentials:
the flow of potentials `ψ` on the faces with `J` units along `R` is `flow R.plane ψ J`, and `R.plane.Feas c y` asks
for potentials whose flow of value `y` is below the capacities `c`. This file connects these flows to the st-flows of
the network itself.

* `RPath.IsStFlow`: an antisymmetric function on the darts whose net outflow is `y` at `s`, `-y` at `t` and `0` at
  every other node.
* `RPath.flow_isStFlow`: the flow of any face potentials with `J` units along `R` is an st-flow of value `J`.
* `RPath.feas_of_stFlow`: on a planar connected network, an st-flow of value `y` below `c` gives `Feas c y`.
* `RPath.isMaxStFlow`: hence a largest feasible value in the potential form is the maximum st-flow value.
* `RPath.exists_maxStFlow`: the maximum st-flow value exists and is the capacity of a closed chain of the dual map
  with `σ`-sum 1.
* `RPath.exact_stFlow`: under `Plane.Exact`, the flow of the floor potentials of step 3 is an integer st-flow of
  value `λ` below the capacities on every dart, and no st-flow below the capacities has a larger value.
* `triPath_stFlow`: on the triangle with capacity 3 on every dart there is an st-flow of value 6 below the
  capacities, and none of value 7.
-/

set_option autoImplicit false

namespace SsspFlow.Congest

open FlowScaling

variable {V : Type} [Fintype V] [DecidableEq V] {N : Net V}

namespace Net

/-- The net outflow of `f` at the node `u`. -/
def netOut (f : N.G.Dart → ℤ) (u : V) : ℤ := ∑ x ∈ Finset.univ.filter (fun x : N.G.Dart => x.fst = u), f x

/-- An st-flow of value `y` from `v 0` to `v L`: antisymmetric on the two darts of an edge, with net outflow `y` at
`v 0`, `-y` at `v L` and `0` at every other node. -/
def RPath.IsStFlow (R : N.RPath) (f : N.G.Dart → ℤ) (y : ℤ) : Prop :=
  (∀ x, f x.symm = -f x) ∧
    ∀ u, netOut f u = (if u = R.v 0 then y else 0) - (if u = R.v R.L then y else 0)

theorem netOut_eq (f : N.G.Dart → ℤ) (u : V) :
    netOut f u = ∑ x, (if x.fst = u then (1 : ℤ) else 0) * f x := by
  unfold netOut
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp

/-- Gradients of face potentials vanish against functions that are constant at every node. -/
theorem sum_grad (θ : N.toRot.dual.Vertex → ℤ) (q : N.G.Dart → ℤ) (hq : ∀ x, q (N.rotPerm x) = q x) :
    ∑ y, q y * (θ (N.toRot.dual.tail y.symm) - θ (N.toRot.dual.tail y)) = 0 := by
  have ht : ∀ z : N.G.Dart, N.toRot.dual.tail z.symm = N.toRot.dual.tail (N.rotPerm.symm z) := fun z => by
    have h := N.toRot.dual.tail_rot (N.rotPerm.symm z)
    have e : N.toRot.dual.rot (N.rotPerm.symm z) = z.symm := by
      show (N.rotPerm (N.rotPerm.symm z)).symm = z.symm
      rw [Equiv.apply_symm_apply]
    rw [e] at h
    exact h
  have h1 : ∑ y, q y * θ (N.toRot.dual.tail y.symm) = ∑ y, q y * θ (N.toRot.dual.tail y) := by
    calc ∑ y, q y * θ (N.toRot.dual.tail y.symm)
        = ∑ y, q y * θ (N.toRot.dual.tail (N.rotPerm.symm y)) :=
          Finset.sum_congr rfl fun y _ => by rw [ht]
      _ = ∑ y, q (N.rotPerm y) * θ (N.toRot.dual.tail (N.rotPerm.symm (N.rotPerm y))) :=
          (Equiv.sum_comp N.rotPerm fun y => q y * θ (N.toRot.dual.tail (N.rotPerm.symm y))).symm
      _ = ∑ y, q y * θ (N.toRot.dual.tail y) :=
          Finset.sum_congr rfl fun y _ => by rw [hq, Equiv.symm_apply_apply]
  simp only [mul_sub, Finset.sum_sub_distrib, h1, sub_self]

/-- The darts of `R` against a function that is constant at every node. -/
theorem RPath.sum_sig (R : N.RPath) (hL : 1 ≤ R.L) (q : N.G.Dart → ℤ) (hq : ∀ x, q (N.rotPerm x) = q x) :
    ∑ y, q y * R.sig y = q (R.a 0).symm - q (R.a (R.L - 1)) := by
  have hbL : (R.a (R.L - 1)).fst = R.v R.L := by
    have := R.fst (R.L - 1) (by omega)
    rwa [Nat.sub_add_cancel hL] at this
  have h := N.toRot.sum_count_of_isWalk q hq (R.isWalk_lst (xa := (R.a 0).symm) (R.snd 0 hL) hbL)
  rw [← h]
  exact Finset.sum_congr rfl fun y _ => by rw [R.sig_count]; rfl

theorem RPath.v0_ne_vL (R : N.RPath) (hL : 1 ≤ R.L) : R.v 0 ≠ R.v R.L := fun h => by
  have := R.inj 0 R.L (Nat.zero_le _) le_rfl h
  omega

/-- The net outflow of the darts of `R` with their signs. -/
theorem RPath.netOut_sig (R : N.RPath) (hL : 1 ≤ R.L) (u : V) :
    netOut R.sig u = (if u = R.v 0 then 1 else 0) - (if u = R.v R.L then 1 else 0) := by
  have hbL : (R.a (R.L - 1)).fst = R.v R.L := by
    have := R.fst (R.L - 1) (by omega)
    rwa [Nat.sub_add_cancel hL] at this
  rw [netOut_eq, R.sum_sig hL _ fun x => by by_cases h : x.fst = u <;> simp [h]]
  have h0 : (R.a 0).symm.fst = R.v 0 := R.snd 0 hL
  rw [h0, hbL]
  have e : ∀ w : V, (if w = u then (1 : ℤ) else 0) = if u = w then 1 else 0 := fun w => by
    by_cases h : u = w
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [e, e]

/-- **The flow of face potentials with `J` units along `R` is an st-flow of value `J`.** -/
theorem RPath.flow_isStFlow (R : N.RPath) (hL : 1 ≤ R.L) (ψ : N.toRot.dual.Vertex → ℤ) (J : ℤ) :
    R.IsStFlow (flow R.plane ψ J) J := by
  refine ⟨fun x => flow_rev R.plane ψ J x, fun u => ?_⟩
  have hg := sum_grad ψ (fun x => if x.fst = u then (1 : ℤ) else 0) fun x => by
    by_cases h : x.fst = u <;> simp [h]
  have hs := R.netOut_sig hL u
  rw [netOut_eq] at hs ⊢
  have e : ∀ x : N.G.Dart, (if x.fst = u then (1 : ℤ) else 0) * flow R.plane ψ J x =
      (if x.fst = u then (1 : ℤ) else 0) * (ψ (N.toRot.dual.tail x.symm) - ψ (N.toRot.dual.tail x)) +
        J * ((if x.fst = u then (1 : ℤ) else 0) * R.sig x) := fun x => by
    show _ * (ψ (N.toRot.dual.tail x.symm) - ψ (N.toRot.dual.tail x) + R.sig x * J) = _
    ring
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib, hg, ← Finset.mul_sum, hs]
  split_ifs <;> ring

/-- **An st-flow of value `y` below `c` gives potentials of the passes**, on a planar connected network. -/
theorem RPath.feas_of_stFlow (R : N.RPath) (hpl : N.toRot.Planar) (hcon : N.toRot.Connected) (hL : 1 ≤ R.L)
    {c f : N.G.Dart → ℤ} {y : ℤ} (hf : R.IsStFlow f y) (hle : ∀ x, f x ≤ c x) : R.plane.Feas c y := by
  classical
  set g : N.G.Dart → ℤ := fun x => f x - y * R.sig x with hgdef
  have hgo : ∀ u, netOut g u = 0 := fun u => by
    have a : netOut g u = netOut f u - y * netOut R.sig u := by
      simp only [netOut, hgdef, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [a, hf.2 u, R.netOut_sig hL u]
    split_ifs <;> ring
  obtain ⟨π, h1, h2⟩ := N.toRot.exists_face_potential hpl hcon g
    (fun x => by
      show f x.symm - y * R.sig x.symm = -(f x - y * R.sig x)
      rw [hf.1, R.sig_symm]
      ring)
    (fun q hq => by
      -- `q` is constant at every node, so the sum splits into net outflows of `g`
      have hqc : ∀ x x' : N.G.Dart, x.fst = x'.fst → q x = q x' := fun x x' h =>
        N.toRot.apply_eq_of_tail_eq q hq (N.tail_eq_iff.2 h)
      have split : ∑ x, q x * (g x : ℚ) =
          ∑ u : V, ∑ x ∈ Finset.univ.filter (fun x : N.G.Dart => x.fst = u), q x * (g x : ℚ) :=
        (Finset.sum_fiberwise Finset.univ (fun x : N.G.Dart => x.fst) _).symm
      rw [split]
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases hu : ∃ x₀ : N.G.Dart, x₀.fst = u
      · obtain ⟨x₀, hx₀⟩ := hu
        have e : ∑ x ∈ Finset.univ.filter (fun x : N.G.Dart => x.fst = u), q x * (g x : ℚ) =
            q x₀ * ((netOut g u : ℤ) : ℚ) := by
          rw [netOut]
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [hqc x x₀ ((Finset.mem_filter.1 hx).2.trans hx₀.symm)]
        rw [e, hgo u]
        simp
      · push Not at hu
        refine Finset.sum_eq_zero fun x hx => absurd (Finset.mem_filter.1 hx).2 (hu x))
  have hπd : ∀ x, π (N.toRot.dual.rot x) = π x := fun x => by
    have h := h1 (N.rotPerm x).symm
    change π (N.rotPerm.symm (N.rotPerm x).symm.symm) = π (N.rotPerm x).symm at h
    rw [SimpleGraph.Dart.symm_symm, Equiv.symm_apply_apply] at h
    exact h.symm
  have hdiff : ∀ x : N.G.Dart, π x.symm - π x = g x := fun x => by
    have a := h1 x.symm
    change π (N.rotPerm.symm x.symm.symm) = π x.symm at a
    rw [SimpleGraph.Dart.symm_symm] at a
    rw [← a]
    exact h2 x
  obtain ⟨θ, hθ⟩ : ∃ θ : N.toRot.dual.Vertex → ℤ, ∀ x, θ (N.toRot.dual.tail x) = π x :=
    ⟨fun F => π (N.toRot.dual.exists_tail_eq F).choose, fun x =>
      N.toRot.dual.apply_eq_of_tail_eq π hπd (N.toRot.dual.exists_tail_eq _).choose_spec⟩
  refine ⟨θ, fun e => ?_⟩
  show θ (N.toRot.dual.tail e.symm) - θ (N.toRot.dual.tail e) ≤ c e - R.sig e * y
  rw [hθ, hθ, hdiff e]
  have := hle e
  simp only [hgdef]
  linarith

/-- **A largest feasible value is the maximum st-flow value.** If `λ` is feasible in the potential form of the
passes and no larger value is, then there is an st-flow of value `λ` below `c`, and every st-flow below `c` has
value at most `λ`. -/
theorem RPath.isMaxStFlow (R : N.RPath) (hpl : N.toRot.Planar) (hcon : N.toRot.Connected) (hL : 1 ≤ R.L)
    {c : N.G.Dart → ℤ} {lam : ℤ} (hF : R.plane.Feas c lam) (hmax : ∀ y, R.plane.Feas c y → y ≤ lam) :
    (∃ f, R.IsStFlow f lam ∧ ∀ x, f x ≤ c x) ∧
      ∀ (f : N.G.Dart → ℤ) (y : ℤ), R.IsStFlow f y → (∀ x, f x ≤ c x) → y ≤ lam := by
  obtain ⟨ψ, hψ⟩ := hF
  refine ⟨⟨flow R.plane ψ lam, R.flow_isStFlow hL ψ lam, fun e => ?_⟩, fun f y hf hle =>
    hmax y (R.feas_of_stFlow hpl hcon hL hf hle)⟩
  have := hψ e
  show ψ (R.plane.lft e) - ψ (R.plane.rgt e) + R.plane.σ e * lam ≤ c e
  linarith

/-- **Part 4 of the Exactness Lemma on the network.** Under `Plane.Exact`, for distances `dr` of the reduced lengths
attained along chains of fewer than `M` darts, the flow of the floor potentials is an integer st-flow of value `λ`
below the capacities on every dart, and every st-flow below the capacities has value at most `λ`. -/
theorem RPath.exact_stFlow (R : N.RPath) (hpl : N.toRot.Planar) (hcon : N.toRot.Connected) (hL : 1 ≤ R.L)
    {c : N.G.Dart → ℤ} {lam : ℤ} {M : ℕ} {S β : ℤ} {Φ : N.toRot.dual.Vertex → ℤ}
    (hex : R.plane.Exact c lam M S β Φ) (f₀ : N.toRot.dual.Vertex) (dr : N.toRot.dual.Vertex → ℤ)
    (hdr : ∀ e, dr (R.plane.lft e) ≤ dr (R.plane.rgt e) + R.plane.red S ((β + S - 1) / S) β c Φ e)
    (hQ : ∀ x, ∃ Q, R.plane.Chain Q f₀ x ∧ Q.length < M ∧
      (Q.map (R.plane.red S ((β + S - 1) / S) β c Φ)).sum = dr x) :
    R.IsStFlow (flow R.plane (fun x => (dr x - Φ f₀ + Φ x) / S) lam) lam ∧
      (∀ e, flow R.plane (fun x => (dr x - Φ f₀ + Φ x) / S) lam e ≤ c e) ∧
      ∀ (f : N.G.Dart → ℤ) (y : ℤ), R.IsStFlow f y → (∀ x, f x ≤ c x) → y ≤ lam := by
  obtain ⟨⟨hlam, -⟩, hfl, hmax⟩ := hex
  have hle := hfl f₀ dr hdr hQ
  rw [hlam] at hle hmax
  exact ⟨R.flow_isStFlow hL _ lam, hle, fun f y hf hl => hmax y (R.feas_of_stFlow hpl hcon hL hf hl)⟩

/-- **Maximum st-flow and minimum cut.** On a planar connected network with a simple path `R` of at least one edge
and nonnegative capacities, there is a value `λ` with an st-flow of value `λ` below the capacities, no st-flow
below the capacities of larger value, and a closed chain of the dual map without repeated darts, with `σ`-sum 1 and
capacity `λ`. -/
theorem RPath.exists_maxStFlow (R : N.RPath) (hpl : N.toRot.Planar) (hcon : N.toRot.Connected) (hL : 1 ≤ R.L)
    {c : N.G.Dart → ℤ} (hc : ∀ d, 0 ≤ c d) :
    ∃ lam : ℤ, (∃ f, R.IsStFlow f lam ∧ ∀ x, f x ≤ c x) ∧
      (∀ (f : N.G.Dart → ℤ) (y : ℤ), R.IsStFlow f y → (∀ x, f x ≤ c x) → y ≤ lam) ∧
      ∃ (Z : List N.G.Dart) (z : N.toRot.dual.Vertex), R.plane.Chain Z z z ∧ (Z.map R.plane.σ).sum = 1 ∧
        (Z.map c).sum = lam ∧ Z.Nodup := by
  obtain ⟨lam, Z, z, hF, hZ, hZσ, hZc, hnd⟩ := R.exists_cut hpl hcon hL hc
  have hmax : ∀ y, R.plane.Feas c y → y ≤ lam := fun y ⟨ψ, hψ⟩ => by
    have := R.plane.le_cut (c := c) hZ hZσ hZc (S := 1) (y := y) (ψ := ψ) fun e => by
      have := hψ e
      linarith
    linarith
  obtain ⟨h1, h2⟩ := R.isMaxStFlow hpl hcon hL hF hmax
  exact ⟨lam, h1, h2, Z, z, hZ, hZσ, hZc, hnd⟩

end Net

/-- **The st-flows have content.** On the triangle with the path 0, 1, 2 and capacity 3 on every dart there is an
st-flow of value 6 below the capacities, and there is no st-flow of value 7 below them. -/
theorem triPath_stFlow :
    (∃ f, triPath.IsStFlow f 6 ∧ ∀ x, f x ≤ 3) ∧
      ¬ ∃ f, triPath.IsStFlow f 7 ∧ ∀ x, f x ≤ 3 := by
  obtain ⟨lam, Z, z, hF, hZ, hZσ, hZc, -⟩ :=
    triPath.exists_cut triNet_planar triNet_connected (by decide) (c := fun _ => (3 : ℤ)) fun _ => by norm_num
  have h6 : lam = 6 := triPath_cut.2.2.2.2 lam Z z hF hZ hZσ hZc
  subst h6
  have hmax : ∀ y, triPath.plane.Feas (fun _ => 3) y → y ≤ 6 := fun y ⟨ψ, hψ⟩ => by
    have := triPath.plane.le_cut (c := fun _ => (3 : ℤ)) hZ hZσ hZc (S := 1) (y := y) (ψ := ψ) fun e => by
      have := hψ e
      linarith
    linarith
  obtain ⟨h1, h2⟩ := triPath.isMaxStFlow triNet_planar triNet_connected (by decide) hF hmax
  refine ⟨h1, fun ⟨f, hf, hle⟩ => ?_⟩
  have := h2 f 7 hf hle
  omega

end SsspFlow.Congest

namespace SsspFlow.FlowScaling

variable {Dart F : Type*} (G : Plane Dart F)

/-- Potentials telescope along a chain. -/
theorem Plane.chain_tele (Φ : F → ℤ) {Q : List Dart} {x y : F} (hQ : G.Chain Q x y) :
    (Q.map fun e => Φ (G.rgt e) - Φ (G.lft e)).sum = Φ x - Φ y := by
  have e : ∀ L : List Dart,
      (L.map fun e => Φ (G.lft e) - Φ (G.rgt e)).sum = -(L.map fun e => Φ (G.rgt e) - Φ (G.lft e)).sum := by
    intro L
    induction L with
    | nil => simp
    | cons q L ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring
  have a := G.chain_le Φ (fun e => Φ (G.lft e) - Φ (G.rgt e)) Q x y hQ fun e _ => le_rfl
  have b := G.chain_le (fun z => -Φ z) (fun e => Φ (G.rgt e) - Φ (G.lft e)) Q x y hQ fun e _ => by linarith
  rw [e Q] at a
  linarith

/-- The reduced lengths along a chain: `S` times the lengths `c - σ λ`, the potential difference, and `S λ - β`
per dart. -/
theorem Plane.red_sum (S lam β : ℤ) (c : Dart → ℤ) (Φ : F → ℤ) (Q : List Dart) :
    (Q.map (G.red S lam β c Φ)).sum = S * (Q.map fun e => c e - G.σ e * lam).sum +
      (Q.map fun e => Φ (G.rgt e) - Φ (G.lft e)).sum + (S * lam - β) * Q.length := by
  induction Q with
  | nil => simp
  | cons e Q ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Plane.red]
    push_cast
    ring

/-- **Part 3 of the Exactness Lemma.** Under `Plane.Exact` with `S > 0` and `M` above the number of darts, if every
face is reached from `f₀` by a chain, then the floor potential `π x = ⌊(dist_r(f₀, x) - Φ f₀ + Φ x) / S⌋`, with
`dist_r` the least reduced length of a chain, is the distance from `f₀` for the lengths `ℓ = c - σ λ`: no chain
from `f₀` to `x` is shorter than `π x` in `ℓ`, and one has length exactly `π x`. -/
theorem Plane.Exact.floor_dist [Fintype Dart] [DecidableEq Dart] {c : Dart → ℤ} {lam : ℤ} {M : ℕ} {S β : ℤ}
    {Φ : F → ℤ} (hex : G.Exact c lam M S β Φ) (hS : 0 < S) (hM : Fintype.card Dart < M) (f₀ : F)
    (hreach : ∀ x, ∃ Q, G.Chain Q f₀ x) :
    (∀ x Q, G.Chain Q f₀ x →
      (G.all.least (G.red S lam β c Φ) f₀ x - Φ f₀ + Φ x) / S ≤ (Q.map fun e => c e - G.σ e * lam).sum) ∧
    ∀ x, ∃ Q, G.Chain Q f₀ x ∧
      (Q.map fun e => c e - G.σ e * lam).sum = (G.all.least (G.red S lam β c Φ) f₀ x - Φ f₀ + Φ x) / S := by
  classical
  have h1 : (β + S - 1) / S = lam := by
    unfold Plane.Exact at hex
    exact hex.1.1
  obtain ⟨hnn, -, hfl⟩ := Plane.Exact.flow_least G hex hM f₀ hreach
  set π : F → ℤ := fun x => (G.all.least (G.red S lam β c Φ) f₀ x - Φ f₀ + Φ x) / S with hπ
  have hC : ∀ e, G.all.σ e = 0 → 0 ≤ G.red S lam β c Φ e := fun e _ => hnn e
  have hnil : G.all.GChain f₀ f₀ [] := (G.all_gchain _ _ _).2 ((G.chain_nil _ _).2 rfl)
  have h0 : π f₀ = 0 := by
    have a := (G.all.least_spec hC hnil).2
    have b := G.all.least_nonneg (G.red S lam β c Φ) f₀ f₀
    simp only [List.map_nil, List.sum_nil] at a
    simp only [hπ]
    rw [show G.all.least (G.red S lam β c Φ) f₀ f₀ = 0 by omega]
    simp
  have hup : ∀ x Q, G.Chain Q f₀ x → π x ≤ (Q.map fun e => c e - G.σ e * lam).sum := fun x Q hQ => by
    have := G.chain_le π (fun e => c e - G.σ e * lam) Q f₀ x hQ fun e _ => by
      have := hfl e
      show π (G.lft e) - π (G.rgt e) ≤ c e - G.σ e * lam
      unfold flow at this
      linarith
    rw [h0] at this
    linarith
  refine ⟨hup, fun x => ?_⟩
  obtain ⟨Q₀, hQ₀⟩ := hreach x
  obtain ⟨⟨Q, hQ, hs⟩, -⟩ := G.all.least_spec hC ((G.all_gchain _ _ _).2 hQ₀)
  have hQc := (G.all_gchain _ _ _).1 hQ
  have hp : 0 ≤ S * lam - β := by
    have a : (β + S - 1) % S = (β + S - 1) - S * ((β + S - 1) / S) := Int.emod_def _ _
    have b := Int.emod_lt_of_pos (β + S - 1) hS
    rw [h1] at a
    linarith
  have hnum : G.all.least (G.red S lam β c Φ) f₀ x - Φ f₀ + Φ x =
      S * (Q.map fun e => c e - G.σ e * lam).sum + (S * lam - β) * Q.length := by
    rw [← hs, G.red_sum, G.chain_tele Φ hQc]
    ring
  refine ⟨Q, hQc, le_antisymm ?_ (hup x Q hQc)⟩
  show _ ≤ π x
  simp only [hπ]
  rw [hnum, Int.le_ediv_iff_mul_le hS]
  have : 0 ≤ (S * lam - β) * (Q.length : ℤ) := mul_nonneg hp (by positivity)
  linarith

end SsspFlow.FlowScaling

namespace SsspFlow.Congest

open FlowScaling

variable {V : Type} [Fintype V] [DecidableEq V] {N : Net V}

/-- On a connected network every face of the dual map is reached from any face by a chain of `R.plane`. -/
theorem Net.RPath.reach (R : N.RPath) (hcon : N.toRot.Connected) (u x : N.toRot.dual.Vertex) :
    ∃ Q, R.plane.Chain Q u x := by
  obtain ⟨Q, hQ⟩ := ((N.toRot.dual.connected_iff).1 (N.toRot.connected_dual.2 hcon)).2 u x
  exact ⟨Q, (N.chain_iff_isWalk R.sig R.sig_symm Q u x).2 hQ⟩

/-- **Part 3 of the Exactness Lemma holds on an instance.** On the triangle with the path `0, 1, 2`, capacity `3`
on every dart and three passes with the bounds `9 d`, `Exact` holds with the flow value `6` and `M = 10`, and for
every face `f₀` the floor potentials are the distances from `f₀` for the lengths `3 - 6 σ`: no chain is shorter, and
one chain attains them. -/
theorem triPath_floor_dist :
    ∃ (C : ℕ → triNet.G.Dart → ℤ) (ψ : ℕ → triNet.toRot.dual.Vertex → ℤ) (J : ℕ → ℤ),
      let Φ := phiS (fillS triPath.portals (triPath.portals_nonempty (by decide)) ψ
        fun i => triPath.plane.least (C i)) 3
      let π := fun f₀ x => (triPath.plane.all.least (triPath.plane.red (9 ^ 3) 6 (betaS J 3) (fun _ => 3) Φ) f₀ x -
        Φ f₀ + Φ x) / 9 ^ 3
      triPath.plane.Passes triPath.portals (triPath.portals_nonempty (by decide)) 3 (fun _ => 3)
        (fun X u v => 9 * triPath.plane.least X u v) C ψ J ∧
      triPath.plane.Exact (fun _ => 3) 6 10 (9 ^ 3) (betaS J 3) Φ ∧
      ∀ f₀, (∀ x Q, triPath.plane.Chain Q f₀ x → π f₀ x ≤ (Q.map fun e => (3 : ℤ) - triPath.plane.σ e * 6).sum) ∧
        ∀ x, ∃ Q, triPath.plane.Chain Q f₀ x ∧ (Q.map fun e => (3 : ℤ) - triPath.plane.σ e * 6).sum = π f₀ x := by
  obtain ⟨-, hcon, C, ψ, J, hp, hex, hM, hS, -⟩ := triPath_step3
  exact ⟨C, ψ, J, hp, hex, fun f₀ => Plane.Exact.floor_dist triPath.plane hex hS hM f₀ (triPath.reach hcon f₀)⟩

end SsspFlow.Congest
