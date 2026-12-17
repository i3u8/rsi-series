import SsspFlow.PortalWire
import SsspFlow.CutUpper
import SsspFlow.PlanarDual
import SsspFlow.DualFlow
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.OrderOfElement

/-!
# The cut of capacity `λ`

Let `R` be a simple path of a connected planar network `N` with `L ≥ 1` edges, from `v 0` to `v L`, and `c`
nonnegative capacities on the darts. The largest value `λ` of a flow below `c` is the capacity of a closed chain
of the dual map that crosses the path once: maximum flow equals minimum cut, in the form that the passes use.

* `Net.RPath.sig_count`: the sign of a dart is its count on the path minus the count of its reverse.
* `Net.RPath.exists_side_chain`: for a set `S` of vertices with `v 0 ∈ S`, `v L ∉ S` that is connected through
  its own darts, the dual map has a closed chain without repeated darts, all of whose darts lead from `S` to its
  complement, with `σ`-sum `1`.
* `Net.RPath.exists_cut`: there are a value `λ` with potentials of a flow of value `λ` below `c` and a closed
  chain of the dual map, without repeated darts, with `σ`-sum `1` and capacity `λ`.
* `Net.RPath.feas_le_sum`: the value of every flow below `c` is at most the sum of the capacities.
* `exactFlow_of_boxes_cut`: `exactFlow_of_boxes` without the hypothesis on the cut.
* `triPath_cut`, `triPath_wire_cut`: on the triangle with capacity `3` on every dart the cut has capacity `6`,
  and the hypotheses of `exactFlow_of_boxes_cut` hold together with `M = 2`.
-/

set_option autoImplicit false

open scoped ENNReal

namespace SsspFlow.FlowScaling

variable {Dart F : Type*} (G : Plane Dart F)

/-- The differences of potentials along a chain sum to the difference at its ends. -/
theorem Plane.chain_diff (ψ : F → ℤ) : ∀ (Q : List Dart) (x y : F), G.Chain Q x y →
    (Q.map fun e => ψ (G.lft e) - ψ (G.rgt e)).sum = ψ y - ψ x := by
  intro Q
  induction Q with
  | nil =>
    intro x y h
    rw [(G.chain_nil x y).1 h]
    simp
  | cons a Q ih =>
    intro x y h
    obtain ⟨h1, h2⟩ := (G.chain_cons a Q x y).1 h
    rw [List.map_cons, List.sum_cons, ih _ _ h2, h1]
    ring

theorem sum_lin {α : Type*} (Z : List α) (c s d : α → ℤ) (lam : ℤ) :
    (Z.map fun e => c e - s e * lam - d e).sum = (Z.map c).sum - (Z.map s).sum * lam - (Z.map d).sum := by
  induction Z with
  | nil => simp
  | cons a Z ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- A sum along a list is the sum over all elements, weighted by their counts. -/
theorem sum_map_count {α : Type*} [Fintype α] [DecidableEq α] (A : List α) (f : α → ℤ) :
    (A.map f).sum = ∑ y, (A.count y : ℤ) * f y := by
  induction A with
  | nil => simp
  | cons a A ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.count_cons, Nat.cast_add, add_mul,
      Finset.sum_add_distrib]
    simp [add_comm]

end SsspFlow.FlowScaling

namespace SsspFlow.Congest

open XNode Kind FourColor FlowScaling
open Cslib.Congest Cslib.Congest.Algorithm

namespace Net

variable {V : Type} [Fintype V] [DecidableEq V] {N : Net V}

theorem sum_symm (F : N.G.Dart → ℤ) : ∑ y : N.G.Dart, F y.symm = ∑ y, F y :=
  Equiv.sum_comp (SimpleGraph.Dart.symm_involutive.toPerm _) F

theorem face_fst (x : N.G.Dart) : (N.toRot.facePerm x).fst = x.snd := rfl

theorem face_tail (x : N.G.Dart) : N.toRot.dual.tail (N.toRot.facePerm x) = N.toRot.dual.tail x := by
  have h := N.toRot.dual.tail_rot (N.toRot.facePerm x)
  have e : N.toRot.dual.rot (N.toRot.facePerm x) = x := by
    show (N.rotPerm (N.rotPerm.symm x.symm)).symm = x
    rw [Equiv.apply_symm_apply, SimpleGraph.Dart.symm_symm]
  rw [e] at h
  exact h.symm

theorem face_iter_tail (x : N.G.Dart) (i : ℕ) :
    N.toRot.dual.tail ((⇑N.toRot.facePerm)^[i] x) = N.toRot.dual.tail x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', face_tail, ih]

/-! ### The path as a list of darts -/

/-- The darts of the path, from `v 0` to `v L`. -/
def RPath.lst (R : N.RPath) : List N.G.Dart := (List.range R.L).map fun k => (R.a k).symm

theorem RPath.mem_lst (R : N.RPath) {x : N.G.Dart} : x ∈ R.lst ↔ ∃ k, k < R.L ∧ x = (R.a k).symm := by
  simp [RPath.lst, eq_comm]

theorem RPath.nodup_lst (R : N.RPath) : R.lst.Nodup := by
  refine List.Nodup.map_on (fun j hj k hk h => ?_) List.nodup_range
  have hj' := List.mem_range.1 hj
  have hk' := List.mem_range.1 hk
  have h' : R.a j = R.a k := SimpleGraph.Dart.symm_involutive.injective h
  have h2 : R.v j = R.v k := by rw [← R.snd j hj', ← R.snd k hk', h']
  exact R.inj _ _ (by omega) (by omega) h2

/-- The sign of a dart is its count on the path minus the count of its reverse. -/
theorem RPath.sig_count (R : N.RPath) (x : N.G.Dart) :
    R.sig x = (R.lst.count x : ℤ) - (R.lst.count x.symm : ℤ) := by
  classical
  have h1 : x ∈ R.lst ↔ ∃ k, k < R.L ∧ x = (R.a k).symm := R.mem_lst
  have h2 : x.symm ∈ R.lst ↔ ∃ k, k < R.L ∧ x = R.a k := by
    rw [R.mem_lst]
    exact exists_congr fun k => and_congr Iff.rfl
      ⟨fun h => SimpleGraph.Dart.symm_involutive.injective h, fun h => by rw [h]⟩
  unfold RPath.sig
  by_cases a : ∃ k, k < R.L ∧ x = (R.a k).symm
  · have b : ¬ ∃ k, k < R.L ∧ x = R.a k := by
      rintro ⟨j, hj, e⟩
      obtain ⟨k, hk, e'⟩ := a
      exact R.a_ne_symm hk hj (e.symm.trans e')
    rw [if_pos a, List.count_eq_one_of_mem R.nodup_lst (h1.2 a), List.count_eq_zero_of_not_mem (mt h2.1 b)]
    norm_num
  · by_cases b : ∃ k, k < R.L ∧ x = R.a k
    · rw [if_neg a, if_pos b, List.count_eq_zero_of_not_mem (mt h1.1 a),
        List.count_eq_one_of_mem R.nodup_lst (h2.2 b)]
      norm_num
    · rw [if_neg a, if_neg b, List.count_eq_zero_of_not_mem (mt h1.1 a),
        List.count_eq_zero_of_not_mem (mt h2.1 b)]
      norm_num

/-- The path is a walk of the network from `v 0` to `v L`. -/
theorem RPath.isWalk_lst (R : N.RPath) {xa xb : N.G.Dart} (ha : xa.fst = R.v 0) (hb : xb.fst = R.v R.L) :
    N.toRot.IsWalk (N.toRot.tail xa) R.lst (N.toRot.tail xb) := by
  have key : ∀ n k (x : N.G.Dart), k + n = R.L → x.fst = R.v k →
      N.toRot.IsWalk (N.toRot.tail x) ((List.range' k n).map fun k => (R.a k).symm) (N.toRot.tail xb) := by
    intro n
    induction n with
    | zero =>
      intro k x hk hx
      have hk' : k = R.L := by omega
      exact N.tail_eq_iff.2 (by rw [hx, hk', hb])
    | succ n ih =>
      intro k x hk hx
      rw [List.range'_succ, List.map_cons]
      refine ⟨N.tail_eq_iff.2 ?_, ?_⟩
      · show (R.a k).snd = x.fst
        rw [hx, R.snd k (by omega)]
      · have h := ih (k + 1) (R.a k) (by omega) (R.fst k (by omega))
        have e : N.toRot.head (R.a k).symm = N.toRot.tail (R.a k) := by
          show N.toRot.tail (R.a k).symm.symm = _
          rw [SimpleGraph.Dart.symm_symm]
        rw [e]
        exact h
  have h := key R.L 0 xa (by omega) ha
  rwa [← List.range_eq_range'] at h

/-! ### A closed chain along the boundary of a set of vertices -/

/-- **The boundary of a side.** Let `S` be a set of vertices with `v 0 ∈ S` and `v L ∉ S` on which every
function that agrees across the darts inside `S` is constant. Then the dual map has a closed chain without
repeated darts, all of whose darts lead from `S` to its complement, with `σ`-sum `1`. -/
theorem RPath.exists_side_chain (R : N.RPath) (hpl : N.toRot.Planar) (hcon : N.toRot.Connected) (hL : 1 ≤ R.L)
    (S : Set V) (hs : R.v 0 ∈ S) (ht : R.v R.L ∉ S)
    (hSc : ∀ w : V → ℤ, (∀ x : N.G.Dart, x.fst ∈ S → x.snd ∈ S → w x.fst = w x.snd) →
      ∀ v ∈ S, w v = w (R.v 0)) :
    ∃ (Z : List N.G.Dart) (z : N.toRot.dual.Vertex), R.plane.Chain Z z z ∧ (Z.map R.sig).sum = 1 ∧ Z.Nodup ∧
      ∀ e ∈ Z, e.fst ∈ S ∧ e.snd ∉ S := by
  classical
  -- the vertices joined to `v L` outside `S`
  obtain ⟨T, hTd⟩ : ∃ T : Set V, T = {v | Relation.ReflTransGen (fun a b => N.G.Adj a b ∧ a ∉ S) v (R.v R.L)} :=
    ⟨_, rfl⟩
  have hTL : R.v R.L ∈ T := by rw [hTd]; exact Relation.ReflTransGen.refl
  have hTS : ∀ v, v ∈ T → v ∉ S := by
    intro v hv
    rw [hTd] at hv
    rcases Relation.ReflTransGen.cases_head hv with h | ⟨c, hc, -⟩
    · rw [h]; exact ht
    · exact hc.2
  have hT : ∀ x : N.G.Dart, x.snd ∈ T → x.fst ∉ S → x.fst ∈ T := fun x h1 h2 => by
    rw [hTd] at h1 ⊢
    exact Relation.ReflTransGen.head ⟨x.adj, h2⟩ h1
  have hTc : ∀ w : V → ℤ, (∀ x : N.G.Dart, x.fst ∈ T → x.snd ∈ T → w x.fst = w x.snd) →
      ∀ v ∈ T, w v = w (R.v R.L) := by
    intro w hw v hv
    have hv' : Relation.ReflTransGen (fun a b => N.G.Adj a b ∧ a ∉ S) v (R.v R.L) := by rw [hTd] at hv; exact hv
    induction hv' using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | @head a c h' h ih =>
      have hc : c ∈ T := by rw [hTd]; exact h
      have ha : a ∈ T := by rw [hTd]; exact Relation.ReflTransGen.head h' h
      exact (hw ⟨(a, c), h'.1⟩ ha hc).trans (ih hc)
  -- a dart of the path from `S` to `T`
  obtain ⟨e₀, he₀S, he₀T⟩ : ∃ e : N.G.Dart, e.fst ∈ S ∧ e.snd ∈ T := by
    have key : ∀ d, d ≤ R.L → R.v (R.L - d) ∈ T ∨ ∃ e : N.G.Dart, e.fst ∈ S ∧ e.snd ∈ T := by
      intro d
      induction d with
      | zero => intro _; exact Or.inl hTL
      | succ d ih =>
        intro hd
        rcases ih (by omega) with h | h
        · have hk : R.L - (d + 1) < R.L := by omega
          have e1 : ((R.a (R.L - (d + 1))).symm).fst = R.v (R.L - (d + 1)) := R.snd _ hk
          have e2 : ((R.a (R.L - (d + 1))).symm).snd = R.v (R.L - d) := by
            have := R.fst _ hk
            rw [show R.L - (d + 1) + 1 = R.L - d by omega] at this
            exact this
          by_cases hS : R.v (R.L - (d + 1)) ∈ S
          · exact Or.inr ⟨_, by rw [e1]; exact hS, by rw [e2]; exact h⟩
          · left
            rw [← e1]
            exact hT _ (by rw [e2]; exact h) (by rw [e1]; exact hS)
        · exact Or.inr h
    rcases key R.L le_rfl with h | h
    · rw [Nat.sub_self] at h
      exact absurd hs (hTS _ h)
    · exact h
  -- around a face, after a dart into `S` comes a dart from `S` to `T`
  have hface : ∀ n (x : N.G.Dart), x.fst ∈ S → ((⇑N.toRot.facePerm)^[n + 1] x).fst ∈ T →
      ∃ i, ((⇑N.toRot.facePerm)^[i] x).fst ∈ S ∧ ((⇑N.toRot.facePerm)^[i] x).snd ∈ T := by
    intro n
    induction n with
    | zero => intro x hx h; exact ⟨0, hx, h⟩
    | succ n ih =>
      intro x hx h
      rw [Function.iterate_succ_apply', face_fst] at h
      by_cases hy : ((⇑N.toRot.facePerm)^[n + 1] x).fst ∈ S
      · exact ⟨n + 1, hy, h⟩
      · exact ih x hx (hT _ h hy)
  have hnext : ∀ e : N.G.Dart, ∃ e' : N.G.Dart, e.fst ∈ S ∧ e.snd ∈ T →
      (e'.fst ∈ S ∧ e'.snd ∈ T) ∧ N.toRot.dual.tail e' = N.toRot.dual.tail e.symm := by
    intro e
    by_cases he : e.fst ∈ S ∧ e.snd ∈ T
    · have ho : 0 < orderOf N.toRot.facePerm := orderOf_pos _
      have hper : (⇑N.toRot.facePerm)^[2 * orderOf N.toRot.facePerm] e.symm = e.symm := by
        rw [Equiv.Perm.iterate_eq_pow, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
        rfl
      have h1 : ((⇑N.toRot.facePerm)^[2 * orderOf N.toRot.facePerm - 2 + 1] (N.toRot.facePerm e.symm)).fst ∈ T := by
        have e2 : (2 * orderOf N.toRot.facePerm - 2 + 1).succ = 2 * orderOf N.toRot.facePerm := by omega
        rw [← Function.iterate_succ_apply, e2, hper]
        exact he.2
      obtain ⟨i, h2, h3⟩ := hface _ (N.toRot.facePerm e.symm) he.1 h1
      exact ⟨_, fun _ => ⟨⟨h2, h3⟩, by rw [face_iter_tail, face_tail]⟩⟩
    · exact ⟨e, fun h => absurd h he⟩
  choose nx hnx using hnext
  have hmem : ∀ i, ((nx^[i] e₀).fst ∈ S ∧ (nx^[i] e₀).snd ∈ T) := by
    intro i
    induction i with
    | zero => exact ⟨he₀S, he₀T⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (hnx _ ih).1
  -- a periodic point
  obtain ⟨y, p₀, hp₀, hper, hy⟩ : ∃ (y : N.G.Dart) (p : ℕ), 0 < p ∧ nx^[p] y = y ∧ ∃ i, y = nx^[i] e₀ := by
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite fun i : ℕ => nx^[i] e₀
    have key : ∀ i j : ℕ, i < j → nx^[i] e₀ = nx^[j] e₀ →
        ∃ (y : N.G.Dart) (p : ℕ), 0 < p ∧ nx^[p] y = y ∧ ∃ i, y = nx^[i] e₀ := fun i j hij heq =>
      ⟨nx^[i] e₀, j - i, by omega, by
        rw [← Function.iterate_add_apply, show j - i + i = j by omega]
        exact heq.symm, i, rfl⟩
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h heq
    · exact key j i h heq.symm
  obtain ⟨i₀, rfl⟩ := hy
  have hmemy : ∀ k, ((nx^[k] (nx^[i₀] e₀)).fst ∈ S ∧ (nx^[k] (nx^[i₀] e₀)).snd ∈ T) := fun k => by
    rw [← Function.iterate_add_apply]
    exact hmem _
  obtain ⟨y, hyd⟩ : ∃ y, y = nx^[i₀] e₀ := ⟨_, rfl⟩
  rw [← hyd] at hper hmemy
  obtain ⟨p, hpd⟩ : ∃ p, p = Function.minimalPeriod nx y := ⟨_, rfl⟩
  have hp : 0 < p := by rw [hpd]; exact Function.IsPeriodicPt.minimalPeriod_pos hp₀ hper
  have hpp : nx^[p] y = y := by rw [hpd]; exact Function.isPeriodicPt_minimalPeriod nx y
  obtain ⟨Z, hZd⟩ : ∃ Z : List N.G.Dart, Z = (List.range p).map fun k => nx^[k] y := ⟨_, rfl⟩
  have hnd : Z.Nodup := by
    rw [hZd]
    refine List.Nodup.map_on (fun a ha b hb h => ?_) List.nodup_range
    have ha' : a < Function.minimalPeriod nx y := by rw [← hpd]; exact List.mem_range.1 ha
    have hb' : b < Function.minimalPeriod nx y := by rw [← hpd]; exact List.mem_range.1 hb
    exact Function.iterate_injOn_Iio_minimalPeriod ha' hb' h
  have hZS : ∀ e ∈ Z, e.fst ∈ S ∧ e.snd ∈ T := by
    intro e he
    rw [hZd] at he
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 he
    exact hmemy k
  have hyZ : y ∈ Z := by
    rw [hZd]
    exact List.mem_map.2 ⟨0, List.mem_range.2 hp, rfl⟩
  have hwalk : N.toRot.dual.IsWalk (N.toRot.dual.tail y) Z (N.toRot.dual.tail y) := by
    have key : ∀ n k, N.toRot.dual.IsWalk (N.toRot.dual.tail (nx^[k] y))
        ((List.range' k n).map fun k => nx^[k] y) (N.toRot.dual.tail (nx^[k + n] y)) := by
      intro n
      induction n with
      | zero => intro k; rfl
      | succ n ih =>
        intro k
        rw [List.range'_succ, List.map_cons]
        refine ⟨rfl, ?_⟩
        have e1 : N.toRot.dual.head (nx^[k] y) = N.toRot.dual.tail (nx^[k + 1] y) := by
          rw [Function.iterate_succ_apply']
          exact ((hnx _ (hmemy k)).2).symm
        rw [e1, show k + (n + 1) = k + 1 + n by omega]
        exact ih (k + 1)
    have h := key p 0
    rw [zero_add, hpp, ← List.range_eq_range', ← hZd] at h
    exact h
  -- the winding function of the chain
  obtain ⟨π, h1, h2⟩ := N.toRot.dual.exists_face_potential (N.toRot.planar_dual.2 hpl)
    (N.toRot.connected_dual.2 hcon) (fun x => (Z.count x : ℤ) - (Z.count x.symm : ℤ))
    (fun x => by
      show (Z.count x.symm : ℤ) - (Z.count x.symm.symm : ℤ) = -((Z.count x : ℤ) - (Z.count x.symm : ℤ))
      rw [SimpleGraph.Dart.symm_symm]
      ring)
    (fun q hq => by
      have h := N.toRot.dual.sum_count_of_isWalk q hq hwalk
      rw [sub_self] at h
      rw [← h]
      refine Finset.sum_congr rfl fun x _ => ?_
      show q x * (((Z.count x : ℤ) - (Z.count x.symm : ℤ) : ℤ) : ℚ) = _
      push_cast
      rfl)
  have h1' : ∀ x, π (N.rotPerm.symm x) = π x := fun x => by
    have h := h1 x
    change π (N.rotPerm.symm x.symm.symm) = π x at h
    rwa [SimpleGraph.Dart.symm_symm] at h
  have hπ : ∀ x, π (N.rotPerm x) = π x := fun x => by
    have h := h1' (N.rotPerm x)
    rw [Equiv.symm_apply_apply] at h
    exact h.symm
  have h2' : ∀ x, π x.symm - π x = (Z.count x : ℤ) - (Z.count x.symm : ℤ) := fun x => by
    have h := h2 x
    change π (N.rotPerm.symm x.symm) - π x = (Z.count x : ℤ) - (Z.count x.symm : ℤ) at h
    rwa [h1'] at h
  obtain ⟨w, hw⟩ : ∃ w : V → ℤ, ∀ x : N.G.Dart, w x.fst = π x := by
    refine ⟨fun v => if h : ∃ x : N.G.Dart, x.fst = v then π h.choose else 0, fun x => ?_⟩
    have h : ∃ y : N.G.Dart, y.fst = x.fst := ⟨x, rfl⟩
    show (if h : ∃ y : N.G.Dart, y.fst = x.fst then π h.choose else 0) = π x
    rw [dif_pos h]
    exact N.rot_invariant π hπ _ _ h.choose_spec
  have hd : ∀ x : N.G.Dart, w x.snd - w x.fst = (Z.count x : ℤ) - (Z.count x.symm : ℤ) := fun x => by
    have h := h2' x
    rw [← hw x.symm, ← hw x] at h
    exact h
  have hwS := hSc w fun x hx1 hx2 => by
    have h := hd x
    rw [List.count_eq_zero_of_not_mem fun h => hTS _ (hZS x h).2 hx2,
      List.count_eq_zero_of_not_mem fun h => hTS _ (hZS x.symm h).2 hx1] at h
    simp only [Nat.cast_zero, sub_self] at h
    linarith
  have hwT := hTc w fun x hx1 hx2 => by
    have h := hd x
    rw [List.count_eq_zero_of_not_mem fun h => hTS _ hx1 (hZS x h).1,
      List.count_eq_zero_of_not_mem fun h => hTS _ hx2 (hZS x.symm h).1] at h
    simp only [Nat.cast_zero, sub_self] at h
    linarith
  have hone : w (R.v R.L) - w (R.v 0) = 1 := by
    have h := hd y
    rw [List.count_eq_one_of_mem hnd hyZ,
      List.count_eq_zero_of_not_mem fun h => hTS _ (hZS y hyZ).2 (hZS y.symm h).1,
      hwT _ (hZS y hyZ).2, hwS _ (hZS y hyZ).1] at h
    simpa using h
  refine ⟨Z, N.toRot.dual.tail y, (N.chain_iff_isWalk R.sig R.sig_symm Z _ _).2 hwalk, ?_, hnd,
    fun e he => ⟨(hZS e he).1, hTS _ (hZS e he).2⟩⟩
  -- the `σ`-sum, by the winding function along the path
  have hbL : (R.a (R.L - 1)).fst = R.v R.L := by
    have := R.fst (R.L - 1) (by omega)
    rwa [Nat.sub_add_cancel hL] at this
  have hA : ∑ x, π x * ((R.lst.count x : ℤ) - (R.lst.count x.symm : ℤ)) = π (R.a 0).symm - π (R.a (R.L - 1)) :=
    N.toRot.sum_count_of_isWalk π hπ (R.isWalk_lst (xa := (R.a 0).symm) (R.snd 0 hL) hbL)
  have E1 : ∑ x, (Z.count x : ℤ) * (R.lst.count x.symm : ℤ) = ∑ x, (Z.count x.symm : ℤ) * (R.lst.count x : ℤ) := by
    rw [← sum_symm fun x => (Z.count x.symm : ℤ) * (R.lst.count x : ℤ)]
    simp only [SimpleGraph.Dart.symm_symm]
  have E2 : ∑ x, π x * (R.lst.count x.symm : ℤ) = ∑ x, π x.symm * (R.lst.count x : ℤ) := by
    rw [← sum_symm fun x => π x.symm * (R.lst.count x : ℤ)]
    simp only [SimpleGraph.Dart.symm_symm]
  have E3 : ∑ x, (Z.count x : ℤ) * ((R.lst.count x : ℤ) - (R.lst.count x.symm : ℤ)) =
      ∑ x, π x * ((R.lst.count x.symm : ℤ) - (R.lst.count x : ℤ)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [E1, E2, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← sub_mul, ← sub_mul, h2' x]
  have E4 : ∑ x, π x * ((R.lst.count x.symm : ℤ) - (R.lst.count x : ℤ)) =
      -(π (R.a 0).symm - π (R.a (R.L - 1))) := by
    rw [← hA, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [sum_map_count]
  simp only [R.sig_count]
  rw [E3, E4, ← hw, ← hw, hbL]
  have e0 : ((R.a 0).symm).fst = R.v 0 := R.snd 0 hL
  rw [e0]
  linarith

/-! ### Maximum flow equals minimum cut -/

/-- **The cut of capacity `λ`.** For nonnegative capacities on a connected planar network and a simple path with
at least one edge, there is a value `λ` such that a flow of value `λ` below `c` has potentials, and the dual map
has a closed chain without repeated darts, with `σ`-sum `1` and capacity `λ`. -/
theorem RPath.exists_cut (R : N.RPath) (hpl : N.toRot.Planar) (hcon : N.toRot.Connected) (hL : 1 ≤ R.L)
    {c : N.G.Dart → ℤ} (hc : ∀ d, 0 ≤ c d) :
    ∃ (lam : ℤ) (Z : List N.G.Dart) (z : N.toRot.dual.Vertex), R.plane.Feas c lam ∧ R.plane.Chain Z z z ∧
      (Z.map R.plane.σ).sum = 1 ∧ (Z.map c).sum = lam ∧ Z.Nodup := by
  classical
  -- a first cut, around the start of the path
  obtain ⟨Z₀, z₀, hZ₀, hZ₀σ, -, -⟩ := R.exists_side_chain hpl hcon hL {R.v 0} rfl
    (fun h => by
      have := R.inj R.L 0 le_rfl (Nat.zero_le _) h
      omega)
    (fun w _ v hv => by rw [Set.mem_singleton_iff.1 hv])
  obtain ⟨lam, ⟨ψ, hψ⟩, hmax⟩ := Int.exists_greatest_of_bdd (P := fun J => R.plane.Feas c J)
    ⟨(Z₀.map c).sum, fun J ⟨ψ, hψ⟩ => by
      have := R.plane.le_cut (c := c) hZ₀ hZ₀σ rfl (S := 1) (y := J) (ψ := ψ) fun e => by
        have := hψ e
        linarith
      linarith⟩
    ⟨0, fun _ => 0, fun e => by
      show (0 : ℤ) - 0 ≤ c e - R.plane.σ e * 0
      linarith [hc e]⟩
  obtain ⟨r, hrd⟩ : ∃ r : N.G.Dart → ℤ,
      ∀ e, r e = c e - R.sig e * lam - (ψ (R.plane.lft e) - ψ (R.plane.rgt e)) := ⟨_, fun _ => rfl⟩
  have hr : ∀ e, 0 ≤ r e := fun e => by
    have h : ψ (R.plane.lft e) - ψ (R.plane.rgt e) ≤ c e - R.sig e * lam := hψ e
    rw [hrd]
    linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ : V → V → Prop, ∀ a b, ρ a b ↔ ∃ y : N.G.Dart, y.fst = a ∧ y.snd = b ∧ 0 < r y :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have hSc : ∀ w : V → ℤ,
      (∀ x : N.G.Dart, x.fst ∈ {v | Relation.ReflTransGen ρ (R.v 0) v} →
        x.snd ∈ {v | Relation.ReflTransGen ρ (R.v 0) v} → w x.fst = w x.snd) →
      ∀ v ∈ {v | Relation.ReflTransGen ρ (R.v 0) v}, w v = w (R.v 0) := by
    intro w hw v hv
    have hv' : Relation.ReflTransGen ρ (R.v 0) v := hv
    induction hv' with
    | refl => rfl
    | @tail b c hab hbc ih =>
      obtain ⟨y, hy1, hy2, hy⟩ := (hρ b c).1 hbc
      have h := hw y (by rw [hy1]; exact hab) (by rw [hy2]; exact hv)
      rw [hy1, hy2] at h
      exact h.symm.trans (ih hab)
  have hbL : (R.a (R.L - 1)).fst = R.v R.L := by
    have := R.fst (R.L - 1) (by omega)
    rwa [Nat.sub_add_cancel hL] at this
  by_cases ht : Relation.ReflTransGen ρ (R.v 0) (R.v R.L)
  · -- an augmenting path would give a larger flow
    exfalso
    have hreach : ∀ a b, Relation.ReflTransGen ρ a b → ∀ xa xb : N.G.Dart, xa.fst = a → xb.fst = b →
        ∃ P, N.toRot.IsWalk (N.toRot.tail xa) P (N.toRot.tail xb) ∧ ∀ y ∈ P, 0 < r y := by
      intro a b h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl =>
        intro xa xb ha hb
        exact ⟨[], N.tail_eq_iff.2 (ha.trans hb.symm), by simp⟩
      | @head a c h' _ ih =>
        intro xa xb ha hb
        obtain ⟨y, hy1, hy2, hy⟩ := (hρ a c).1 h'
        obtain ⟨P, hP, hPr⟩ := ih y.symm xb hy2 hb
        refine ⟨y :: P, ⟨N.tail_eq_iff.2 (hy1.trans ha.symm), hP⟩, fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hy
        · exact hPr x hx
    obtain ⟨P₀, hP₀, hP₀r⟩ := hreach _ _ ht (R.a 0).symm (R.a (R.L - 1)) (R.snd 0 hL) hbL
    obtain ⟨P, hP, hnd, hsub⟩ := exists_nodup_walk P₀ hP₀
    have hPr : ∀ y ∈ P, 0 < r y := fun y hy => hP₀r y (hsub hy)
    obtain ⟨π, h1, h2⟩ := N.toRot.exists_face_potential hpl hcon
      (fun y => ((P.count y : ℤ) - (P.count y.symm : ℤ)) - ((R.lst.count y : ℤ) - (R.lst.count y.symm : ℤ)))
      (fun y => by
        show ((P.count y.symm : ℤ) - (P.count y.symm.symm : ℤ)) -
          ((R.lst.count y.symm : ℤ) - (R.lst.count y.symm.symm : ℤ)) =
          -(((P.count y : ℤ) - (P.count y.symm : ℤ)) - ((R.lst.count y : ℤ) - (R.lst.count y.symm : ℤ)))
        rw [SimpleGraph.Dart.symm_symm]
        ring)
      (fun q hq => by
        have a1 := N.toRot.sum_count_of_isWalk q hq hP
        have a2 := N.toRot.sum_count_of_isWalk q hq (R.isWalk_lst (xa := (R.a 0).symm) (R.snd 0 hL) hbL)
        have a3 : ∑ y, q y * ((((P.count y : ℤ) - (P.count y.symm : ℤ)) -
            ((R.lst.count y : ℤ) - (R.lst.count y.symm : ℤ)) : ℤ) : ℚ) =
            ∑ y, (q y * ((P.count y : ℚ) - (P.count (N.toRot.rev y) : ℚ)) -
              q y * ((R.lst.count y : ℚ) - (R.lst.count (N.toRot.rev y) : ℚ))) :=
          Finset.sum_congr rfl fun y _ => by
            push_cast
            show _ = q y * ((P.count y : ℚ) - (P.count y.symm : ℚ)) -
              q y * ((R.lst.count y : ℚ) - (R.lst.count y.symm : ℚ))
            ring
        rw [a3, Finset.sum_sub_distrib, a1, a2, sub_self])
    have hπd : ∀ x, π (N.toRot.dual.rot x) = π x := fun x => by
      have h := h1 (N.rotPerm x).symm
      change π (N.rotPerm.symm (N.rotPerm x).symm.symm) = π (N.rotPerm x).symm at h
      rw [SimpleGraph.Dart.symm_symm, Equiv.symm_apply_apply] at h
      exact h.symm
    have hdiff : ∀ y, π y.symm - π y =
        ((P.count y : ℤ) - (P.count y.symm : ℤ)) - ((R.lst.count y : ℤ) - (R.lst.count y.symm : ℤ)) := fun y => by
      have a := h1 y.symm
      change π (N.rotPerm.symm y.symm.symm) = π y.symm at a
      rw [SimpleGraph.Dart.symm_symm] at a
      rw [← a]
      exact h2 y
    obtain ⟨θ, hθ⟩ : ∃ θ : N.toRot.dual.Vertex → ℤ, ∀ x, θ (N.toRot.dual.tail x) = π x :=
      ⟨fun f => π (N.toRot.dual.exists_tail_eq f).choose, fun x =>
        N.toRot.dual.apply_eq_of_tail_eq π hπd (N.toRot.dual.exists_tail_eq _).choose_spec⟩
    have hfeas : R.plane.Feas c (lam + 1) := ⟨fun f => ψ f + θ f, fun e => by
      have a1 : θ (R.plane.lft e) - θ (R.plane.rgt e) =
          ((P.count e : ℤ) - (P.count e.symm : ℤ)) - R.sig e := by
        show θ (N.toRot.dual.tail e.symm) - θ (N.toRot.dual.tail e) = _
        rw [hθ, hθ, hdiff e, R.sig_count e]
      have a2 := hrd e
      have a4 : (P.count e : ℤ) - (P.count e.symm : ℤ) ≤ r e := by
        have h0 : (0 : ℤ) ≤ (P.count e.symm : ℤ) := Nat.cast_nonneg _
        by_cases he : e ∈ P
        · have := hPr e he
          rw [List.count_eq_one_of_mem hnd he]
          push_cast
          linarith
        · have := hr e
          rw [List.count_eq_zero_of_not_mem he]
          push_cast
          linarith
      show (ψ (R.plane.lft e) + θ (R.plane.lft e)) - (ψ (R.plane.rgt e) + θ (R.plane.rgt e)) ≤
        c e - R.sig e * (lam + 1)
      have a7 : R.sig e * (lam + 1) = R.sig e * lam + R.sig e := by ring
      linarith⟩
    have := hmax _ hfeas
    omega
  · -- the darts out of the reachable set are saturated
    obtain ⟨Z, z, hZ, hZσ, hnd, hZS⟩ := R.exists_side_chain hpl hcon hL
      {v | Relation.ReflTransGen ρ (R.v 0) v} Relation.ReflTransGen.refl ht hSc
    have hr0 : ∀ e ∈ Z, r e = 0 := fun e he => by
      obtain ⟨h1, h2⟩ := hZS e he
      by_contra hne
      exact h2 (Relation.ReflTransGen.tail h1
        ((hρ _ _).2 ⟨e, rfl, rfl, lt_of_le_of_ne (hr e) (Ne.symm hne)⟩))
    have hsum : (Z.map r).sum = 0 := List.sum_eq_zero fun x hx => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      exact hr0 e he
    have hlin : (Z.map r).sum = (Z.map c).sum - (Z.map R.sig).sum * lam -
        (Z.map fun e => ψ (R.plane.lft e) - ψ (R.plane.rgt e)).sum := by
      rw [← sum_lin]
      exact congrArg List.sum (List.map_congr_left fun e _ => hrd e)
    rw [R.plane.chain_diff ψ Z z z hZ, hZσ] at hlin
    exact ⟨lam, Z, z, ⟨ψ, hψ⟩, hZ, hZσ, by linarith, hnd⟩

/-- The value of every flow below nonnegative capacities is at most the sum of the capacities. -/
theorem RPath.feas_le_sum (R : N.RPath) (hpl : N.toRot.Planar) (hcon : N.toRot.Connected) (hL : 1 ≤ R.L)
    {c : N.G.Dart → ℤ} (hc : ∀ d, 0 ≤ c d) {y : ℤ} (hy : R.plane.Feas c y) : y ≤ ∑ d, c d := by
  classical
  obtain ⟨lam, Z, z, -, hZ, hZσ, hZc, hnd⟩ := R.exists_cut hpl hcon hL hc
  obtain ⟨ψ, hψ⟩ := hy
  have h1 : y ≤ 1 * lam := R.plane.le_cut hZ hZσ hZc (S := 1) (ψ := ψ) fun e => by
    have := hψ e
    linarith
  have h2 : (Z.map c).sum ≤ ∑ d, c d := by
    rw [← List.sum_toFinset c hnd]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun d _ _ => hc d
  linarith

end Net

/-- **`exactFlow_of_boxes` without the hypothesis on the cut.** From the realization of metrics, distance labels,
the names of the faces and the aggregation primitive, for every `K ≥ 4`: one algorithm, fixed before the network,
with messages of `C (log n + 1)^c` bits, such that the following holds for every connected planar network `N`
without isolated nodes and of diameter at most `D` whose dual network has `n` nodes and every simple path `R` of
`N` with between `1` and `D` edges. The dual network has a path `Q` through all portal corners with flagged darts
at its two ends. Let `c` be nonnegative capacities with `Σ c ≤ Λ`, `M (Λ + 1) ≤ 5^τ` with `1 ≤ M`, and
`18 n (1 + 9^τ Σ c) + 1 ≤ (n + 2)^K`. Take one portal corner in every portal face and any node `v`. Then there is
a value `λ` of a flow below `c` such that the first `τ` passes with the bounds of the runs exist, and for any such
passes `⌈β_τ / 9^τ⌉ = λ`, the reduced lengths are nonnegative, the floors of their distances from any face are
potentials of a flow of value `λ` below `c`, and no flow below `c` has a larger value. -/
theorem exactFlow_of_boxes_cut {Cr Cl cl : ℕ} (hC : RealizationBox Cr) (hL : DistanceLabelBox Cl cl)
    (hF : FaceIdBox) (hA : AggBox) (K : ℕ) (hK : 4 ≤ K) :
    ∃ C₀ c₀ : ℕ, ∀ n D : ℕ, 1 ≤ D →
      ∃ (σ : Type) (A : Algorithm (Fin n) (FlagIn n) σ (C₀ * (logN n + 1) ^ c₀)) (U : ℕ)
        (out : Fin n → σ → Fin n → Fin n → ℝ≥0∞), 1 ≤ U ∧
        ∀ {V : Type} [Fintype V] [DecidableEq V] (N : Net V) (e : V × V × Kind ≃ Fin n) (R : N.RPath),
          N.toRot.Planar → N.toRot.Connected → (∀ v, ∃ u, N.G.Adj v u) → N.DiamLE D → ∀ hL1 : 1 ≤ R.L,
          R.L ≤ D →
          ∃ (Q : SPath (dualNet N e)) (x y : (dualNet N e).G.Dart × Bool),
            Q.i = 0 ∧ Q.m ≤ 8 * D + 6 ∧ x.1.fst = Q.s Q.m ∧ y.1.fst = Q.s 0 ∧ x.2 = true ∧ y.2 = true ∧
            ∀ (cap : N.G.Dart → ℤ) (τ M : ℕ) (Λ : ℤ) (cor : N.toRot.dual.Vertex → N.G.Dart) (v : Fin n),
              (∀ d, 0 ≤ cap d) → 1 ≤ M → ∑ d, cap d ≤ Λ → (M : ℤ) * (Λ + 1) ≤ 5 ^ τ →
              18 * n * (1 + 9 ^ τ * ∑ d : N.G.Dart, (cap d).toNat) + 1 ≤ (n + 2) ^ K →
              (∀ f ∈ R.portals, R.Corner (cor f) ∧ N.toRot.dual.tail (cor f) = f) →
              ∃ lam : ℤ, R.plane.Feas cap lam ∧
              (∃ (C : ℕ → N.G.Dart → ℤ) (ψ : ℕ → N.toRot.dual.Vertex → ℤ) (J : ℕ → ℤ),
                R.plane.Passes R.portals (R.portals_nonempty hL1) τ cap
                  (R.runB e A U out (C₀ * (logN n + 1) ^ c₀ * (8 * D + 6) * 12) Q x y v cor) C ψ J) ∧
              ∀ (C : ℕ → N.G.Dart → ℤ) (ψ : ℕ → N.toRot.dual.Vertex → ℤ) (J : ℕ → ℤ),
                R.plane.Passes R.portals (R.portals_nonempty hL1) τ cap
                  (R.runB e A U out (C₀ * (logN n + 1) ^ c₀ * (8 * D + 6) * 12) Q x y v cor) C ψ J →
                R.plane.Exact cap lam M (9 ^ τ) (betaS J τ)
                  (phiS (fillS R.portals (R.portals_nonempty hL1) ψ fun i => R.plane.least (C i)) τ) := by
  obtain ⟨C₀, c₀, h⟩ := exactFlow_of_boxes hC hL hF hA K hK
  refine ⟨C₀, c₀, fun n D hD => ?_⟩
  obtain ⟨σ, A, U, out, hU, h⟩ := h n D hD
  refine ⟨σ, A, U, out, hU, ?_⟩
  intro V _ _ N e R hpl hcon hiso hdiam hL1 hLD
  obtain ⟨Q, x, y, q1, q2, q3, q4, q5, q6, h⟩ := h N e R hpl hcon hiso hdiam hL1 hLD
  refine ⟨Q, x, y, q1, q2, q3, q4, q5, q6, ?_⟩
  intro cap τ M Λ cor v hcap hM hsum hτ hsize hcor
  obtain ⟨lam, Z, z, hfe, hZ, hZσ, hZc, -⟩ := R.exists_cut hpl hcon hL1 hcap
  have hΛ : lam ≤ Λ := (R.feas_le_sum hpl hcon hL1 hcap hfe).trans hsum
  exact ⟨lam, hfe, h cap lam Z z τ M Λ cor v hcap hfe hZ hZσ hZc hM hΛ hτ hsize hcor⟩

/-! ### An instance -/

/-- **The hypotheses of `exists_cut` hold on the triangle, and the cut has content.** The triangle is planar and
connected, the path `0, 1, 2` has an edge, the capacity `3` is nonnegative, and every value that is both the value
of a flow below these capacities and the capacity of a closed chain with `σ`-sum `1` equals `6`. -/
theorem triPath_cut :
    triNet.toRot.Planar ∧ triNet.toRot.Connected ∧ 1 ≤ triPath.L ∧ (∀ _d : triNet.G.Dart, (0 : ℤ) ≤ 3) ∧
      ∀ (lam : ℤ) (Z : List triNet.G.Dart) (z : triNet.toRot.dual.Vertex),
        triPath.plane.Feas (fun _ => 3) lam → triPath.plane.Chain Z z z → (Z.map triPath.plane.σ).sum = 1 →
        (Z.map fun _ => (3 : ℤ)).sum = lam → lam = 6 := by
  refine ⟨triNet_planar, triNet_connected, by decide, fun _ => by norm_num, ?_⟩
  intro lam Z z hfe hZ hZσ hZc
  obtain ⟨ψ, hψ⟩ := tri_feas
  have a := triPath.plane.le_cut (c := fun _ => (3 : ℤ)) hZ hZσ hZc (S := 1) (y := 6) (ψ := ψ) fun e => by
    have := hψ e
    linarith
  obtain ⟨ψ', hψ'⟩ := hfe
  have b := triPath.plane.le_cut (c := fun _ => (3 : ℤ)) tri_cut.1 tri_cut.2.1 tri_cut.2.2 (S := 1) (y := lam)
    (ψ := ψ') fun e => by
      have := hψ' e
      linarith
  omega

/-- **The hypotheses of `exactFlow_of_boxes_cut` on the network and the capacities hold together.** On the
triangle with the path `0, 1, 2`, capacity `3` on every dart, `n = 45`, `D = 2`, `K = 5`, `τ = 3`, `M = 2` and
`Λ = 27`: the network is planar, connected, without isolated nodes and of diameter at most `2`, the capacities
sum to at most `27`, `2 · 28 ≤ 5^3`, the size condition holds, a choice of portal corners exists, and the largest
value of a flow below the capacities is `6`. -/
theorem triPath_wire_cut (e : Fin 3 × Fin 3 × Kind ≃ Fin 45) :
    triNet.toRot.Planar ∧ triNet.toRot.Connected ∧ (∀ v, ∃ u, triNet.G.Adj v u) ∧ triNet.DiamLE 2 ∧
      1 ≤ triPath.L ∧ triPath.L ≤ 2 ∧ (∀ _d : triNet.G.Dart, (0 : ℤ) ≤ 3) ∧ 1 ≤ 2 ∧
      ∑ _d : triNet.G.Dart, (3 : ℤ) ≤ 27 ∧ ((2 : ℕ) : ℤ) * (27 + 1) ≤ 5 ^ 3 ∧
      18 * 45 * (1 + 9 ^ 3 * ∑ _d : triNet.G.Dart, (3 : ℤ).toNat) + 1 ≤ (45 + 2) ^ 5 ∧
      (∃ cor : triNet.toRot.dual.Vertex → triNet.G.Dart,
        ∀ f ∈ triPath.portals, triPath.Corner (cor f) ∧ triNet.toRot.dual.tail (cor f) = f) ∧
      ∀ lam : ℤ, triPath.plane.Feas (fun _ => 3) lam → (∀ y, triPath.plane.Feas (fun _ => 3) y → y ≤ lam) →
        lam = 6 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, -⟩ := triPath_portal e
  have h2 : Fintype.card triNet.G.Dart ≤ Fintype.card (Fin 3 × Fin 3) :=
    Fintype.card_le_of_injective _ SimpleGraph.Dart.toProd_injective
  simp only [Fintype.card_prod, Fintype.card_fin] at h2
  have h3 : ∑ _d : triNet.G.Dart, (3 : ℤ).toNat = 3 * Fintype.card triNet.G.Dart := by
    simp [Finset.sum_const, Finset.card_univ, mul_comm]
  have h4 : ∑ _d : triNet.G.Dart, (3 : ℤ) = 3 * (Fintype.card triNet.G.Dart : ℤ) := by
    simp [Finset.sum_const, Finset.card_univ, mul_comm]
  refine ⟨p1, p2, p3, p4, p5, p6, fun _ => by norm_num, by norm_num, ?_, by norm_num, ?_, triPath.exists_cor, ?_⟩
  · rw [h4]
    have : (Fintype.card triNet.G.Dart : ℤ) ≤ 9 := by exact_mod_cast h2
    linarith
  · rw [h3]
    norm_num
    omega
  · intro lam hfe hmax
    have a := hmax 6 tri_feas
    obtain ⟨ψ', hψ'⟩ := hfe
    have b := triPath.plane.le_cut (c := fun _ => (3 : ℤ)) tri_cut.1 tri_cut.2.1 tri_cut.2.2 (S := 1) (y := lam)
      (ψ := ψ') fun e => by
        have := hψ' e
        linarith
    omega

end SsspFlow.Congest
