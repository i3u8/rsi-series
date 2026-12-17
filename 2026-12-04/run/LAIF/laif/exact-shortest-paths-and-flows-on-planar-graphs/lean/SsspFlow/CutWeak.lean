import SsspFlow.TheoremD

/-!
# Weak duality of flows and cuts on a rotation system

A flow on the darts of a rotation system `G` is a function `f : E → ℤ` with `f (rev x) = - f x`.
It respects the lengths `w` if `f x ≤ w x`, and it is an `st`-flow if the net outflow
`G.outflow f u` vanishes at every vertex `u ≠ s, t`.

* `outflow_sum_eq`: the net outflow of a vertex set is the flow on the darts leaving it.
* `outflow_le_cutVal`: the value of an `st`-flow that respects `w` is at most the capacity of every
  `st`-cut.
* `outflow_le_of_isLeast`: hence at most the minimum `st`-cut.
* `outflow_le_cutVal_instance`: the hypotheses hold on a one-edge map with a flow of value `1`.
-/

set_option autoImplicit false

namespace SsspFlow

open FourColor

noncomputable section

namespace RotSystem

variable {E : Type*} [Fintype E] [DecidableEq E] (G : RotSystem E)

open Classical in
/-- The net outflow of `f` at a vertex `u`: the sum of `f` over the darts with tail `u`. -/
def outflow (f : E → ℤ) (u : G.Vertex) : ℤ := ∑ x ∈ Finset.univ.filter (G.tail · = u), f x

open Classical in
/-- The flow on the darts with both ends in `S` sums to zero. -/
theorem sum_inside_eq_zero (f : E → ℤ) (hanti : ∀ x, f (G.rev x) = - f x) (S : Set G.Vertex) :
    ∑ x ∈ Finset.univ.filter (fun x => G.tail x ∈ S ∧ G.head x ∈ S), f x = 0 := by
  refine Finset.sum_involution (fun x _ => G.rev x) (fun x _ => by rw [hanti]; ring)
    (fun x _ _ e => absurd e (G.rev_ne x)) (fun x hx => ?_) (fun x _ => G.rev_rev x)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact ⟨hx.2, by rw [head, G.rev_rev]; exact hx.1⟩

open Classical in
/-- The net outflow of a set `S` of vertices, summed over its vertices, is the flow on the darts
from `S` to its complement. -/
theorem outflow_sum_eq (f : E → ℤ) (hanti : ∀ x, f (G.rev x) = - f x) (S : Set G.Vertex) :
    ∑ x ∈ Finset.univ.filter (fun x => G.tail x ∈ S), f x = ∑ x ∈ G.cutDarts S, f x := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun x => G.head x ∈ S), Finset.filter_filter,
    Finset.filter_filter, G.sum_inside_eq_zero f hanti S, zero_add]
  rfl

open Classical in
/-- **Weak duality.** The value of an `st`-flow that respects the lengths `w` is at most the
capacity of every `st`-cut. -/
theorem outflow_le_cutVal (w : E → ℕ) (f : E → ℤ) (hanti : ∀ x, f (G.rev x) = - f x)
    (hcap : ∀ x, f x ≤ w x) {s t : G.Vertex}
    (hcons : ∀ u, u ≠ s → u ≠ t → G.outflow f u = 0) {S : Set G.Vertex} (hs : s ∈ S)
    (ht : t ∉ S) : G.outflow f s ≤ G.cutVal w S := by
  set A := Finset.univ.filter (fun x => G.tail x ∈ S)
  have hA : ∑ x ∈ A, f x = G.outflow f s := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := G.tail) (t := A.image G.tail)
      (fun x hx => Finset.mem_image_of_mem _ hx)]
    have hfib : ∀ u, u ∈ S → ∑ x ∈ A with G.tail x = u, f x = G.outflow f u := by
      intro u hu
      unfold outflow
      congr 1
      ext x
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hu, h⟩⟩
    rw [Finset.sum_eq_single s]
    · exact hfib s hs
    · intro u hu hus
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
      have hxS : G.tail x ∈ S := (Finset.mem_filter.1 hx).2
      rw [hfib _ hxS]
      exact hcons _ hus fun e => ht (e ▸ hxS)
    · intro hs'
      rw [hfib s hs]
      unfold outflow
      refine Finset.sum_eq_zero fun x hx => absurd (Finset.mem_image.2 ⟨x, ?_, ?_⟩) hs'
      · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx ▸ hs
      · exact (Finset.mem_filter.1 hx).2
  rw [← hA, G.outflow_sum_eq f hanti S, cutVal, Nat.cast_sum]
  exact Finset.sum_le_sum fun x _ => hcap x

/-- Weak duality against the minimum `st`-cut. -/
theorem outflow_le_of_isLeast (w : E → ℕ) (f : E → ℤ) (hanti : ∀ x, f (G.rev x) = - f x)
    (hcap : ∀ x, f x ≤ w x) {s t : G.Vertex}
    (hcons : ∀ u, u ≠ s → u ≠ t → G.outflow f u = 0) {v : ℕ}
    (hv : IsLeast (G.cutVals w s t) v) : G.outflow f s ≤ v := by
  obtain ⟨⟨S, hs, ht, rfl⟩, -⟩ := hv
  exact G.outflow_le_cutVal w f hanti hcap hcons hs ht

/-- The one-edge map on the darts `Bool`: `rev` swaps them and `rot` is the identity, so each dart
is its own vertex. -/
def edgeMap : RotSystem Bool where
  rev := not
  rev_rev := Bool.not_not
  rev_ne := fun x => by cases x <;> decide
  rot := 1

open Classical in
/-- The hypotheses of weak duality can hold with a flow of value `1`: one unit along the edge of
`edgeMap` from the tail of `true` to the tail of `false`, with lengths `1`. -/
theorem outflow_le_cutVal_instance :
    ∃ f : Bool → ℤ, (∀ x, f (edgeMap.rev x) = - f x) ∧ (∀ x, f x ≤ (1 : ℕ)) ∧
      (∀ u, u ≠ edgeMap.tail true → u ≠ edgeMap.tail false → edgeMap.outflow f u = 0) ∧
      edgeMap.outflow f (edgeMap.tail true) = 1 := by
  have hne : edgeMap.tail true ≠ edgeMap.tail false := by
    rw [Ne, tail_eq_iff]
    intro h
    obtain ⟨n, hn⟩ := fconnect_iff_iterate.1 h
    have hid : edgeMap.toHypermap.node = id := funext fun _ => rfl
    rw [hid, Function.iterate_id] at hn
    exact Bool.noConfusion hn
  refine ⟨fun x => if x then 1 else -1, fun x => by cases x <;> simp [edgeMap],
    fun x => by cases x <;> simp, fun u h1 h2 => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := edgeMap.exists_tail_eq u
    cases x
    · exact absurd rfl h2
    · exact absurd rfl h1
  · unfold outflow
    rw [Finset.sum_eq_single true]
    · simp
    · intro b hb hbt
      cases b
      · exact absurd (Finset.mem_filter.1 hb).2 (Ne.symm hne)
      · exact absurd rfl hbt
    · simp

end RotSystem

end

end SsspFlow
