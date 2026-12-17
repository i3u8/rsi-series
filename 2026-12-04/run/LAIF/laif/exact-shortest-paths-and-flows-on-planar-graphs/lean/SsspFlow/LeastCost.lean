import SsspFlow.StepChain
import Mathlib.Data.List.Chain

/-!
# Least costs in `Γ`

`Γ` is the set of darts with `σ = 0`. For costs `C` that are nonnegative on `Γ`, the least cost of a chain of `Γ`
from `u` to `x` is a natural number when such a chain exists; `least` takes it, and `0` otherwise.

* `Plane.chain_snoc`: a chain extends by a dart whose right face is its end.
* `Plane.distOK_least`: if `Γ` joins any two faces of `P`, the least costs satisfy `DistOK`, the hypothesis on the
  costs of the passes in `exact_chain`.
* `Plane.least_content`: on one edge with `σ = 0` and cost `3` the least cost between its two faces is `3`, so
  `least` is not constant.
-/

set_option autoImplicit false

namespace SsspFlow.FlowScaling

variable {Dart F : Type*} (G : Plane Dart F)

/-- A chain of `Γ` from `u` to `x`. -/
def Plane.GChain (u x : F) (Q : List Dart) : Prop := G.Chain Q u x ∧ ∀ e ∈ Q, G.σ e = 0

open Classical in
/-- The least cost of a chain of `Γ` from `u` to `x`, as a natural number, and `0` if there is none. -/
noncomputable def Plane.least (C : Dart → ℤ) (u x : F) : ℤ :=
  if h : ∃ n : ℕ, ∃ Q, G.GChain u x Q ∧ (Q.map C).sum = n then (Nat.find h : ℤ) else 0

theorem Plane.chain_snoc {Q : List Dart} {u : F} {e : Dart} (h : G.Chain Q u (G.rgt e)) :
    G.Chain (Q ++ [e]) u (G.lft e) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨List.isChain_append.2 ⟨h1, List.isChain_singleton _, fun a ha b hb => ?_⟩, fun a ha => ?_,
    fun a ha => ?_, fun h => by simp at h⟩
  · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    subst hb
    exact h3 a ha
  · cases Q with
    | nil =>
      simp only [List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at ha
      subst ha
      exact (h4 rfl).symm
    | cons q Q =>
      simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at ha
      subst ha
      exact h2 _ rfl
  · simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.mem_def,
      Option.some.injEq] at ha
    subst ha
    rfl

section Least

variable {C : Dart → ℤ} (hC : ∀ e, G.σ e = 0 → 0 ≤ C e)
include hC

theorem Plane.cost_nonneg {u x : F} {Q : List Dart} (hQ : G.GChain u x Q) : 0 ≤ (Q.map C).sum :=
  sum_nonneg_of fun e he => hC e (hQ.2 e he)

theorem Plane.exists_nat {u x : F} {Q : List Dart} (hQ : G.GChain u x Q) :
    ∃ n : ℕ, ∃ Q, G.GChain u x Q ∧ (Q.map C).sum = n :=
  ⟨(Q.map C).sum.toNat, Q, hQ, (Int.toNat_of_nonneg (G.cost_nonneg hC hQ)).symm⟩

/-- `least` is attained, and is at most the cost of any chain of `Γ`. -/
theorem Plane.least_spec {u x : F} {Q : List Dart} (hQ : G.GChain u x Q) :
    (∃ Q', G.GChain u x Q' ∧ (Q'.map C).sum = G.least C u x) ∧ G.least C u x ≤ (Q.map C).sum := by
  classical
  have h := G.exists_nat hC hQ
  have hl : G.least C u x = (Nat.find h : ℤ) := dif_pos h
  refine ⟨?_, ?_⟩
  · obtain ⟨Q', hQ', hs⟩ := Nat.find_spec h
    exact ⟨Q', hQ', by rw [hl, hs]⟩
  · rw [hl, ← Int.toNat_of_nonneg (G.cost_nonneg hC hQ)]
    exact_mod_cast Nat.find_min' h ⟨Q, hQ, (Int.toNat_of_nonneg (G.cost_nonneg hC hQ)).symm⟩

/-- If `Γ` joins any two faces of `P`, the least costs satisfy `DistOK`. -/
theorem Plane.distOK_least (P : Finset F) (hP : ∀ u ∈ P, ∀ v ∈ P, ∃ Q, G.GChain u v Q) :
    G.DistOK C P (G.least C) := by
  classical
  refine ⟨fun p _ => ?_, fun e he p _ => ?_, fun u hu v hv => ?_⟩
  · have h0 : G.GChain p p [] := ⟨⟨List.isChain_nil, by simp, by simp, fun _ => rfl⟩, by simp⟩
    have := (G.least_spec hC h0).2
    have hn : 0 ≤ G.least C p p := by
      obtain ⟨Q', hQ', hs⟩ := (G.least_spec hC h0).1
      rw [← hs]
      exact G.cost_nonneg hC hQ'
    simp at this
    omega
  · by_cases hr : ∃ Q, G.GChain p (G.rgt e) Q
    · obtain ⟨Q, hQ⟩ := hr
      obtain ⟨Q', hQ', hs⟩ := (G.least_spec hC hQ).1
      have hQe : G.GChain p (G.lft e) (Q' ++ [e]) :=
        ⟨G.chain_snoc hQ'.1, fun a ha => by
          rcases List.mem_append.1 ha with ha | ha
          · exact hQ'.2 a ha
          · rw [List.mem_singleton.1 ha]; exact he⟩
      have := (G.least_spec hC hQe).2
      rw [List.map_append, List.sum_append, hs] at this
      simpa using this
    · have hl : ¬ ∃ Q, G.GChain p (G.lft e) Q := by
        rintro ⟨Q, hQ⟩
        refine hr ⟨Q ++ [G.rev e], ?_, fun a ha => ?_⟩
        · have h := G.chain_snoc (e := G.rev e) (by simpa [Plane.lft] using hQ.1)
          simpa [Plane.lft, G.rev_rev] using h
        · rcases List.mem_append.1 ha with ha | ha
          · exact hQ.2 a ha
          · rw [List.mem_singleton.1 ha, G.σ_rev, he, neg_zero]
      have h0 : G.least C p (G.lft e) = 0 := by
        refine dif_neg ?_
        rintro ⟨n, Q, hQ, -⟩
        exact hl ⟨Q, hQ⟩
      have hr0 : 0 ≤ G.least C p (G.rgt e) := by
        unfold Plane.least
        split_ifs <;> simp
      rw [h0]
      have := hC e he
      omega
  · obtain ⟨Q, hQ⟩ := hP u hu v hv
    obtain ⟨Q', hQ', hs⟩ := (G.least_spec hC hQ).1
    exact ⟨Q', hQ'.1, hQ'.2, hs⟩

end Least

section Example

/-- One edge with `σ = 0` between two faces, darts `0` and `1`. -/
def edge0 : Plane (Fin 2) Bool where
  rev d := 1 - d
  rgt d := d = 0
  σ _ := 0
  rev_rev d := by revert d; decide
  σ_rev _ := by simp

/-- On `edge0` with cost `3` on both darts, the least cost between the two faces is `3`; so `distOK_least`
applies and `least` is not constant. -/
theorem least_content :
    edge0.DistOK (fun _ => 3) {true, false} (edge0.least fun _ => 3) ∧
      edge0.least (fun _ => 3) true false = 3 := by
  have hC : ∀ e, edge0.σ e = 0 → (0 : ℤ) ≤ (fun _ => (3 : ℤ)) e := fun _ _ => by norm_num
  have h1 : edge0.GChain true false [0] :=
    ⟨⟨List.isChain_singleton _, fun a ha => by simp at ha; subst ha; rfl,
      fun a ha => by simp at ha; subst ha; rfl, fun h => by simp at h⟩, fun _ _ => rfl⟩
  have h2 : edge0.GChain false true [1] :=
    ⟨⟨List.isChain_singleton _, fun a ha => by simp at ha; subst ha; rfl,
      fun a ha => by simp at ha; subst ha; rfl, fun h => by simp at h⟩, fun _ _ => rfl⟩
  refine ⟨edge0.distOK_least hC _ fun u hu v hv => ?_, ?_⟩
  · cases u <;> cases v
    · exact ⟨[], ⟨List.isChain_nil, by simp, by simp, fun _ => rfl⟩, by simp⟩
    · exact ⟨[1], h2⟩
    · exact ⟨[0], h1⟩
    · exact ⟨[], ⟨List.isChain_nil, by simp, by simp, fun _ => rfl⟩, by simp⟩
  · obtain ⟨⟨Q, hQ, hs⟩, hle⟩ := edge0.least_spec hC h1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hle
    -- a chain of `Γ` from `true` to `false` has a dart `0` in it, so it costs at least `3`
    have hne : Q ≠ [] := fun h => by rw [h] at hQ; exact absurd (hQ.1.2.2.2 rfl) (by decide)
    have : 3 ≤ (Q.map fun _ => (3 : ℤ)).sum := by
      obtain ⟨q, Q', rfl⟩ := List.exists_cons_of_ne_nil hne
      simp only [List.map_cons, List.sum_cons]
      have := sum_nonneg_of (Q := Q') (C := fun _ => (3 : ℤ)) fun _ _ => by norm_num
      omega
    omega

end Example

end SsspFlow.FlowScaling
