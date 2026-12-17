import MinCutLambda.Multicut
import MinCutLambda.LBFamily

/-!
# Non-vacuity for `MinCutLambda.Multicut`

* `isCert_self`: every edge set is a `k`-certificate of itself, so the hypothesis can hold.
* `cut_AD_content`: on two switch inputs with `q = 2` the shore `A ∪ D` has 0 and 2 crossing edges, so the
  cut value of `cut_AD` depends on the input, and the shore `A` alone has 4.
* `cert_needed`: without the certificate hypothesis the conclusion of `cost_eq_of_lt` fails: on one edge
  between two vertices, the empty subset has no edge between different labels while the edge set has one.
-/

namespace MinCutLambda

theorem isCert_self {ι V : Type*} [DecidableEq V] (ends : ι → V × V) (E : Finset ι) (k : ℕ) :
    IsCert ends E E k := ⟨subset_rfl, fun _ => min_le_right _ _⟩

/-- One edge between the vertices 0 and 1 of `Fin 2`, labelled by the identity. -/
def oneEdge : Unit → Fin 2 × Fin 2 := fun _ => (0, 1)

theorem cert_needed :
    (cost oneEdge (∅ : Finset Unit) (id : Fin 2 → Fin 2)).card < 1 ∧
      cost oneEdge (∅ : Finset Unit) (id : Fin 2 → Fin 2) ≠ cost oneEdge {()} id ∧
      ¬ IsCert oneEdge {()} ∅ 1 := by
  refine ⟨by simp [cost], by decide, fun h => ?_⟩
  have := h.2 {0}
  revert this; decide

/-- The certificate theorem applies on a nontrivial instance: `E` itself, two labels, one edge across. -/
theorem cost_eq_of_lt_sat : cost oneEdge {()} (id : Fin 2 → Fin 2) = cost oneEdge {()} id ∧
    (cost oneEdge {()} (id : Fin 2 → Fin 2)).card = 1 :=
  ⟨cost_eq_of_lt oneEdge (isCert_self oneEdge {()} 2) id (by decide), by decide⟩

/-- The cut of the shore `A ∪ D` reads the weight of the input. -/
theorem cut_AD_content :
    cutVal (q := 2) (fun _ _ => false) ![true, false, false, true] = 0 ∧
      cutVal (q := 2) (fun i j => decide (i = 0 ∧ j = 0)) ![true, false, false, true] = 2 ∧
      cutVal (q := 2) (fun i j => decide (i = 0 ∧ j = 0)) ![true, false, false, false] = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [cut_AD]; decide
  · rw [cut_AD]; decide
  · rw [cut_A]; rfl

end MinCutLambda
