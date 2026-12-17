import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67508

open PEqualNP.CircuitLowerBounds

def isAOB : GateOp → Bool
  | GateOp.and => true
  | GateOp.or => true
  | _ => false

def monotone2B (C : Circuit) : Bool :=
  C.gates.all fun g => isAOB g.op && decide (g.inputs.length ≤ 2)

theorem monotone2B_sound {C : Circuit} (h : monotone2B C = true) :
    PEqualNP.MetaComplexity.Monotone2 C := by
  intro g hg
  have := List.all_eq_true.mp h g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  refine ⟨?_, this.2⟩
  have h1 := this.1
  cases hop : g.op <;> rw [hop] at h1 <;> simp_all [isAOB]

end PEqualNP.Outside.L_meta_67508

theorem PEqualNP.Outside.L_meta_67508 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9081301279 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [0, 4]⟩,
      ⟨.or, [0, 2]⟩,
      ⟨.or, [13, 3]⟩,
      ⟨.or, [14, 4]⟩,
      ⟨.or, [12, 1]⟩,
      ⟨.or, [12, 2]⟩,
      ⟨.or, [17, 5]⟩,
      ⟨.and, [12, 6]⟩,
      ⟨.and, [14, 7]⟩,
      ⟨.and, [16, 8]⟩,
      ⟨.and, [18, 9]⟩,
      ⟨.and, [15, 10]⟩,
      ⟨.and, [1, 11]⟩,
      ⟨.or, [19, 20]⟩,
      ⟨.or, [25, 21]⟩,
      ⟨.or, [26, 22]⟩,
      ⟨.or, [27, 23]⟩,
      ⟨.or, [28, 24]⟩], 29⟩,
    PEqualNP.Outside.L_meta_67508.monotone2B_sound (by decide +kernel), by decide +kernel,
    by decide +kernel, by decide +kernel⟩
