import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68526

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

end PEqualNP.Outside.L_meta_68526

theorem PEqualNP.Outside.L_meta_68526 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10160997573 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.and, [2, 9]⟩,
      ⟨.or, [6, 8]⟩,
      ⟨.and, [0, 13]⟩,
      ⟨.or, [6, 9]⟩,
      ⟨.and, [5, 15]⟩,
      ⟨.or, [6, 7]⟩,
      ⟨.or, [10, 17]⟩,
      ⟨.and, [1, 18]⟩,
      ⟨.or, [11, 15]⟩,
      ⟨.and, [3, 20]⟩,
      ⟨.or, [9, 13]⟩,
      ⟨.or, [10, 22]⟩,
      ⟨.and, [4, 23]⟩,
      ⟨.or, [12, 14]⟩,
      ⟨.or, [16, 25]⟩,
      ⟨.or, [19, 26]⟩,
      ⟨.or, [21, 27]⟩,
      ⟨.or, [24, 28]⟩], 29⟩,
    PEqualNP.Outside.L_meta_68526.monotone2B_sound (by decide +kernel), by decide +kernel,
    by decide +kernel, by decide +kernel⟩
