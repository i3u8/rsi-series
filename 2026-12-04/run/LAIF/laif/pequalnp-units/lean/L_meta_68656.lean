import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68656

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

end PEqualNP.Outside.L_meta_68656

theorem PEqualNP.Outside.L_meta_68656 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 23600191358 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [6, 8]⟩,
      ⟨.or, [11, 12]⟩,
      ⟨.and, [2, 13]⟩,
      ⟨.or, [10, 12]⟩,
      ⟨.and, [5, 15]⟩,
      ⟨.or, [9, 15]⟩,
      ⟨.and, [1, 17]⟩,
      ⟨.or, [6, 7]⟩,
      ⟨.or, [9, 19]⟩,
      ⟨.or, [11, 20]⟩,
      ⟨.and, [3, 21]⟩,
      ⟨.or, [0, 4]⟩,
      ⟨.or, [7, 8]⟩,
      ⟨.or, [9, 24]⟩,
      ⟨.or, [10, 25]⟩,
      ⟨.or, [11, 26]⟩,
      ⟨.and, [23, 27]⟩,
      ⟨.or, [14, 16]⟩,
      ⟨.or, [18, 29]⟩,
      ⟨.or, [22, 30]⟩,
      ⟨.or, [28, 31]⟩], 32⟩,
    PEqualNP.Outside.L_meta_68656.monotone2B_sound (by decide +kernel), by decide +kernel,
    by decide +kernel, by decide +kernel⟩
