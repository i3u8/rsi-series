import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65764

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

end PEqualNP.Outside.L_meta_65764

theorem PEqualNP.Outside.L_meta_65764 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20395235 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.and, [4, 9]⟩,
      ⟨.or, [2, 3]⟩,
      ⟨.and, [8, 11]⟩,
      ⟨.or, [1, 11]⟩,
      ⟨.and, [7, 13]⟩,
      ⟨.or, [0, 1]⟩,
      ⟨.or, [2, 15]⟩,
      ⟨.or, [4, 16]⟩,
      ⟨.and, [5, 17]⟩,
      ⟨.or, [3, 15]⟩,
      ⟨.or, [4, 19]⟩,
      ⟨.and, [6, 20]⟩,
      ⟨.or, [10, 12]⟩,
      ⟨.or, [14, 22]⟩,
      ⟨.or, [18, 23]⟩,
      ⟨.or, [21, 24]⟩], 25⟩,
    PEqualNP.Outside.L_meta_65764.monotone2B_sound (by decide +kernel), by decide +kernel,
    by decide +kernel, by decide +kernel⟩
