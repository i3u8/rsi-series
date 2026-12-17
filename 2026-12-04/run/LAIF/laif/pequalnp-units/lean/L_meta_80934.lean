import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80934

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

end PEqualNP.Outside.L_meta_80934

theorem PEqualNP.Outside.L_meta_80934 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 53548946731 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.and, [0, 9]⟩,
      ⟨.or, [0, 4]⟩,
      ⟨.and, [7, 13]⟩,
      ⟨.or, [1, 4]⟩,
      ⟨.and, [8, 15]⟩,
      ⟨.or, [3, 15]⟩,
      ⟨.or, [5, 17]⟩,
      ⟨.and, [10, 18]⟩,
      ⟨.or, [3, 13]⟩,
      ⟨.or, [5, 20]⟩,
      ⟨.and, [11, 21]⟩,
      ⟨.or, [2, 21]⟩,
      ⟨.and, [6, 23]⟩,
      ⟨.or, [12, 14]⟩,
      ⟨.or, [16, 25]⟩,
      ⟨.or, [19, 26]⟩,
      ⟨.or, [22, 27]⟩,
      ⟨.or, [24, 28]⟩], 29⟩,
    PEqualNP.Outside.L_meta_80934.monotone2B_sound (by decide +kernel), by decide +kernel,
    by decide +kernel, by decide +kernel⟩
