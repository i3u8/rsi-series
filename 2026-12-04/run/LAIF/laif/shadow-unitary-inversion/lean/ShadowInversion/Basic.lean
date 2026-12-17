import Mathlib

/-!
# Sequential two-query testers and weak duality

Registers `P, I₁, O₁, I₂, O₂` in this order; every space appends one register on the right, so the
partial trace over the last register and the tensor product with the identity on it are
`ptr` and `· ⊗ₖ 1`.

A two-query sequential tester is a pair `T₊, T₋ ≥ 0` on `P I₁ O₁ I₂ O₂` with
`T₊ + T₋ = X₂ ⊗ 1_{O₂}`, `Tr_{I₂} X₂ = X₁ ⊗ 1_{O₁}`, `Tr_{I₁} X₁ = 1_P` and `X₂, X₁ ≥ 0`.
Its value against `Ω₊, Ω₋` is `Tr[T₊ Ω₊] + Tr[T₋ Ω₋]`.

* `weak_duality`: if `Z₂ ≥ Ω₊`, `Z₂ ≥ Ω₋`, `Z₁ ⊗ 1_{I₂} ≥ Tr_{O₂} Z₂` and `Z₀ ⊗ 1_{I₁} ≥ Tr_{O₁} Z₁`
  (Loewner order), then the value of every tester is at most `Tr Z₀`, in the order of `ℂ`
  (real parts compare, imaginary parts agree).
-/

open Matrix
open scoped ComplexOrder Kronecker

namespace ShadowInversion

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Partial trace over the last tensor factor. -/
def ptr (M : Matrix (α × β) (α × β) ℂ) : Matrix α α ℂ :=
  Matrix.of fun a a' => ∑ x, M (a, x) (a', x)

omit [DecidableEq α] in
lemma trace_kron_one_mul (N : Matrix α α ℂ) (M : Matrix (α × β) (α × β) ℂ) :
    trace ((N ⊗ₖ (1 : Matrix β β ℂ)) * M) = trace (N * ptr M) := by
  simp only [trace, diag, Matrix.mul_apply, kronecker_apply, Matrix.one_apply, ptr, of_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, Finset.mul_sum, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- `0 ≤ Tr[A B]` for positive semidefinite `A, B`. -/
lemma trace_mul_nonneg {n : Type*} [Fintype n] {A B : Matrix n n ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : 0 ≤ trace (A * B) := by
  have h := (hA.hadamard hB.transpose).dotProduct_mulVec_nonneg (fun _ => 1)
  convert h using 1
  simp [trace, Matrix.mul_apply, dotProduct, mulVec, hadamard]

/-- A sequential tester with two queries on registers `P, I₁, O₁, I₂, O₂`. -/
structure Tester (P I₁ O₁ I₂ O₂ : Type*) [Fintype P] [Fintype I₁] [Fintype O₁] [Fintype I₂]
    [Fintype O₂] [DecidableEq P] [DecidableEq I₁] [DecidableEq O₁] [DecidableEq I₂]
    [DecidableEq O₂] where
  Tp : Matrix ((((P × I₁) × O₁) × I₂) × O₂) ((((P × I₁) × O₁) × I₂) × O₂) ℂ
  Tm : Matrix ((((P × I₁) × O₁) × I₂) × O₂) ((((P × I₁) × O₁) × I₂) × O₂) ℂ
  X₂ : Matrix (((P × I₁) × O₁) × I₂) (((P × I₁) × O₁) × I₂) ℂ
  X₁ : Matrix (P × I₁) (P × I₁) ℂ
  Tp_psd : Tp.PosSemidef
  Tm_psd : Tm.PosSemidef
  X₂_psd : X₂.PosSemidef
  X₁_psd : X₁.PosSemidef
  sum_eq : Tp + Tm = X₂ ⊗ₖ (1 : Matrix O₂ O₂ ℂ)
  ptr_X₂ : ptr X₂ = X₁ ⊗ₖ (1 : Matrix O₁ O₁ ℂ)
  ptr_X₁ : ptr X₁ = 1

variable {P I₁ O₁ I₂ O₂ : Type*} [Fintype P] [Fintype I₁] [Fintype O₁] [Fintype I₂]
    [Fintype O₂] [DecidableEq P] [DecidableEq I₁] [DecidableEq O₁] [DecidableEq I₂]
    [DecidableEq O₂]

/-- Success value `Tr[T₊ Ω₊] + Tr[T₋ Ω₋]` of a tester. -/
def Tester.value (T : Tester P I₁ O₁ I₂ O₂)
    (Ωp Ωm : Matrix ((((P × I₁) × O₁) × I₂) × O₂) ((((P × I₁) × O₁) × I₂) × O₂) ℂ) : ℂ :=
  trace (T.Tp * Ωp) + trace (T.Tm * Ωm)

/-- If `B - A ≥ 0` and `X ≥ 0` then `Tr[X A] ≤ Tr[X B]`. -/
lemma trace_mul_le {n : Type*} [Fintype n] {X A B : Matrix n n ℂ} (hX : X.PosSemidef)
    (h : (B - A).PosSemidef) : trace (X * A) ≤ trace (X * B) := by
  have := trace_mul_nonneg hX h
  rw [mul_sub, trace_sub] at this
  exact sub_nonneg.mp this

/-- **Weak duality** for two-query sequential testers. -/
theorem weak_duality (T : Tester P I₁ O₁ I₂ O₂)
    (Ωp Ωm Z₂ : Matrix ((((P × I₁) × O₁) × I₂) × O₂) ((((P × I₁) × O₁) × I₂) × O₂) ℂ)
    (Z₁ : Matrix ((P × I₁) × O₁) ((P × I₁) × O₁) ℂ) (Z₀ : Matrix P P ℂ)
    (hp : (Z₂ - Ωp).PosSemidef) (hm : (Z₂ - Ωm).PosSemidef)
    (h₁ : (Z₁ ⊗ₖ (1 : Matrix I₂ I₂ ℂ) - ptr Z₂).PosSemidef)
    (h₀ : (Z₀ ⊗ₖ (1 : Matrix I₁ I₁ ℂ) - ptr Z₁).PosSemidef) :
    T.value Ωp Ωm ≤ trace Z₀ := by
  have e2 : trace (T.Tp * Z₂) + trace (T.Tm * Z₂) = trace (T.X₂ * ptr Z₂) := by
    rw [← trace_add, ← add_mul, T.sum_eq, trace_kron_one_mul]
  have e1 : trace (T.X₂ * (Z₁ ⊗ₖ (1 : Matrix I₂ I₂ ℂ))) = trace (T.X₁ * ptr Z₁) := by
    rw [trace_mul_comm, trace_kron_one_mul, T.ptr_X₂, trace_mul_comm, trace_kron_one_mul]
  have e0 : trace (T.X₁ * (Z₀ ⊗ₖ (1 : Matrix I₁ I₁ ℂ))) = trace Z₀ := by
    rw [trace_mul_comm, trace_kron_one_mul, T.ptr_X₁, mul_one]
  calc T.value Ωp Ωm ≤ trace (T.Tp * Z₂) + trace (T.Tm * Z₂) :=
        add_le_add (trace_mul_le T.Tp_psd hp) (trace_mul_le T.Tm_psd hm)
    _ = trace (T.X₂ * ptr Z₂) := e2
    _ ≤ trace (T.X₂ * (Z₁ ⊗ₖ (1 : Matrix I₂ I₂ ℂ))) := trace_mul_le T.X₂_psd h₁
    _ = trace (T.X₁ * ptr Z₁) := e1
    _ ≤ trace (T.X₁ * (Z₀ ⊗ₖ (1 : Matrix I₁ I₁ ℂ))) := trace_mul_le T.X₁_psd h₀
    _ = trace Z₀ := e0

/-- The real-part form of `weak_duality`. -/
theorem weak_duality_re (T : Tester P I₁ O₁ I₂ O₂)
    (Ωp Ωm Z₂ : Matrix ((((P × I₁) × O₁) × I₂) × O₂) ((((P × I₁) × O₁) × I₂) × O₂) ℂ)
    (Z₁ : Matrix ((P × I₁) × O₁) ((P × I₁) × O₁) ℂ) (Z₀ : Matrix P P ℂ)
    (hp : (Z₂ - Ωp).PosSemidef) (hm : (Z₂ - Ωm).PosSemidef)
    (h₁ : (Z₁ ⊗ₖ (1 : Matrix I₂ I₂ ℂ) - ptr Z₂).PosSemidef)
    (h₀ : (Z₀ ⊗ₖ (1 : Matrix I₁ I₁ ℂ) - ptr Z₁).PosSemidef) :
    (T.value Ωp Ωm).re ≤ (trace Z₀).re :=
  (Complex.le_def.mp (weak_duality T Ωp Ωm Z₂ Z₁ Z₀ hp hm h₁ h₀)).1

end ShadowInversion
