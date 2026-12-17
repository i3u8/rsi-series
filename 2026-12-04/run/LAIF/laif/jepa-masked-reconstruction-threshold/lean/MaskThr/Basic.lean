import Mathlib

/-!
# Latent prediction against masked reconstruction: the exact algebra of the reduction

Two views `x₁, x₂` with signal loading `A : d × r`. For an encoder `E : r × d` the best linear probe of the signal
from `z = E x₁` explains `probeGain Σ A E = tr((E A)ᵀ (E Σ Eᵀ)⁻¹ (E A))` (Σ the covariance of `x₁`); its risk is
`r - probeGain`.

* `probeGain_mul_left`: the gain depends only on the row space of `E`.
* `probeGain_perturb`: for `W` with `Wᵀ A = 0` and `Uᵀ Σ W = 0`, the gain of `(U + W)ᵀ` is
  `tr((Uᵀ A)ᵀ (Uᵀ Σ U + Wᵀ Σ W)⁻¹ (Uᵀ A))`.
* `proj_kills`, `orth_part`: if `Σ` commutes with the projection `P` and `P A = A`, then `(1 - P) Σ⁻¹ A B = 0`, and
  for `Ĉ = Σ̂ Cᵀ + S` with `(1 - P) Cᵀ = 0` the part `(1 - P) Σ̂⁻¹ Ĉ V` equals `(1 - P) Σ̂⁻¹ S V`.
* `cond_orth`: `W = (1 - P) V` meets the hypotheses of `probeGain_perturb` when `P = U Uᵀ`, `P U = U`, `P A = A`.
-/

set_option linter.unusedSectionVars false

open Matrix

namespace MaskThr

variable {d r : Type*} [Fintype d] [Fintype r] [DecidableEq d] [DecidableEq r]

/-- The variance of the signal explained by the best linear probe from `z = E x`. -/
noncomputable def probeGain (S : Matrix d d ℝ) (A : Matrix d r ℝ) (E : Matrix r d ℝ) : ℝ :=
  trace ((E * A)ᵀ * (E * S * Eᵀ)⁻¹ * (E * A))

/-- **Row-space invariance.** For invertible `L`, the encoders `L E` and `E` explain the same variance. -/
theorem probeGain_mul_left (S : Matrix d d ℝ) (A : Matrix d r ℝ) (E : Matrix r d ℝ) {L : Matrix r r ℝ}
    (hL : IsUnit L.det) (hE : IsUnit (E * S * Eᵀ).det) :
    probeGain S A (L * E) = probeGain S A E := by
  have hLt : IsUnit Lᵀ.det := by rwa [det_transpose]
  have e : L * E * S * (L * E)ᵀ = L * (E * S * Eᵀ) * Lᵀ := by
    simp only [transpose_mul, Matrix.mul_assoc]
  unfold probeGain
  rw [e, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  simp only [transpose_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left (h := hLt),
    Matrix.nonsing_inv_mul_cancel_left (h := hL)]

/-- **The reduction.** If `Wᵀ A = 0` and `Uᵀ Σ W = 0` with `Σ` symmetric, the encoder `(U + W)ᵀ` sees the signal
through `Uᵀ A` and the embedding covariance `Uᵀ Σ U + Wᵀ Σ W`. -/
theorem probeGain_perturb {S : Matrix d d ℝ} (hS : Sᵀ = S) (A : Matrix d r ℝ) {U W : Matrix d r ℝ}
    (hWA : Wᵀ * A = 0) (hUW : Uᵀ * S * W = 0) :
    probeGain S A (U + W)ᵀ = trace ((Uᵀ * A)ᵀ * (Uᵀ * S * U + Wᵀ * S * W)⁻¹ * (Uᵀ * A)) := by
  have hWU : Wᵀ * S * U = 0 := by
    have := congrArg transpose hUW
    simpa [transpose_mul, hS, Matrix.mul_assoc] using this
  have e1 : (U + W)ᵀ * A = Uᵀ * A := by rw [transpose_add, Matrix.add_mul, hWA, add_zero]
  have e2 : (U + W)ᵀ * S * (U + W)ᵀᵀ = Uᵀ * S * U + Wᵀ * S * W := by
    rw [transpose_transpose, transpose_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hUW,
      hWU, add_zero, zero_add]
  unfold probeGain
  rw [e1, e2]

/-- If `Σ` commutes with the projection `P` and `P A = A`, then `(1 - P) Σ⁻¹ A B = 0`: the population regression
coefficients have no part outside the signal span. -/
theorem proj_kills {S P : Matrix d d ℝ} {A : Matrix d r ℝ} (hSP : S * P = P * S) (hS : IsUnit S.det)
    (hPA : P * A = A) {m : Type*} [Fintype m] (B : Matrix r m ℝ) : (1 - P) * (S⁻¹ * A * B) = 0 := by
  have hc : P * S⁻¹ = S⁻¹ * P := by
    calc P * S⁻¹ = S⁻¹ * (S * P) * S⁻¹ := by rw [← Matrix.mul_assoc S⁻¹ S P, nonsing_inv_mul _ hS, Matrix.one_mul]
    _ = S⁻¹ * (P * S) * S⁻¹ := by rw [hSP]
    _ = S⁻¹ * P := by rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hS, Matrix.mul_one]
  calc (1 - P) * (S⁻¹ * A * B) = (S⁻¹ * A - P * S⁻¹ * A) * B := by
        simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    _ = (S⁻¹ * A - S⁻¹ * (P * A)) * B := by rw [hc, Matrix.mul_assoc S⁻¹ P A]
    _ = 0 := by rw [hPA, sub_self, Matrix.zero_mul]

/-- **The exact identity.** If `Ĉ = Σ̂ Cᵀ + S` and `(1 - P) Cᵀ = 0`, the part of `Σ̂⁻¹ Ĉ V` outside the signal span
depends only on `S`. -/
theorem orth_part {Sh P Ct Sm : Matrix d d ℝ} (hSh : IsUnit Sh.det) (hC : (1 - P) * Ct = 0)
    (V : Matrix d r ℝ) : (1 - P) * (Sh⁻¹ * (Sh * Ct + Sm)) * V = (1 - P) * (Sh⁻¹ * Sm) * V := by
  rw [Matrix.mul_add, ← Matrix.mul_assoc Sh⁻¹ Sh Ct, nonsing_inv_mul _ hSh, Matrix.one_mul, Matrix.mul_add, hC,
    zero_add]

/-- **The hypotheses of the reduction hold** for `W = (1 - P) V` when `P = U Uᵀ` with `Uᵀ U = 1`, `P A = A` and
`Σ` commutes with `P`. -/
theorem cond_orth {S : Matrix d d ℝ} {U A : Matrix d r ℝ} (hU : Uᵀ * U = 1) (hPA : U * Uᵀ * A = A)
    (hSP : S * (U * Uᵀ) = U * Uᵀ * S) (V : Matrix d r ℝ) :
    ((1 - U * Uᵀ) * V)ᵀ * A = 0 ∧ Uᵀ * S * ((1 - U * Uᵀ) * V) = 0 := by
  have hPt : (U * Uᵀ)ᵀ = U * Uᵀ := by rw [transpose_mul, transpose_transpose]
  have hUP : Uᵀ * (1 - U * Uᵀ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hU, Matrix.one_mul, sub_self]
  constructor
  · rw [transpose_mul, transpose_sub, transpose_one, hPt, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, hPA,
      sub_self, Matrix.mul_zero]
  · have : S * (1 - U * Uᵀ) = (1 - U * Uᵀ) * S := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hSP]
    rw [Matrix.mul_assoc Uᵀ S, ← Matrix.mul_assoc S, this, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hUP,
      Matrix.zero_mul]

/-! ### Non-vacuity -/

/-- The covariance `diag(1, 2)`. -/
noncomputable def exS : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]
/-- The signal along the first coordinate. -/
noncomputable def exA : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
/-- The encoder direction along the signal. -/
noncomputable def exU : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
/-- A tilt into the second coordinate. -/
noncomputable def exW : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

/-- **Content of the reduction.** For `Σ = diag(1, 2)`, `A = U = e₁` and `W = e₂` the hypotheses of
`probeGain_perturb` hold, the encoder `Uᵀ` explains gain `1`, and the tilted encoder `(U + W)ᵀ` only `1/3`, so the
excess risk is positive. -/
theorem probeGain_perturb_content :
    exWᵀ * exA = 0 ∧ exUᵀ * exS * exW = 0 ∧ probeGain exS exA exUᵀ = 1 ∧ probeGain exS exA (exU + exW)ᵀ = 1 / 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j; simp [exW, exA, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i; fin_cases j; simp [exU, exS, exW, Matrix.mul_apply, Fin.sum_univ_two]
  · have h : exUᵀ * exS * exUᵀᵀ = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [exU, exS, Matrix.mul_apply, Fin.sum_univ_two]
    have h2 : exUᵀ * exA = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [exU, exA, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [probeGain, h, h2, inv_one, Matrix.mul_one, transpose_one, trace_one, Fintype.card_fin, Nat.cast_one]
  · have h : (exU + exW)ᵀ * exS * (exU + exW)ᵀᵀ = !![3] := by
      ext i j; fin_cases i; fin_cases j; simp [exU, exW, exS, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have h2 : (exU + exW)ᵀ * exA = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [exU, exW, exA, Matrix.mul_apply, Fin.sum_univ_two]
    have h3 : (!![3] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![1 / 3] := by
      rw [inv_eq_left_inv]; ext i j; fin_cases i; fin_cases j; simp <;> norm_num
    simp only [probeGain, h, h2, h3, transpose_one, Matrix.one_mul, Matrix.mul_one]
    simp [trace_fin_one]

end MaskThr
