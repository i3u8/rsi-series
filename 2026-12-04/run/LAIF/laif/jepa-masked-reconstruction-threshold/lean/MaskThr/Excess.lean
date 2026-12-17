import MaskThr.Basic

/-!
# The excess risk as a subspace functional

Write the covariance of the input as `Σ = S Sᵀ` and the signal loading as `A = S M`. Then the probe gain of an encoder
`E` is `tr(Mᵀ P M)`, where `P = Fᵀ (F Fᵀ)⁻¹ F` with `F = E S` is the orthogonal projector onto the row space of `E S`
(`gain_eq_proj`, `rowProj_symm`, `rowProj_idem`). Hence `0 ≤ gain ≤ tr(Mᵀ M)` (`gain_nonneg`, `gain_le`): the excess
risk `tr(Mᵀ M) - gain = tr(Mᵀ (1 - P) M)` lies between `0` and `tr(Mᵀ M)`. With `S = Σ^{1/2}` and `M = Σ^{-1/2} A`,
`tr(Mᵀ M) = Σᵢ aᵢ²/(aᵢ² + σ²)` is the largest gain of any encoder.
-/

set_option linter.unusedSectionVars false

open Matrix

namespace MaskThr

variable {d r : Type*} [Fintype d] [Fintype r] [DecidableEq d] [DecidableEq r]

/-- The projector `Fᵀ (F Fᵀ)⁻¹ F` onto the row space of `F`. -/
noncomputable def rowProj (F : Matrix r d ℝ) : Matrix d d ℝ := Fᵀ * (F * Fᵀ)⁻¹ * F

/-- A trace of the form `tr(Nᵀ N)` is a sum of squares. -/
theorem trace_tmul_self_nonneg {m n : Type*} [Fintype m] [Fintype n] (N : Matrix m n ℝ) :
    0 ≤ trace (Nᵀ * N) := by
  simp only [trace, diag, Matrix.mul_apply, transpose_apply]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

/-- **The gain through the projector.** For `Σ = S Sᵀ` and `A = S M`, the gain of `E` is `tr(Mᵀ P M)`. -/
theorem gain_eq_proj (S : Matrix d d ℝ) (M : Matrix d r ℝ) (E : Matrix r d ℝ) :
    probeGain (S * Sᵀ) (S * M) E = trace (Mᵀ * rowProj (E * S) * M) := by
  unfold probeGain rowProj
  have h1 : E * (S * M) = E * S * M := (Matrix.mul_assoc _ _ _).symm
  have h2 : E * (S * Sᵀ) * Eᵀ = E * S * (E * S)ᵀ := by
    rw [transpose_mul]; simp only [Matrix.mul_assoc]
  rw [h1, h2, transpose_mul]
  simp only [Matrix.mul_assoc]

/-- The projector is symmetric. -/
theorem rowProj_symm (F : Matrix r d ℝ) : (rowProj F)ᵀ = rowProj F := by
  unfold rowProj
  rw [transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv, transpose_mul, transpose_transpose,
    Matrix.mul_assoc]

/-- The projector is idempotent when `F Fᵀ` is invertible. -/
theorem rowProj_idem {F : Matrix r d ℝ} (h : IsUnit (F * Fᵀ).det) : rowProj F * rowProj F = rowProj F := by
  unfold rowProj
  calc Fᵀ * (F * Fᵀ)⁻¹ * F * (Fᵀ * (F * Fᵀ)⁻¹ * F)
      = Fᵀ * (F * Fᵀ)⁻¹ * ((F * Fᵀ) * (F * Fᵀ)⁻¹) * F := by simp only [Matrix.mul_assoc]
    _ = Fᵀ * (F * Fᵀ)⁻¹ * F := by rw [mul_nonsing_inv _ h, Matrix.mul_one]

/-- `tr(Nᵀ Q N) = tr((Q N)ᵀ (Q N))` for a symmetric idempotent `Q`. -/
theorem trace_proj_eq {Q : Matrix d d ℝ} (hs : Qᵀ = Q) (hi : Q * Q = Q) (N : Matrix d r ℝ) :
    trace (Nᵀ * Q * N) = trace ((Q * N)ᵀ * (Q * N)) := by
  rw [transpose_mul, hs, show Nᵀ * Q * (Q * N) = Nᵀ * (Q * Q) * N by simp only [Matrix.mul_assoc], hi]

/-- **The gain is nonnegative.** -/
theorem gain_nonneg (S : Matrix d d ℝ) (M : Matrix d r ℝ) {E : Matrix r d ℝ}
    (h : IsUnit ((E * S) * (E * S)ᵀ).det) : 0 ≤ probeGain (S * Sᵀ) (S * M) E := by
  rw [gain_eq_proj, trace_proj_eq (rowProj_symm _) (rowProj_idem h)]
  exact trace_tmul_self_nonneg _

/-- **The gain is at most `tr(Mᵀ M)`**, so the excess risk `tr(Mᵀ M) - gain` is nonnegative. -/
theorem gain_le (S : Matrix d d ℝ) (M : Matrix d r ℝ) {E : Matrix r d ℝ}
    (h : IsUnit ((E * S) * (E * S)ᵀ).det) : probeGain (S * Sᵀ) (S * M) E ≤ trace (Mᵀ * M) := by
  have hs : (1 - rowProj (E * S))ᵀ = 1 - rowProj (E * S) := by rw [transpose_sub, transpose_one, rowProj_symm]
  have hi : (1 - rowProj (E * S)) * (1 - rowProj (E * S)) = 1 - rowProj (E * S) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, rowProj_idem h, sub_self, sub_zero]
  have e : trace (Mᵀ * (1 - rowProj (E * S)) * M) = trace (Mᵀ * M) - trace (Mᵀ * rowProj (E * S) * M) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, trace_sub]
  have := trace_tmul_self_nonneg ((1 - rowProj (E * S)) * M)
  rw [← trace_proj_eq hs hi, e] at this
  rw [gain_eq_proj]; linarith

/-! ### Non-vacuity -/

/-- The signal direction `e₁` in two dimensions. -/
noncomputable def exM : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
/-- An encoder that mixes the signal with a second coordinate. -/
noncomputable def exE : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]
/-- The identity as the square root of the covariance. -/
noncomputable def exI : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- **Content of the bound.** With `S = 1` (`exI`), `M = e₁` and the encoder `(1, 1)`, the hypothesis holds, the largest gain is
`tr(Mᵀ M) = 1`, and the encoder attains only `1/2`, so the excess is positive; the encoder `Mᵀ` attains `1`. -/
theorem gain_le_content :
    IsUnit ((exE * exI) * (exE * exI)ᵀ).det ∧ trace (exMᵀ * exM) = 1 ∧
      probeGain (exI * exIᵀ) (exI * exM) exE = 1 / 2 ∧ probeGain (exI * exIᵀ) (exI * exM) exMᵀ = 1 := by
  have hS : exI = 1 := rfl
  have hEE : (exE * exI) * (exE * exI)ᵀ = !![2] := by
    ext i j; fin_cases i; fin_cases j; simp [exE, exI, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hEM : exE * (exI * exM) = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [exE, exM, exI, Matrix.mul_apply, Fin.sum_univ_two]
  have hES : exE * (exI * exIᵀ) * exEᵀ = !![2] := by rw [hS, transpose_one, Matrix.mul_one, ← hEE, hS, Matrix.mul_one]
  have hMM : exMᵀ * exM = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [exM, Matrix.mul_apply, Fin.sum_univ_two]
  have hMS : exMᵀ * (exI * exIᵀ) * exMᵀᵀ = 1 := by rw [hS, transpose_one, Matrix.mul_one, Matrix.mul_one, transpose_transpose, hMM]
  have hM1 : exMᵀ * (exI * exM) = 1 := by rw [hS, Matrix.one_mul, hMM]
  have h2 : (!![2] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![1 / 2] := by
    rw [inv_eq_left_inv]; ext i j; fin_cases i; fin_cases j; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hEE]; simp [Matrix.det_fin_one]
  · rw [hMM, trace_one, Fintype.card_fin, Nat.cast_one]
  · unfold probeGain; rw [hEM, hES, h2, transpose_one, Matrix.one_mul, Matrix.mul_one]; simp [trace_fin_one]
  · unfold probeGain; rw [hM1, hMS]; simp

end MaskThr
