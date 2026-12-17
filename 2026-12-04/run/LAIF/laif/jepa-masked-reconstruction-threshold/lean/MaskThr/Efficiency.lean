import MaskThr.Basic

/-!
# The maximum-likelihood encoder has the row space of the canonical directions

In the two-view model with unrestricted noise covariances the maximum-likelihood loading of view 1 is `W = Σ U M`,
with `Σ` the sample covariance of view 1, `U` the first canonical directions and `M` invertible. The encoder of the
posterior mean of the latent is `Wᵀ Σ⁻¹ = Mᵀ Uᵀ` (`mle_encoder`), so it explains the same variance as the canonical
encoder `Uᵀ` (`mle_gain`).
-/

set_option linter.unusedSectionVars false

open Matrix

namespace MaskThr

variable {d r : Type*} [Fintype d] [Fintype r] [DecidableEq d] [DecidableEq r]

/-- The posterior-mean encoder of the maximum-likelihood loading. -/
theorem mle_encoder {S : Matrix d d ℝ} (hS : Sᵀ = S) (hSu : IsUnit S.det) (U : Matrix d r ℝ) (M : Matrix r r ℝ) :
    (S * U * M)ᵀ * S⁻¹ = Mᵀ * Uᵀ := by
  rw [transpose_mul, transpose_mul, hS, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hSu, Matrix.mul_one]

/-- **The maximum-likelihood encoder explains the same variance as the canonical encoder.** -/
theorem mle_gain {S : Matrix d d ℝ} (hS : Sᵀ = S) (hSu : IsUnit S.det) (Sx : Matrix d d ℝ) (A : Matrix d r ℝ)
    (U : Matrix d r ℝ) {M : Matrix r r ℝ} (hM : IsUnit M.det) (hE : IsUnit (Uᵀ * Sx * Uᵀᵀ).det) :
    probeGain Sx A ((S * U * M)ᵀ * S⁻¹) = probeGain Sx A Uᵀ := by
  rw [mle_encoder hS hSu U M]
  exact probeGain_mul_left Sx A Uᵀ (by rwa [det_transpose]) hE

/-! ### Non-vacuity -/

/-- **Content.** The hypotheses of `mle_gain` hold for `Σ = Sx = 1`, `U = e₁` in two dimensions and `M = 2`, and both
encoders explain the gain `1` of the signal `e₁`. -/
theorem mle_gain_content :
    IsUnit (!![2] : Matrix (Fin 1) (Fin 1) ℝ).det ∧ IsUnit (exUᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * exUᵀᵀ).det ∧
      probeGain 1 exA exUᵀ = 1 := by
  have h1 : exUᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * exUᵀᵀ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [exU, Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : exUᵀ * exA = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [exU, exA, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, by rw [h1]; simp, ?_⟩
  · rw [Matrix.det_fin_one]; simp
  · unfold probeGain; rw [h1, h2]; simp
end MaskThr
