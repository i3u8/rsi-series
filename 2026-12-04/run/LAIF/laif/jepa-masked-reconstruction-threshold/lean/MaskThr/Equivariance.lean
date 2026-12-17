import Mathlib

/-!
# Whitening turns a linear map of the data into a rotation; gradient descent commutes with it

* `whiten_orth`, `whiten_rotates`: if `B` whitens the covariance `Σ_X` (`B Σ_X Bᵀ = 1`), `A` whitens
  `Σ_Y = T Σ_X Tᵀ` (`A Σ_Y Aᵀ = 1`) and `B` is invertible, then `O = A T B⁻¹` is orthogonal and `A T = O B`: the
  whitened samples of the transformed data are a rotation of the whitened samples of the original data.
* `gd_equivariant`: if a linear map `Φ` of the parameters carries the gradient of one loss to the gradient of the
  other (`Φ (g_Y θ) = g_X (Φ θ)`), then `Φ` carries every gradient-descent iterate of the first loss to the iterate of
  the second loss started at the image of the starting point.
-/

set_option linter.unusedSectionVars false

open Matrix

namespace MaskThr

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **Whitening after a linear map is a rotation.** -/
theorem whiten_orth {A B T SX SY : Matrix d d ℝ} (hA : A * SY * Aᵀ = 1) (hB : B * SX * Bᵀ = 1)
    (hT : SY = T * SX * Tᵀ) (hBu : IsUnit B.det) : (A * T * B⁻¹) * (A * T * B⁻¹)ᵀ = 1 := by
  have hBt : IsUnit Bᵀ.det := by rwa [det_transpose]
  have hSX : SX = B⁻¹ * (Bᵀ)⁻¹ := by
    calc SX = B⁻¹ * (B * SX * Bᵀ) * (Bᵀ)⁻¹ := by
          simp only [Matrix.mul_assoc, mul_nonsing_inv _ hBt, Matrix.mul_one]
          rw [← Matrix.mul_assoc, nonsing_inv_mul _ hBu, Matrix.one_mul]
      _ = B⁻¹ * (Bᵀ)⁻¹ := by rw [hB, Matrix.mul_one]
  calc (A * T * B⁻¹) * (A * T * B⁻¹)ᵀ = A * (T * (B⁻¹ * (Bᵀ)⁻¹) * Tᵀ) * Aᵀ := by
        rw [transpose_mul, transpose_mul, transpose_nonsing_inv]; simp only [Matrix.mul_assoc]
    _ = A * SY * Aᵀ := by rw [← hSX, ← hT]
    _ = 1 := hA

/-- The whitened transformed data are the rotation `O = A T B⁻¹` of the whitened data. -/
theorem whiten_rotates {A B T : Matrix d d ℝ} (hBu : IsUnit B.det) : A * T = (A * T * B⁻¹) * B := by
  rw [Matrix.mul_assoc, nonsing_inv_mul _ hBu, Matrix.mul_one]

/-- **Gradient descent commutes with an intertwining linear map.** -/
theorem gd_equivariant {E : Type*} [AddCommGroup E] [Module ℝ E] (Φ : E →ₗ[ℝ] E) (gX gY : E → E) (η : ℝ)
    (h : ∀ θ, Φ (gY θ) = gX (Φ θ)) (θ₀ : E) (t : ℕ) :
    Φ ((fun θ => θ - η • gY θ)^[t] θ₀) = (fun θ => θ - η • gX θ)^[t] (Φ θ₀) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, map_sub, map_smul, h]

/-! ### Non-vacuity -/

/-- A shear. -/
noncomputable def exT : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
/-- Its covariance `T Tᵀ` for white data. -/
noncomputable def exSY : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 1]
/-- A whitening map of `exSY`. -/
noncomputable def exWh : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 0, 1]

/-- **Content.** White data (`Σ_X = 1`, `B = 1`) sheared by `T` have covariance `T Tᵀ`, which `A` whitens; so the
hypotheses of `whiten_orth` hold for a map `T` that is not orthogonal (`T Tᵀ ≠ 1`). -/
theorem whiten_orth_content :
    exWh * exSY * exWhᵀ = 1 ∧ (1 : Matrix (Fin 2) (Fin 2) ℝ) * 1 * 1ᵀ = 1 ∧ exSY = exT * 1 * exTᵀ ∧
      IsUnit (1 : Matrix (Fin 2) (Fin 2) ℝ).det ∧ exT * exTᵀ ≠ 1 := by
  refine ⟨?_, by simp, ?_, by simp, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [exWh, exSY, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> simp [exT, exSY, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · intro h
    have := congrFun (congrFun h 0) 0
    simp [exT, Matrix.mul_apply, Fin.sum_univ_two] at this

/-- The hypothesis of `gd_equivariant` holds for the identity map and equal gradients. -/
theorem gd_equivariant_content {E : Type*} [AddCommGroup E] [Module ℝ E] (g : E → E) :
    ∀ θ, (LinearMap.id : E →ₗ[ℝ] E) (g θ) = g ((LinearMap.id : E →ₗ[ℝ] E) θ) := fun _ => rfl

end MaskThr
