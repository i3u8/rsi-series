import Mathlib

/-!
# Browsing trap on general stage graphs: the reduced matrix of a coexistence point

At a coexistence point of two tree species with one browser group, the reduced (Schur complement) matrix of the
full Jacobian has entries `S i j = c i * (-1/s - L i * p j)`, with `c i = m_{C,i} C_i > 0`, free space `s`, mean
exposure `L i` of the escaping saplings of species `i`, and `p j` the change of the browse level with the canopy
of species `j`. Along the sapling equilibrium `p j = -q * β j` with `q > 0` and `β 2 - β 1 = s (f₂ b₂ - f₁ b₁)`.
-/

namespace BrowsingTrap

/-- The reduced matrix of a two-species coexistence point. -/
noncomputable def reduced (c L p : Fin 2 → ℝ) (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => c i * (-1 / s - L i * p j)

/-- Determinant of the reduced matrix. -/
theorem reduced_det (c L p : Fin 2 → ℝ) (s : ℝ) :
    (reduced c L p s).det = c 0 * c 1 * (-1 / s) * (L 0 - L 1) * (p 1 - p 0) := by
  rw [Matrix.det_fin_two]
  simp only [reduced]
  ring

/-- The determinant in terms of the browsable stock: with `p j = -q β j` and
`β 1 - β 0 = s (f₁ b₁ - f₀ b₀)`, `det S = -q c₀ c₁ (L₀ - L₁)(f₀ b₀ - f₁ b₁)`. -/
theorem reduced_det_stock (c L β fb : Fin 2 → ℝ) (s q : ℝ) (hs : s ≠ 0)
    (hβ : β 1 - β 0 = s * (fb 1 - fb 0)) :
    (reduced c L (fun j => -q * β j) s).det =
      -q * c 0 * c 1 * (L 0 - L 1) * (fb 0 - fb 1) := by
  rw [reduced_det]
  have : -q * β 1 - -q * β 0 = -q * (s * (fb 1 - fb 0)) := by rw [← hβ]; ring
  rw [this]
  field_simp
  ring

/-- Necessary condition for a stable coexistence point: a positive determinant of the reduced matrix forces
`(L₀ - L₁)(f₀ b₀ - f₁ b₁) < 0`, so the species whose escaping saplings are more exposed keeps less browsable
stock per unit of canopy. -/
theorem stable_needs (c L β fb : Fin 2 → ℝ) (s q : ℝ) (hs : s ≠ 0) (hq : 0 < q) (hc0 : 0 < c 0)
    (hc1 : 0 < c 1) (hβ : β 1 - β 0 = s * (fb 1 - fb 0))
    (hdet : 0 < (reduced c L (fun j => -q * β j) s).det) :
    (L 0 - L 1) * (fb 0 - fb 1) < 0 := by
  rw [reduced_det_stock c L β fb s q hs hβ] at hdet
  have hpos : 0 < q * c 0 * c 1 := by positivity
  nlinarith [hpos]

/-- Converse direction of the sign: the condition gives a positive determinant. -/
theorem det_pos_of (c L β fb : Fin 2 → ℝ) (s q : ℝ) (hs : s ≠ 0) (hq : 0 < q) (hc0 : 0 < c 0)
    (hc1 : 0 < c 1) (hβ : β 1 - β 0 = s * (fb 1 - fb 0)) (h : (L 0 - L 1) * (fb 0 - fb 1) < 0) :
    0 < (reduced c L (fun j => -q * β j) s).det := by
  rw [reduced_det_stock c L β fb s q hs hβ]
  have hpos : 0 < q * c 0 * c 1 := by positivity
  nlinarith [hpos]

/-- The composition shift: the free space cancels in the ratio of invasion numbers. -/
theorem shift_free_of_space (s Ri Rj Pi Pj : ℝ) (hs : 0 < s) (hRi : 0 < Ri) (hPi : 0 < Pi)
    (hRj : 0 < Rj) (hPj : 0 < Pj) :
    Real.log (s * Rj * Pj) - Real.log (s * Ri * Pi) = Real.log (Rj * Pj) - Real.log (Ri * Pi) := by
  rw [mul_assoc, mul_assoc, Real.log_mul hs.ne' (by positivity), Real.log_mul hs.ne' (by positivity)]
  ring

/-- Non-vacuity: the hypotheses of `stable_needs` hold for concrete values, and the determinant takes both
signs. -/
example : (reduced ![1, 1] ![2, 1] (fun j => -(1 : ℝ) * (![0, -1] : Fin 2 → ℝ) j) 1).det < 0 := by
  rw [reduced_det]; simp

example : ∃ (c L β fb : Fin 2 → ℝ) (s q : ℝ), s ≠ 0 ∧ 0 < q ∧ 0 < c 0 ∧ 0 < c 1 ∧
    β 1 - β 0 = s * (fb 1 - fb 0) ∧ 0 < (reduced c L (fun j => -q * β j) s).det := by
  refine ⟨![1, 1], ![2, 1], ![0, 1], ![0, 1], 1, 1, by norm_num, by norm_num, by simp, by simp,
    by simp, ?_⟩
  rw [reduced_det]; simp

end BrowsingTrap
