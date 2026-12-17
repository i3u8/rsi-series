import Mathlib

/-!
# Partial search: the exact value of the wall family

On the wall `u = w` the cost of the two-phase family is `√K π / 2 - J(θ)` with
`J(θ) = √K θ - arcsin σ - arcsin (k σ)`, `σ = sin θ / √(1 + (K - 1) cos² θ)` and `k = (K - 2) / 2`.

* `gsign_strictMonoOn`, `gsign_root`: with `x = cos² θ`, the sign of `J'` is the sign of
  `g(x) = (K - 1)² x ((1 - k²) + (K² / 4) x) - k² K`, which is strictly increasing on the range where
  the bracket is nonnegative and vanishes at `x* = (K - 2)² / (K (K - 1))`.
* `grk_identity`: at `tan θ* = √(3K - 4) / (K - 2)` (`K > 2`),
  `cos (arcsin σ + arcsin (k σ)) = (K - 2) / (2 (K - 1))`, so `arcsin σ + arcsin (k σ) = 2 α_K` with
  `cos 2α_K = (K - 2) / (2 (K - 1))` (`grk_identity_arccos`); `grk_identity_two` is the case `K = 2`,
  `θ* = π / 2`.
-/

open Real Set

namespace PartialSearch

/-- `g(x) = (K - 1)² x ((1 - k²) + (K² / 4) x) - k² K` with `k = (K - 2) / 2`. -/
noncomputable def gsign (K x : ℝ) : ℝ :=
  (K - 1) ^ 2 * x * ((1 - ((K - 2) / 2) ^ 2) + K ^ 2 / 4 * x) - ((K - 2) / 2) ^ 2 * K

/-- The admissible range: `x ≥ 0` with nonnegative bracket. -/
def gAdm (K : ℝ) : Set ℝ := {x | 0 ≤ x ∧ 0 ≤ (1 - ((K - 2) / 2) ^ 2) + K ^ 2 / 4 * x}

/-- `g` is strictly increasing on the admissible range (`K > 1`). -/
theorem gsign_strictMonoOn {K : ℝ} (hK : 1 < K) : StrictMonoOn (gsign K) (gAdm K) := by
  intro x1 hx1 x2 hx2 hlt
  obtain ⟨hx1, hB1⟩ := hx1
  have hK0 : 0 < K := by linarith
  have hKK : 0 < (K - 1) ^ 2 := by nlinarith
  have hd : 0 < x2 - x1 := sub_pos.2 hlt
  have hB2 : 0 < (1 - ((K - 2) / 2) ^ 2) + K ^ 2 / 4 * x2 := by nlinarith [sq_nonneg K]
  have key : gsign K x2 - gsign K x1 = (K - 1) ^ 2 * ((x2 - x1) *
      ((1 - ((K - 2) / 2) ^ 2) + K ^ 2 / 4 * x2) + x1 * (K ^ 2 / 4 * (x2 - x1))) := by
    unfold gsign; ring
  have : 0 < (x2 - x1) * ((1 - ((K - 2) / 2) ^ 2) + K ^ 2 / 4 * x2) +
      x1 * (K ^ 2 / 4 * (x2 - x1)) := by
    have := mul_pos hd hB2
    have := mul_nonneg hx1 (mul_nonneg (by positivity : (0 : ℝ) ≤ K ^ 2 / 4) hd.le)
    linarith
  have := mul_pos hKK this
  linarith

/-- The root `x* = (K - 2)² / (K (K - 1))` of `g` (`K > 1`). -/
theorem gsign_root {K : ℝ} (hK : 1 < K) : gsign K ((K - 2) ^ 2 / (K * (K - 1))) = 0 := by
  have hK0 : K ≠ 0 := by linarith
  have hK1 : K - 1 ≠ 0 := by linarith
  unfold gsign
  field_simp; ring

/-- The root is admissible: the bracket equals `K² / (4 (K - 1)) > 0` there. -/
theorem gsign_root_mem {K : ℝ} (hK : 1 < K) : (K - 2) ^ 2 / (K * (K - 1)) ∈ gAdm K := by
  have hK0 : 0 < K := by linarith
  have hK1 : 0 < K - 1 := by linarith
  refine ⟨by positivity, ?_⟩
  have : (1 - ((K - 2) / 2) ^ 2) + K ^ 2 / 4 * ((K - 2) ^ 2 / (K * (K - 1))) =
      K ^ 2 / (4 * (K - 1)) := by
    field_simp; ring
  rw [this]; positivity

/-- Sign of `g` (hence of `J'`): negative below `x*`, positive above, on the admissible range. -/
theorem gsign_sign {K x : ℝ} (hK : 1 < K) (hx : x ∈ gAdm K) :
    (x < (K - 2) ^ 2 / (K * (K - 1)) → gsign K x < 0) ∧
      ((K - 2) ^ 2 / (K * (K - 1)) < x → 0 < gsign K x) := by
  have hm := gsign_strictMonoOn hK
  have hr := gsign_root hK
  have hmem := gsign_root_mem hK
  exact ⟨fun h => hr ▸ hm hx hmem h, fun h => hr ▸ hm hmem hx h⟩

/-- `x* = cos² θ*` for `tan θ* = √(3K - 4) / (K - 2)`. -/
lemma cos_sq_of_tan {K θ : ℝ} (hK : 2 < K) (hθ0 : 0 < θ) (hθ1 : θ < π / 2)
    (htan : tan θ = √(3 * K - 4) / (K - 2)) : cos θ ^ 2 = (K - 2) ^ 2 / (K * (K - 1)) := by
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ1⟩
  have hK2 : 0 < K - 2 := by linarith
  have h34 : 0 ≤ 3 * K - 4 := by linarith
  rw [tan_eq_sin_div_cos, div_eq_div_iff hc.ne' hK2.ne'] at htan
  have hsq : sin θ ^ 2 * (K - 2) ^ 2 = (3 * K - 4) * cos θ ^ 2 := by
    have := congrArg (· ^ 2) htan
    simp only [mul_pow, sq_sqrt h34] at this
    exact this
  have hpyth := sin_sq_add_cos_sq θ
  rw [eq_div_iff (mul_pos (by linarith) (by linarith)).ne']
  linear_combination (-1) * hsq + (K - 2) ^ 2 * hpyth

/-- The exact identity at the optimum: for `K > 2` and `tan θ* = √(3K - 4) / (K - 2)`,
`cos (arcsin σ + arcsin (k σ)) = (K - 2) / (2 (K - 1))` with `σ = sin θ* / √(1 + (K - 1) cos² θ*)` and
`k = (K - 2) / 2`. -/
theorem grk_identity {K θ : ℝ} (hK : 2 < K) (hθ0 : 0 < θ) (hθ1 : θ < π / 2)
    (htan : tan θ = √(3 * K - 4) / (K - 2)) :
    cos (arcsin (sin θ / √(1 + (K - 1) * cos θ ^ 2)) +
        arcsin ((K - 2) / 2 * (sin θ / √(1 + (K - 1) * cos θ ^ 2)))) =
      (K - 2) / (2 * (K - 1)) := by
  have hx := cos_sq_of_tan hK hθ0 hθ1 htan
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])
  have hK0 : 0 < K := by linarith
  have hK1 : 0 < K - 1 := by linarith
  have hK2 : 0 < K - 2 := by linarith
  have hQ : 0 < K ^ 2 - 3 * K + 4 := by nlinarith [sq_nonneg (K - 3 / 2)]
  have hD : 0 < 1 + (K - 1) * cos θ ^ 2 := by positivity
  have hK0' := hK0.ne'
  have hK1' := hK1.ne'
  have hQ' := hQ.ne'
  set σ := sin θ / √(1 + (K - 1) * cos θ ^ 2) with hσdef
  have hσ0 : 0 ≤ σ := by positivity
  have hsD : σ ^ 2 * (1 + (K - 1) * cos θ ^ 2) = 1 - cos θ ^ 2 := by
    rw [hσdef, div_pow, sq_sqrt hD.le, div_mul_cancel₀ _ hD.ne', sin_sq]
  have hx' : cos θ ^ 2 * (K * (K - 1)) = (K - 2) ^ 2 := by
    rw [hx, div_mul_cancel₀ _ (mul_pos hK0 hK1).ne']
  have hσ2' : σ ^ 2 * ((K - 1) * (K ^ 2 - 3 * K + 4)) = 3 * K - 4 := by
    linear_combination (K - 1) * K * hsD - (σ ^ 2 * (K - 1) + 1) * hx'
  have hden : (K - 1) * (K ^ 2 - 3 * K + 4) ≠ 0 := (mul_pos hK1 hQ).ne'
  have hσ2 : σ ^ 2 = (3 * K - 4) / ((K - 1) * (K ^ 2 - 3 * K + 4)) := by
    rw [eq_div_iff hden]; exact hσ2'
  have h1 : 1 - σ ^ 2 = K * (K - 2) ^ 2 / ((K - 1) * (K ^ 2 - 3 * K + 4)) := by
    rw [eq_div_iff hden]; linear_combination (-1) * hσ2'
  have h2 : 1 - ((K - 2) / 2 * σ) ^ 2 = K ^ 3 / (4 * (K - 1) * (K ^ 2 - 3 * K + 4)) := by
    rw [eq_div_iff (by positivity)]; linear_combination (-(K - 2) ^ 2) * hσ2'
  have h1n : 0 ≤ 1 - σ ^ 2 := by rw [h1]; positivity
  have h2n : 0 ≤ 1 - ((K - 2) / 2 * σ) ^ 2 := by rw [h2]; positivity
  have hσ1 : σ ≤ 1 := by nlinarith
  have hkσ0 : 0 ≤ (K - 2) / 2 * σ := by positivity
  have hkσ1 : (K - 2) / 2 * σ ≤ 1 := by nlinarith
  rw [cos_add, cos_arcsin, cos_arcsin, sin_arcsin (by linarith) hσ1,
    sin_arcsin (by linarith) hkσ1, ← sqrt_mul h1n]
  have hprod : (1 - σ ^ 2) * (1 - ((K - 2) / 2 * σ) ^ 2) =
      (K ^ 2 * (K - 2) / (2 * (K - 1) * (K ^ 2 - 3 * K + 4))) ^ 2 := by
    rw [h1, h2, div_mul_div_comm, div_pow, div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [hprod, sqrt_sq (by positivity)]
  have hσσ : σ * ((K - 2) / 2 * σ) = (K - 2) / 2 * σ ^ 2 := by ring
  rw [hσσ, hσ2]
  rw [div_mul_div_comm, ← mul_assoc, div_sub_div_same,
    div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The same identity as an equality of angles: `arcsin σ + arcsin (k σ) = arccos ((K - 2) / (2 (K - 1)))`,
that is `2 α_K` with `cos 2α_K = (K - 2) / (2 (K - 1))`. -/
theorem grk_identity_arccos {K θ : ℝ} (hK : 2 < K) (hθ0 : 0 < θ) (hθ1 : θ < π / 2)
    (htan : tan θ = √(3 * K - 4) / (K - 2)) :
    arcsin (sin θ / √(1 + (K - 1) * cos θ ^ 2)) +
        arcsin ((K - 2) / 2 * (sin θ / √(1 + (K - 1) * cos θ ^ 2))) =
      arccos ((K - 2) / (2 * (K - 1))) := by
  rw [← grk_identity hK hθ0 hθ1 htan]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])
  have hK2 : 0 < K - 2 := by linarith
  have ha : 0 ≤ arcsin (sin θ / √(1 + (K - 1) * cos θ ^ 2)) := arcsin_nonneg.2 (by positivity)
  have hb : 0 ≤ arcsin ((K - 2) / 2 * (sin θ / √(1 + (K - 1) * cos θ ^ 2))) :=
    arcsin_nonneg.2 (by positivity)
  have hA := arcsin_le_pi_div_two (sin θ / √(1 + (K - 1) * cos θ ^ 2))
  have hB := arcsin_le_pi_div_two ((K - 2) / 2 * (sin θ / √(1 + (K - 1) * cos θ ^ 2)))
  rw [arccos_cos (by linarith) (by linarith)]

/-- The optimum is `x* = cos² θ*` and lies in the admissible range. -/
theorem grk_cos_sq_mem {K θ : ℝ} (hK : 2 < K) (hθ0 : 0 < θ) (hθ1 : θ < π / 2)
    (htan : tan θ = √(3 * K - 4) / (K - 2)) : gsign K (cos θ ^ 2) = 0 ∧ cos θ ^ 2 ∈ gAdm K := by
  rw [cos_sq_of_tan hK hθ0 hθ1 htan]
  exact ⟨gsign_root (by linarith), gsign_root_mem (by linarith)⟩

/-- The case `K = 2`: `θ* = π / 2`, `σ = 1`, `k = 0`, and both sides vanish. -/
theorem grk_identity_two :
    cos (arcsin (sin (π / 2) / √(1 + (2 - 1) * cos (π / 2) ^ 2)) +
        arcsin ((2 - 2) / 2 * (sin (π / 2) / √(1 + (2 - 1) * cos (π / 2) ^ 2)))) =
      ((2 : ℝ) - 2) / (2 * (2 - 1)) := by
  norm_num [sin_pi_div_two, cos_pi_div_two, arcsin_one]

/-- Non-vacuity: for every `K > 2` the angle `θ* = arctan (√(3K - 4) / (K - 2))` satisfies the
hypotheses of `grk_identity`; `K = 4` gives `tan θ* = √8 / 2`. -/
theorem grk_angle_exists {K : ℝ} (hK : 2 < K) :
    ∃ θ, 0 < θ ∧ θ < π / 2 ∧ tan θ = √(3 * K - 4) / (K - 2) := by
  have hpos : 0 < √(3 * K - 4) / (K - 2) := div_pos (sqrt_pos.2 (by linarith)) (by linarith)
  exact ⟨arctan _, arctan_pos.2 hpos, arctan_lt_pi_div_two _, tan_arctan _⟩

theorem grk_angle_four : ∃ θ, 0 < θ ∧ θ < π / 2 ∧ tan θ = √(3 * 4 - 4) / (4 - 2) :=
  grk_angle_exists (by norm_num)

/-- Content: at `K = 4` the right side of `grk_identity` is `1 / 3`, not a degenerate value. -/
theorem grk_identity_four_value : ((4 : ℝ) - 2) / (2 * (4 - 1)) = 1 / 3 := by norm_num

end PartialSearch
