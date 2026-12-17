import Mathlib

/-!
# Steps of the hardness of small-angle patches

* `cz_phase`: on eigenvalues `z_a, z_b ∈ {1, -1}` of `Z_a, Z_b`,
  `e^{iπ/4} e^{-iπz_a/4} e^{-iπz_b/4} e^{iπz_a z_b/4}` is `-1` if both are `-1` and `1` otherwise,
  which is the diagonal of `CZ`.
* `accumulate`: `K ≥ |φ|/σ`, `K > 0` give `|φ/K| ≤ σ` (Lemma 1).
* `layer_choice`, `layer_budget`: `L ≥ a^{1/(1-r)} b^{r/(1-r)}` gives `L^{1-r} ≥ a b^r`, and
  `L^{1-r} ≥ 8πP(4n)^r` with `L ≥ 8πP` gives `2P(πD^r + 2) ≤ L` for `D = 4nL` (Theorem 1).
* `thm2_values`: for `|z| ≥ 0.98` and `x² ≤ 1 - z²`, with `Φ = π/8`,
  `|cos(2Φ) z - sin(2Φ) x| ≥ 0.55` and `|-2 sin(2Φ) z - 2 cos(2Φ) x| ≥ 1.10` (Theorem 2).
* `thm2_box`: `0.55 - 0.02 ≥ 0.53` and `1.10 - 0.04 ≥ 1`, and `0.01/D ≤ D^{-r}/2` for `D ≥ 1`,
  `r ≤ 1`.
* `slot_count`: `(π/8)/(D^{-r}/2) = (π/4) D^r`.
-/

open Real

namespace SmallAngle

/-- The phase identity behind `CZ = e^{iπ/4} e^{-iπZ_a/4} e^{-iπZ_b/4} e^{iπZ_aZ_b/4}`. -/
theorem cz_phase {za zb : ℝ} (ha : za = 1 ∨ za = -1) (hb : zb = 1 ∨ zb = -1) :
    Complex.exp (Complex.I * (π / 4 * (1 - za - zb + za * zb))) =
      if za = -1 ∧ zb = -1 then -1 else 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
  rw [mul_comm, Complex.exp_pi_mul_I]

/-- Lemma 1: `K ≥ |φ|/σ` slots of angle `φ/K` each have `|φ/K| ≤ σ`. -/
theorem accumulate {φ σ : ℝ} {K : ℕ} (hσ : 0 < σ) (hK : 0 < K) (h : |φ| / σ ≤ K) :
    |φ / K| ≤ σ := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  rw [abs_div, abs_of_pos hK', div_le_iff₀ hK']
  rw [div_le_iff₀ hσ] at h
  linarith

/-- Theorem 1: `L ≥ a^{1/(1-r)} b^{r/(1-r)}` gives `L^{1-r} ≥ a b^r`. -/
theorem layer_choice {a b L r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : r < 1)
    (hL : a ^ (1 / (1 - r)) * b ^ (r / (1 - r)) ≤ L) : a * b ^ r ≤ L ^ (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  have h0 : 0 ≤ a ^ (1 / (1 - r)) * b ^ (r / (1 - r)) := by positivity
  calc a * b ^ r = (a ^ (1 / (1 - r)) * b ^ (r / (1 - r))) ^ (1 - r) := by
        rw [mul_rpow (by positivity) (by positivity), ← rpow_mul ha, ← rpow_mul hb]
        rw [show 1 / (1 - r) * (1 - r) = 1 by field_simp,
          show r / (1 - r) * (1 - r) = r by field_simp, rpow_one]
    _ ≤ L ^ (1 - r) := rpow_le_rpow h0 hL h1r.le

/-- Theorem 1: `L^{1-r} ≥ 8πP(4n)^r` and `L ≥ 8πP` give `2P(πD^r + 2) ≤ L` for `D = 4nL`. -/
theorem layer_budget {P n L r : ℝ} (hP : 0 ≤ P) (hn : 0 < n) (hL : 0 < L)
    (h1 : 8 * π * P * (4 * n) ^ r ≤ L ^ (1 - r)) (h2 : 8 * π * P ≤ L) :
    2 * P * (π * (4 * n * L) ^ r + 2) ≤ L := by
  have hD : (4 * n * L) ^ r = (4 * n) ^ r * L ^ r := mul_rpow (by positivity) hL.le
  have hLs : L = L ^ r * L ^ (1 - r) := by
    rw [← rpow_add hL]; simp
  have hLr : 0 < L ^ r := rpow_pos_of_pos hL r
  have hA : 2 * P * π * (4 * n * L) ^ r ≤ L / 4 := by
    rw [hD]
    have := mul_le_mul_of_nonneg_left h1 hLr.le
    nlinarith [hLs]
  have hB : 4 * P ≤ L / 2 := by nlinarith [pi_gt_three]
  nlinarith

/-- Theorem 2: the value and the slot derivative at the centre. -/
theorem thm2_values {z x : ℝ} (hz : 0.98 ≤ |z|) (hx : x ^ 2 ≤ 1 - z ^ 2) :
    0.55 ≤ |cos (2 * (π / 8)) * z - sin (2 * (π / 8)) * x| ∧
      1.10 ≤ |-2 * sin (2 * (π / 8)) * z - 2 * cos (2 * (π / 8)) * x| := by
  rw [show 2 * (π / 8) = π / 4 by ring, cos_pi_div_four, sin_pi_div_four]
  have hz2 : 0.98 ^ 2 ≤ z ^ 2 := by
    rw [← sq_abs z]; exact pow_le_pow_left₀ (by norm_num) hz 2
  have hxa : |x| ≤ 0.199 := by
    have : x ^ 2 ≤ 0.199 ^ 2 := by nlinarith
    have := sq_le_sq.mp this
    rwa [abs_of_pos (by norm_num : (0 : ℝ) < 0.199)] at this
  set s := √2 with hs
  have hs2 : s ^ 2 = 2 := sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := sqrt_nonneg 2
  have hsl : 1.41 ≤ s := by nlinarith
  have hzx : |z| - |x| ≤ |z - x| := abs_sub_abs_le_abs_sub z x
  have hzx' : |z| - |x| ≤ |z + x| := by
    have := abs_sub_abs_le_abs_sub z (-x); rwa [abs_neg, sub_neg_eq_add] at this
  constructor
  · rw [show s / 2 * z - s / 2 * x = s / 2 * (z - x) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ s / 2)]
    nlinarith
  · rw [show -2 * (s / 2) * z - 2 * (s / 2) * x = -(s * (z + x)) by ring, abs_neg, abs_mul,
      abs_of_nonneg hs0]
    nlinarith

/-- Theorem 2: on the box, `0.55 - 0.02 ≥ 0.53`, `1.10 - 0.04 ≥ 1`, and the box lies in `B_r`. -/
theorem thm2_box {D r : ℝ} (hD : 1 ≤ D) (hr : r ≤ 1) :
    (0.53 : ℝ) ≤ 0.55 - 0.02 ∧ (1 : ℝ) ≤ 1.10 - 0.04 ∧ 0.01 / D ≤ D ^ (-r) / 2 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hD0 : 0 < D := by linarith
  have h1 : D ^ (-1 : ℝ) ≤ D ^ (-r) := rpow_le_rpow_of_exponent_le hD (by linarith)
  rw [rpow_neg_one] at h1
  have : 0.01 / D ≤ D⁻¹ / 2 := by
    rw [div_le_div_iff₀ hD0 (by norm_num)]; rw [inv_mul_cancel₀ hD0.ne'] at *
    have := mul_inv_cancel₀ hD0.ne'; nlinarith
  linarith

/-- Theorem 2: the last rotation takes `(π/8)/(D^{-r}/2) = (π/4) D^r` slots. -/
theorem slot_count {D r : ℝ} (hD : 0 < D) : (π / 8) / (D ^ (-r) / 2) = π / 4 * D ^ r := by
  rw [rpow_neg hD.le]
  have : 0 < D ^ r := rpow_pos_of_pos hD r
  field_simp; ring

/-! ## Non-vacuity -/

/-- `cz_phase` gives `-1` on `z_a = z_b = -1`, so the phase is not constant. -/
theorem cz_phase_nontrivial : ∃ za zb : ℝ, (za = 1 ∨ za = -1) ∧ (zb = 1 ∨ zb = -1) ∧
    Complex.exp (Complex.I * (π / 4 * (1 - za - zb + za * zb))) = -1 :=
  ⟨-1, -1, Or.inr rfl, Or.inr rfl, by rw [cz_phase (Or.inr rfl) (Or.inr rfl)]; simp⟩

/-- `thm2_values` has instances: `z = 1`, `x = 0`. -/
theorem thm2_hyps_sat : (0.98 : ℝ) ≤ |(1 : ℝ)| ∧ (0 : ℝ) ^ 2 ≤ 1 - 1 ^ 2 := by norm_num

/-- `thm2_values` needs `|z| ≥ 0.98`: `z = x = 1/√2` satisfies `x² ≤ 1 - z²` and gives value 0. -/
theorem thm2_needs_z : cos (π / 4) * (√2 / 2) - sin (π / 4) * (√2 / 2) = 0 := by
  rw [cos_pi_div_four, sin_pi_div_four]; ring

end SmallAngle
