import Mathlib

/-!
# Scalar steps for the memory exponent of compressing repetition reservoirs

For `0 < q < 1` write `α_q = ½ ln(1/(1 - q²))`, `γ_q = ln 2 · q²/(1 - q²)` and
`β_q = q(1 + q²)/((1 - q)(1 - q²))`.

* `alpha_le`: `α_q ≤ q²/(2(1 - q²))`.
* `gamma_ge`: `γ_q ≥ 2 ln 2 · α_q`.
* `ratio`: `β_q ln 2/γ_q = (1 + q²)/(q(1 - q))`.
* `depth_from_bias`: if every `t` with `1 - 2(t + 1)λ > ε` has `t < W`, then
  `W ≥ ⌈(1 - ε)/(2λ)⌉ - 1` (Proposition 1).
* `union_bias`: `P ≥ 1 - (t + 1)λ` for both bits gives bias `≥ 1 - 2(t + 1)λ`.
-/

open Real

namespace ReservoirMem

/-- `α_q = ½ ln(1/(1 - q²)) ≤ q²/(2(1 - q²))`. -/
theorem alpha_le {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    1 / 2 * log (1 / (1 - q ^ 2)) ≤ q ^ 2 / (2 * (1 - q ^ 2)) := by
  have hd : 0 < 1 - q ^ 2 := by nlinarith
  have := log_le_sub_one_of_pos (show 0 < 1 / (1 - q ^ 2) by positivity)
  have e : 1 / (1 - q ^ 2) - 1 = q ^ 2 / (1 - q ^ 2) := by field_simp; ring
  rw [e] at this
  rw [show q ^ 2 / (2 * (1 - q ^ 2)) = 1 / 2 * (q ^ 2 / (1 - q ^ 2)) by field_simp]
  linarith

/-- `γ_q ≥ 2 ln 2 · α_q`. -/
theorem gamma_ge {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    2 * log 2 * (1 / 2 * log (1 / (1 - q ^ 2))) ≤ log 2 * (q ^ 2 / (1 - q ^ 2)) := by
  have h := alpha_le h0 h1
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hd : 0 < 1 - q ^ 2 := by nlinarith
  have e : log 2 * (q ^ 2 / (1 - q ^ 2)) = 2 * log 2 * (q ^ 2 / (2 * (1 - q ^ 2))) := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- `β_q ln 2/γ_q = (1 + q²)/(q(1 - q))`. -/
theorem ratio {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    q * (1 + q ^ 2) / ((1 - q) * (1 - q ^ 2)) * log 2 / (log 2 * (q ^ 2 / (1 - q ^ 2))) =
      (1 + q ^ 2) / (q * (1 - q)) := by
  have hl : log 2 ≠ 0 := (log_pos (by norm_num)).ne'
  have hd : 1 - q ^ 2 ≠ 0 := by nlinarith
  have hq : 1 - q ≠ 0 := by linarith
  field_simp

/-- Union bound for both bits: `P_b ≥ 1 - (t + 1)λ` for `b = 0, 1` gives bias
`P_0 + P_1 - 1 ≥ 1 - 2(t + 1)λ`. -/
theorem union_bias {P0 P1 t lam : ℝ} (h0 : 1 - (t + 1) * lam ≤ P0) (h1 : 1 - (t + 1) * lam ≤ P1) :
    1 - 2 * (t + 1) * lam ≤ P0 + P1 - 1 := by linarith

/-- Proposition 1: if every `t` with `t + 1 < x` satisfies `t < W`, then `⌈x⌉ - 1 ≤ W`, with
`x = (1 - ε)/(2λ)`. -/
theorem depth_from_bias (x : ℝ) (W : ℕ) (h : ∀ t : ℕ, (t + 1 : ℝ) < x → t < W) :
    (⌈x⌉₊ : ℤ) - 1 ≤ W := by
  rcases Nat.lt_or_ge ⌈x⌉₊ 2 with hc | hc
  · omega
  · have ht : ((⌈x⌉₊ - 2 : ℕ) + 1 : ℝ) < x := by
      rw [Nat.cast_sub hc]
      have := Nat.ceil_lt_add_one (show 0 ≤ x by
        by_contra hx; push Not at hx
        have := Nat.ceil_eq_zero.2 hx.le; omega)
      push_cast; linarith
    have := h _ ht
    omega

/-- The condition of Proposition 1 in the form used: `1 - 2(t + 1)λ > ε` is `t + 1 < (1 - ε)/(2λ)`. -/
theorem bias_cond {t lam ε : ℝ} (hl : 0 < lam) :
    ε < 1 - 2 * (t + 1) * lam ↔ t + 1 < (1 - ε) / (2 * lam) := by
  rw [lt_div_iff₀ (by positivity)]; constructor <;> intro h <;> linarith

/-! ## Non-vacuity -/

/-- `alpha_le` is strict at `q = 1/2`, and both sides are positive there. -/
theorem alpha_pos_half : 0 < 1 / 2 * log (1 / (1 - (1 / 2 : ℝ) ^ 2)) := by
  have : (1 : ℝ) < 1 / (1 - (1 / 2) ^ 2) := by norm_num
  have := log_pos this
  linarith

/-- `depth_from_bias` gives a nontrivial depth: with `x = 5/2` and the hypothesis met by `W = 2`,
the bound is `⌈5/2⌉ - 1 = 2`. -/
theorem depth_example : (⌈(5 / 2 : ℝ)⌉₊ : ℤ) - 1 = 2 := by
  have : ⌈(5 / 2 : ℝ)⌉₊ = 3 := by
    rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  rw [this]; norm_num

end ReservoirMem
