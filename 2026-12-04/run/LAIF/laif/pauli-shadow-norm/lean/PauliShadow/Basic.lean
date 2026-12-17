import Mathlib

/-!
# One-qubit core of the shadow-norm bound for random Pauli measurements

In the orthonormal basis `{I, X, Y, Z}/√2` an operator on one qubit has coordinates `(a, u)` with
`a ∈ ℝ` and `u ∈ ℝ³` (complex coordinates split into real and imaginary parts, and the form below is
real symmetric). A state with Bloch vector `r` gives outcome `s ∈ {±1}` in basis `b` with probability
`(1 + s r_b)/2`, and the estimator has coordinates `(1, 3 s e_b)/√2`.

* `form_eq`: the second moment `(1/3) ∑_b ∑_s (1 + s r_b)/4 · (a + 3 s u_b)²` equals
  `a²/2 + a ⟨r, u⟩ + (3/2)|u|²`, the closed form of `L₁(σ)`.
* `form_le`: for `|r| ≤ 1` this is at most `(1 + 1/√2)(a² + |u|²)`.
* `form_tight`: equality for `r = e_z` and `(a, u) = (1, 0, 0, 1 + √2)`.
* `exponent_bound`, `product_exponent`: `1 + 1/√2 ≤ 2^{0.7716}` and `3/2 ≤ 2^{0.585}`.
-/

open Real Finset

namespace PauliShadow

/-- The quadratic form of the one-qubit second-moment operator. -/
noncomputable def secondMoment (r u : Fin 3 → ℝ) (a : ℝ) : ℝ :=
  (1 / 3) * ∑ b, ((1 + r b) / 4 * (a + 3 * u b) ^ 2 + (1 - r b) / 4 * (a - 3 * u b) ^ 2)

/-- Closed form: `a²/2 + a ⟨r, u⟩ + (3/2) |u|²`. -/
theorem form_eq (r u : Fin 3 → ℝ) (a : ℝ) :
    secondMoment r u a = a ^ 2 / 2 + a * ∑ b, r b * u b + 3 / 2 * ∑ b, u b ^ 2 := by
  unfold secondMoment
  simp only [Fin.sum_univ_three]
  ring

/-- For `|r| ≤ 1` the form is at most `(1 + 1/√2)(a² + |u|²)`. -/
theorem form_le (r u : Fin 3 → ℝ) (a : ℝ) (hr : ∑ b, r b ^ 2 ≤ 1) :
    secondMoment r u a ≤ (1 + 1 / √2) * (a ^ 2 + ∑ b, u b ^ 2) := by
  rw [form_eq]
  set n := √(∑ b, u b ^ 2) with hn
  have hn2 : n ^ 2 = ∑ b, u b ^ 2 := sq_sqrt (Finset.sum_nonneg (fun b _ => sq_nonneg _))
  have hn0 : 0 ≤ n := sqrt_nonneg _
  have hcs : (∑ b, r b * u b) ^ 2 ≤ ∑ b, u b ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ r u
    nlinarith [Finset.sum_nonneg (fun b (_ : b ∈ Finset.univ) => sq_nonneg (u b))]
  have hru : |a * ∑ b, r b * u b| ≤ |a| * n := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le_sqrt hcs) (abs_nonneg a)
  set k := 1 / √2 with hk
  have hk2 : k ^ 2 = 1 / 2 := by rw [hk, div_pow, sq_sqrt (by norm_num)]; norm_num
  have hk0 : 0 < k := by positivity
  rw [← hn2]
  have hsq : 0 ≤ ((1 / 2 + k) * |a| - n / 2) ^ 2 := sq_nonneg _
  have ha2 : |a| ^ 2 = a ^ 2 := sq_abs a
  have h1 : a * ∑ b, r b * u b ≤ |a| * n := le_trans (le_abs_self _) hru
  -- `(1/2 + k)·[(1/2 + k)a² - |a| n + (k - 1/2) n²] = ((1/2 + k)|a| - n/2)²`
  have key : 0 ≤ (1 / 2 + k) * a ^ 2 - |a| * n + (k - 1 / 2) * n ^ 2 := by
    have e : (1 / 2 + k) * ((1 / 2 + k) * a ^ 2 - |a| * n + (k - 1 / 2) * n ^ 2) =
        ((1 / 2 + k) * |a| - n / 2) ^ 2 := by
      have : (1 / 2 + k) * (k - 1 / 2) = 1 / 4 := by nlinarith
      nlinarith
    have hpos : 0 < 1 / 2 + k := by linarith
    by_contra h
    push Not at h
    have := mul_neg_of_pos_of_neg hpos h
    linarith
  nlinarith

/-- The bound is attained: `r = e_z`, `(a, u) = (1, 0, 0, 1 + √2)`. -/
theorem form_tight :
    secondMoment ![0, 0, 1] ![0, 0, 1 + √2] 1 =
      (1 + 1 / √2) * (1 ^ 2 + ∑ b, (![0, 0, 1 + √2] : Fin 3 → ℝ) b ^ 2) := by
  rw [form_eq]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hs : 0 < √2 := by positivity
  field_simp
  nlinarith [h2]

/-- `1 + 1/√2 ≤ 2^{0.7716}`, so `(1 + 1/√2)^N ≤ d^{0.7716}` with `d = 2^N`. -/
theorem exponent_bound : 1 + 1 / √2 ≤ (2 : ℝ) ^ (0.7716 : ℝ) := by
  have hs : (0.70710679 : ℝ) ≥ 1 / √2 := by
    rw [ge_iff_le, div_le_iff₀ (by positivity)]
    have : (1.41421356 : ℝ) ≤ √2 := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
    nlinarith
  have h197 : (1 + 1 / √2) ^ 197 ≤ (2 : ℝ) ^ 152 := by
    calc (1 + 1 / √2) ^ 197 ≤ (1.70710679 : ℝ) ^ 197 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 197
      _ ≤ 2 ^ 152 := by norm_num
  have hr : (1 + 1 / √2) ≤ (2 : ℝ) ^ ((152 : ℝ) / 197) := by
    have e : ((2 : ℝ) ^ ((152 : ℝ) / 197)) ^ (197 : ℕ) = 2 ^ 152 := by
      rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
    by_contra h
    push Not at h
    have := pow_lt_pow_left₀ h (by positivity) (show (197 : ℕ) ≠ 0 by norm_num)
    rw [e] at this
    linarith
  exact hr.trans (rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))

/-- `3/2 ≤ 2^{0.585}`, the exponent of product pure states. -/
theorem product_exponent : (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (0.585 : ℝ) := by
  have e : ((2 : ℝ) ^ (0.585 : ℝ)) ^ (200 : ℕ) = 2 ^ 117 := by
    rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
  by_contra h
  push Not at h
  have := pow_lt_pow_left₀ h (by positivity) (show (200 : ℕ) ≠ 0 by norm_num)
  rw [e] at this
  norm_num at this

/-- Non-vacuity: `form_le` fails for a Bloch vector outside the ball, `r = 2 e_z`, so the hypothesis
`|r| ≤ 1` is a real restriction. -/
theorem form_le_can_fail :
    ¬ secondMoment ![0, 0, 2] ![0, 0, 1 + √2] 1 ≤
      (1 + 1 / √2) * (1 ^ 2 + ∑ b, (![0, 0, 1 + √2] : Fin 3 → ℝ) b ^ 2) := by
  rw [form_eq]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hs : 0 < √2 := by positivity
  intro h
  field_simp at h
  nlinarith [h2]

end PauliShadow
