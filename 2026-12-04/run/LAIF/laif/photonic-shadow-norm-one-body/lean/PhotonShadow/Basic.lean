import Mathlib

/-!
# Scalar steps of the photonic shadow norm of one-body observables

Write `c = (m + 1)/(m + 2)`, `a = ‖h₀‖₂²` and `b = ‖h₀‖²`.

* `counts_cs`: `(∑ s_i x_i)² ≤ (∑ s_i)(∑ s_i x_i²)` for counts `s_i ≥ 0`.
* `trace_cyclic`: `tr(A γ A) = tr(γ A²)`, the step `tr(h₀γh₀) = tr(γh₀²)` in `(∗)`.
* `rows_sum`, `upper_arith`, `lower_arith`: the factors in `(∗)` and in both bounds of Theorem 1.
* `ratio_le_n`, `ratio_le_two`: the ratio `n c(r + 2)/(c(r + 2) + n - 1)` of the bounds is at most
  `n`, and at most `2c(r + 2)` for `n ≥ 2`.
* `cor2`: `c(r + 2) ≤ m + 1` for `r ≤ m`.
* `occupation`: `m/(m - 1) ≤ 2` for `m ≥ 2`.
-/

open Finset

namespace PhotonShadow

/-- `(∑ s_i x_i)² ≤ (∑ s_i)(∑ s_i x_i²)` for `s ≥ 0`. -/
theorem counts_cs {ι : Type*} (t : Finset ι) (s x : ι → ℝ) (hs : ∀ i ∈ t, 0 ≤ s i) :
    (∑ i ∈ t, s i * x i) ^ 2 ≤ (∑ i ∈ t, s i) * ∑ i ∈ t, s i * x i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq t (fun i => √(s i)) (fun i => √(s i) * x i)
  have e1 : ∀ i ∈ t, √(s i) * (√(s i) * x i) = s i * x i := fun i hi => by
    rw [← mul_assoc, Real.mul_self_sqrt (hs i hi)]
  have e2 : ∀ i ∈ t, √(s i) ^ 2 = s i := fun i hi => Real.sq_sqrt (hs i hi)
  have e3 : ∀ i ∈ t, (√(s i) * x i) ^ 2 = s i * x i ^ 2 := fun i hi => by
    rw [mul_pow, Real.sq_sqrt (hs i hi)]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3] at h
  exact h

/-- `tr(A γ A) = tr(γ A²)`. -/
theorem trace_cyclic {m : ℕ} (A γ : Matrix (Fin m) (Fin m) ℂ) :
    (A * γ * A).trace = (γ * (A * A)).trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm]

/-- Summing `(∗)` over the `m` rows: `m · X/(m(m + 1)(m + 2)) = X/((m + 1)(m + 2))`. -/
theorem rows_sum {m X : ℝ} (hm : 0 < m) :
    m * (X / (m * (m + 1) * (m + 2))) = X / ((m + 1) * (m + 2)) := by
  field_simp

/-- Upper bound: `n (m + 1)² (n a + 2 n b)/((m + 1)(m + 2)) = n² c (a + 2b)`. -/
theorem upper_arith {n m a b : ℝ} (hm : 0 < m) :
    n * (m + 1) ^ 2 * (n * a + 2 * (n * b)) / ((m + 1) * (m + 2)) =
      n ^ 2 * ((m + 1) / (m + 2)) * (a + 2 * b) := by
  first | (field_simp; done) | (field_simp; ring)

/-- Lower bound, first term: `(m + 1)² (n a + 2 n b)/((m + 1)(m + 2)) = n c (a + 2b)`. -/
theorem lower_arith {n m a b : ℝ} (hm : 0 < m) :
    (m + 1) ^ 2 * (n * a + 2 * (n * b)) / ((m + 1) * (m + 2)) =
      n * ((m + 1) / (m + 2)) * (a + 2 * b) := by
  first | (field_simp; done) | (field_simp; ring)

/-- The ratio of the bounds is at most `n`. -/
theorem ratio_le_n {n C : ℝ} (hn : 1 ≤ n) (hC : 0 < C) :
    n * C / (C + n - 1) ≤ n := by
  rw [div_le_iff₀ (by linarith)]; nlinarith

/-- For `n ≥ 2` the ratio is at most `2C`, with `C = c(r + 2)`. -/
theorem ratio_le_two {n C : ℝ} (hn : 2 ≤ n) (hC : 0 < C) :
    n * C / (C + n - 1) ≤ 2 * C := by
  rw [div_le_iff₀ (by linarith)]; nlinarith

/-- Corollary 2: `c (r + 2) ≤ m + 1` for `0 ≤ r ≤ m`. -/
theorem cor2 {m r : ℝ} (hm : 0 < m) (hr : r ≤ m) : (m + 1) / (m + 2) * (r + 2) ≤ m + 1 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith

/-- Occupation numbers: `‖h₀‖₂²/‖h₀‖² = m/(m - 1) ≤ 2` for `m ≥ 2`, with
`‖h₀‖ = ‖h₀‖₂² = 1 - 1/m`. -/
theorem occupation {m : ℝ} (hm : 2 ≤ m) : (1 - 1 / m) / (1 - 1 / m) ^ 2 = m / (m - 1) ∧
    m / (m - 1) ≤ 2 := by
  have h1 : m - 1 ≠ 0 := by linarith
  have h0 : m ≠ 0 := by linarith
  constructor
  · first | (field_simp; done) | (field_simp; ring)
  · rw [div_le_iff₀ (by linarith)]; linarith

/-- Hopping terms: `c (2 + 2) ≤ 4`, so `‖O₀‖²_P ≤ 4 ‖O₀‖²_∞`. -/
theorem hopping {m : ℝ} (hm : 0 < m) : (m + 1) / (m + 2) * (2 + 2) ≤ 4 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith

/-! ## Non-vacuity -/

/-- `counts_cs` can be strict: `s = (1, 1)`, `x = (1, -1)` gives `0 < 4`. -/
theorem counts_cs_strict :
    (∑ i : Fin 2, (1 : ℝ) * ![1, -1] i) ^ 2 < (∑ _i : Fin 2, (1 : ℝ)) * ∑ i : Fin 2, 1 * ![1, -1] i ^ 2 := by
  norm_num [Fin.sum_univ_two]

/-- `ratio_le_n` is attained at `n = 1`, where both bounds of Theorem 1 coincide. -/
theorem ratio_tight_one {C : ℝ} (hC : 0 < C) : 1 * C / (C + 1 - 1) = 1 := by
  rw [one_mul, add_sub_cancel_right, div_self hC.ne']

end PhotonShadow
