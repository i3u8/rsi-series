import Mathlib

/-!
# Scalar steps of the perturbation bounds and learners for bosonic Gaussian channels

* `one_mode_symplectic`: for `2 × 2` matrices, `Ω - X Ω Xᵀ = (1 - det X) Ω`.
* `cosh_xi`, `one_plus_c`: with `ξ = 2 e^{-2r}`, `cosh 2r = 1/ξ + ξ/4`, and `1 + cosh 2r ≤ 2.25/ξ`
  for `ξ ≤ 1`.
* `amgm_energy`: `√((2E + 2.25 m)(2E + 2m + 1)) ≤ 2E + 3m` for `m ≥ 1`.
* `first_term_const`: `(1 + √3)/8 · 2 · 4 · 4 ≤ 11`.
* `xi_opt`, `xi_opt_bound`, `xi_large`: the choice of `ξ` in Theorem 1(b) and the constant `2.88`.
* `learner_b`: `δ_* = (0.26 ε)⁵/(Q′ m²(2E + 1)²)` gives `2.88 (m(2E + 1))^{2/5}(Q′ δ_*)^{1/5} ≤ 3ε/4`.
* `thm4_const`: `0.7 · 18 · 8 ≤ 101`.

The fifth roots of Theorem 1(b) are stated through fifth powers: `2.88 M^{2/5} B^{1/5} ≥ v` for `v ≥ 0`
is `v⁵ ≤ 2.88⁵ M² B`.
-/

open Real Matrix

namespace GaussChan

/-- The symplectic form on one mode. -/
def Ω : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- For one mode `Ω - X Ω Xᵀ = (1 - det X) Ω`, so `σ_min(Ω - X Ω Xᵀ) = |1 - det X|`. -/
theorem one_mode_symplectic (X : Matrix (Fin 2) (Fin 2) ℝ) :
    Ω - X * Ω * Xᵀ = (1 - X.det) • Ω := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Ω, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.transpose_apply] <;> ring

/-- With `ξ = 2 e^{-2r}`, `cosh 2r = 1/ξ + ξ/4`. -/
theorem cosh_xi (r : ℝ) : cosh (2 * r) = 1 / (2 * exp (-(2 * r))) + 2 * exp (-(2 * r)) / 4 := by
  rw [cosh_eq, exp_neg]
  field_simp
  ring

/-- `1 + 1/ξ + ξ/4 ≤ 2.25/ξ` for `0 < ξ ≤ 1`. -/
theorem one_plus_c {ξ : ℝ} (h0 : 0 < ξ) (h1 : ξ ≤ 1) : 1 + (1 / ξ + ξ / 4) ≤ 2.25 / ξ := by
  rw [show 1 + (1 / ξ + ξ / 4) = (ξ + 1 + ξ ^ 2 / 4) / ξ by field_simp; ring]
  apply div_le_div_of_nonneg_right _ h0.le
  nlinarith

/-- `√((2E + 2.25m)(2E + 2m + 1)) ≤ 2E + 3m` for `m ≥ 1` and `E ≥ 0`. -/
theorem amgm_energy {E m : ℝ} (hE : 0 ≤ E) (hm : 1 ≤ m) :
    √((2 * E + 2.25 * m) * (2 * E + 2 * m + 1)) ≤ 2 * E + 3 * m := by
  rw [sqrt_le_left (by positivity)]
  nlinarith [sq_nonneg ((2 * E + 2.25 * m) - (2 * E + 2 * m + 1))]

/-- The constant of the first term with `a = 2/ξ`: `(1 + √3)/8 · 2 · 4 · 4 ≤ 11`. -/
theorem first_term_const : (1 + √3) / 8 * 2 * 4 * 4 ≤ (11 : ℝ) := by
  have : √3 ≤ 1.75 := by rw [sqrt_le_left (by norm_num)]; norm_num
  linarith

/-- The optimal `ξ = s²` with `B = A s⁵/4`: `A √ξ + B/ξ² = (5/4) A s`. -/
theorem xi_opt {A s : ℝ} (hs : 0 < s) :
    A * √(s ^ 2) + A * s ^ 5 / 4 / (s ^ 2) ^ 2 = 5 / 4 * A * s := by
  rw [sqrt_sq hs.le]
  first | (field_simp; done) | (field_simp; ring)

/-- With `A = 2√M` and `B = A s⁵/4`, `((5/4) A s)⁵ ≤ 2.88⁵ M² B`, that is
`(5/4) A s ≤ 2.88 M^{2/5} B^{1/5}`. -/
theorem xi_opt_bound {M s : ℝ} (hM : 0 ≤ M) (hs : 0 ≤ s) :
    (5 / 4 * (2 * √M) * s) ^ 5 ≤ 2.88 ^ 5 * M ^ 2 * ((2 * √M) * s ^ 5 / 4) := by
  have hq : √M ^ 2 = M := sq_sqrt hM
  have e1 : (5 / 4 * (2 * √M) * s) ^ 5 = (5 / 2) ^ 5 * (√M ^ 2) ^ 2 * √M * s ^ 5 := by ring
  have e2 : 2.88 ^ 5 * M ^ 2 * ((2 * √M) * s ^ 5 / 4) = 2.88 ^ 5 / 2 * M ^ 2 * √M * s ^ 5 := by ring
  rw [e1, e2, hq]
  have : (0 : ℝ) ≤ M ^ 2 * √M * s ^ 5 := by positivity
  nlinarith

/-- If `4B > A = 2√M` with `M ≥ 1`, the bound exceeds one: `2.88⁵ M² B > 1`, so
`2.88 M^{2/5} B^{1/5} > 1 ≥ d_E`. -/
theorem xi_large {M B : ℝ} (hM : 1 ≤ M) (hB : 2 * √M < 4 * B) : 1 < 2.88 ^ 5 * M ^ 2 * B := by
  have hs : 1 ≤ √M := by rw [show (1:ℝ) = √1 by simp]; exact sqrt_le_sqrt hM
  have hB' : 1 / 2 < B := by linarith
  have hM2 : 1 ≤ M ^ 2 := by nlinarith
  nlinarith

/-- Theorem 2(b): `δ_* = (0.26 ε)⁵/(Q′ M²)` with `M = m(2E + 1)` gives
`2.88⁵ M² (Q′ δ_*) ≤ (3ε/4)⁵`, that is `2.88 M^{2/5}(Q′ δ_*)^{1/5} ≤ 3ε/4`. -/
theorem learner_b {ε Q M : ℝ} (hε : 0 ≤ ε) (hQ : 0 < Q) (hM : 0 < M) :
    2.88 ^ 5 * M ^ 2 * (Q * ((0.26 * ε) ^ 5 / (Q * M ^ 2))) ≤ (3 * ε / 4) ^ 5 := by
  have e : 2.88 ^ 5 * M ^ 2 * (Q * ((0.26 * ε) ^ 5 / (Q * M ^ 2))) = (2.88 * 0.26) ^ 5 * ε ^ 5 := by
    first | (field_simp; done) | (field_simp; ring)
  rw [e, div_pow, mul_pow]
  have : (0 : ℝ) ≤ ε ^ 5 := by positivity
  nlinarith

/-- Theorem 4: `0.7 · 18 · 8 ≤ 101`. -/
theorem thm4_const : (0.7 : ℝ) * 18 * 8 ≤ 101 := by norm_num

/-! ## Non-vacuity -/

/-- `one_mode_symplectic` has content: for the symplectic `X = 1` the left side vanishes, while for
`X = 2·1` the factor is `1 - det X = -3`. -/
theorem one_mode_examples : Ω - (1 : Matrix (Fin 2) (Fin 2) ℝ) * Ω * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = 0 ∧
    (1 - (!![2, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ).det) = -3 := by
  constructor
  · simp
  · rw [Matrix.det_fin_two_of]; norm_num

/-- The hypotheses of `xi_large` hold for `M = 1`, `B = 1`. -/
theorem xi_large_hyps_sat : ∃ M B : ℝ, 1 ≤ M ∧ 2 * √M < 4 * B :=
  ⟨1, 1, le_rfl, by simp; norm_num⟩

end GaussChan
