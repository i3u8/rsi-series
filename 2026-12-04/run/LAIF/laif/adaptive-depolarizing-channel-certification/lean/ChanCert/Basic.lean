import Mathlib

/-!
# Scalar steps of the lower bounds for certifying the completely depolarizing channel

Throughout `d = q⁴` (so `√d = q²` and `d^{1/4} = q`), `δ = 10⁻⁵`, `B = δ q⁶/ε²` and `A = q⁷/ε`, with
`q ≥ 10` (that is `d ≥ 10⁴`) and `0 < ε ≤ 1/10`.

* `instance_far`, `choi_pos`, `PU_bound`: the alternatives are channels at diamond distance at least `ε`, and
  the good event has `P(Uᶜ) ≤ 5 e^{-1.13 d}`.
* `lemma2_ratio`, `cond3`, `lemma3_exps`, `eta_small`: the numbers of Lemmas 2 and 3.
* `lemma4_size`, `lemma4_const`: the numbers of Lemma 4.
* `lemma5_identities`, `lemma5_contraction`, `xi_rec`, `xi_final`: the bootstrap of Lemma 5.
* `thm2_tv`: the final total variation bound `0.109` of Theorem 2.
* `haar_fourth`, `thm1_count`: Theorem 1.
* `tail_union`, `tail_moment`, `log_d_ge`, `thm3_count`: Theorem 3.
* `exp_quad`, `thm4_count`: Theorem 4.
-/

open Real Finset

namespace ChanCert

lemma exp_ge_d9 (n : ℕ) : (2.7182818283 : ℝ) ^ n ≤ exp n := by
  rw [show (n : ℝ) = n * 1 by ring, exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le n

lemma exp_neg_le_inv {x : ℝ} {n : ℕ} (hx : (n : ℝ) ≤ x) : exp (-x) ≤ 1 / 2.7182818283 ^ n := by
  rw [exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  exact (exp_ge_d9 n).trans (exp_le_exp.2 hx)

/-! ## Instance -/

/-- `‖G‖₁ ≥ ‖G‖_F²/‖G‖_op ≥ d/10`, and the alternative is `ε`-far: if `|gₖ| ≤ 5` and `∑ gₖ² ≥ d/2`, then
`ε ≤ 10 ε ∑ |gₖ|/d`. -/
theorem instance_far {ι : Type*} (s : Finset ι) (g : ι → ℝ) {d ε : ℝ} (hd : 0 < d) (hε : 0 ≤ ε)
    (hg : ∀ k ∈ s, |g k| ≤ 5) (hF : d / 2 ≤ ∑ k ∈ s, g k ^ 2) :
    d / 10 ≤ ∑ k ∈ s, |g k| ∧ ε ≤ 10 * ε * (∑ k ∈ s, |g k|) / d := by
  have h1 : ∑ k ∈ s, g k ^ 2 ≤ ∑ k ∈ s, 5 * |g k| := Finset.sum_le_sum (fun k hk => by
    have := hg k hk; rw [← sq_abs]; nlinarith [abs_nonneg (g k)])
  rw [← Finset.mul_sum] at h1
  have h2 : d / 10 ≤ ∑ k ∈ s, |g k| := by linarith
  refine ⟨h2, ?_⟩
  rw [le_div_iff₀ hd]; nlinarith

/-- The Choi matrix stays above `I/(2d)`: `1/d - ε₀ · 5/d ≥ 1/(2d)` for `ε₀ ≤ 1/10`. -/
theorem choi_pos {d ε0 : ℝ} (hd : 0 < d) (hε : ε0 ≤ 1 / 10) : 1 / (2 * d) ≤ 1 / d - ε0 * 5 / d := by
  rw [div_sub_div_same, div_le_div_iff₀ (by positivity) hd]; nlinarith

/-- `P(Uᶜ) ≤ 2e^{-1.13d} + 2e^{-d²/32} + e^{-(d²-1)/36} ≤ 5 e^{-1.13 d}` and
`√(5 e^{-1.13 d}) ≤ 3 e^{-0.56 d}` for `d ≥ 10⁴`. -/
theorem PU_bound {d : ℝ} (hd : 10000 ≤ d) :
    2 * exp (-(1.13 * d)) + 2 * exp (-(d ^ 2 / 32)) + exp (-((d ^ 2 - 1) / 36)) ≤ 5 * exp (-(1.13 * d)) ∧
      √(5 * exp (-(1.13 * d))) ≤ 3 * exp (-(0.56 * d)) := by
  constructor
  · have b2 : exp (-(d ^ 2 / 32)) ≤ exp (-(1.13 * d)) := exp_le_exp.2 (by nlinarith)
    have b3 : exp (-((d ^ 2 - 1) / 36)) ≤ exp (-(1.13 * d)) := exp_le_exp.2 (by nlinarith)
    linarith
  · rw [sqrt_le_left (by positivity), mul_pow, ← exp_nat_mul]
    have : exp (-(1.13 * d)) ≤ exp (((2:ℕ):ℝ) * -(0.56 * d)) := exp_le_exp.2 (by push_cast; linarith)
    nlinarith [exp_pos (-(1.13 * d))]

/-! ## Lemmas 2 and 3 -/

/-- `d² B/A² = δ`, so the Doob bound of Lemma 2 is a multiple of `δ`. -/
theorem lemma2_ratio {q ε : ℝ} (hq : 0 < q) (hε : 0 < ε) :
    (q ^ 4) ^ 2 * (1e-5 * q ^ 6 / ε ^ 2) / (q ^ 7 / ε) ^ 2 = 1e-5 := by
  (first | (field_simp; done) | (field_simp; ring))

/-- Lemma 3: `4 ε² (2B + 2A)/d² ≤ 1/2`. -/
theorem cond3 {q ε : ℝ} (hq : 10 ≤ q) (hε0 : 0 < ε) (hε : ε ≤ 1 / 10) :
    4 * ε ^ 2 * (2 * (1e-5 * q ^ 6 / ε ^ 2) + 2 * (q ^ 7 / ε)) / (q ^ 4) ^ 2 ≤ 1 / 2 := by
  have hq0 : 0 < q := by linarith
  have e : 4 * ε ^ 2 * (2 * (1e-5 * q ^ 6 / ε ^ 2) + 2 * (q ^ 7 / ε)) / (q ^ 4) ^ 2 =
      8e-5 / q ^ 2 + 8 * ε / q := by (first | (field_simp; done) | (field_simp; ring))
  rw [e]
  have h1 : 8e-5 / q ^ 2 ≤ 8e-5 / 100 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); nlinarith
  have h2 : 8 * ε / q ≤ 8 * (1 / 10) / 10 := by
    rw [div_le_div_iff₀ hq0 (by norm_num)]; nlinarith
  linarith

/-- Lemma 3: `8 ε² (2A)²/d³ = 32 √d`, `4 ε² (B + 1)/d ≤ 4.2 δ √d` and `ε² B/d = δ √d`. -/
theorem lemma3_exps {q ε : ℝ} (hq : 10 ≤ q) (hε0 : 0 < ε) (hε : ε ≤ 1 / 10) :
    8 * ε ^ 2 * (2 * (q ^ 7 / ε)) ^ 2 / (q ^ 4) ^ 3 = 32 * q ^ 2 ∧
      4 * ε ^ 2 * (1e-5 * q ^ 6 / ε ^ 2 + 1) / q ^ 4 ≤ 4.2e-5 * q ^ 2 ∧
      ε ^ 2 * (1e-5 * q ^ 6 / ε ^ 2) / q ^ 4 = 1e-5 * q ^ 2 := by
  have hq0 : 0 < q := by linarith
  refine ⟨by (first | (field_simp; done) | (field_simp; ring)), ?_, by (first | (field_simp; done) | (field_simp; ring))⟩
  have e : 4 * ε ^ 2 * (1e-5 * q ^ 6 / ε ^ 2 + 1) / q ^ 4 = 4e-5 * q ^ 2 + 4 * ε ^ 2 / q ^ 4 := by
    (first | (field_simp; done) | (field_simp; ring))
  rw [e]
  have hq6 : 1000000 ≤ q ^ 6 := by
    have := pow_le_pow_left₀ (by norm_num) hq 6; norm_num at this; linarith
  have : 4 * ε ^ 2 / q ^ 4 ≤ 0.2e-5 * q ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : q ^ 2 * q ^ 4 = q ^ 6 := by ring
    nlinarith
  linarith

/-- Lemma 3: `|η| ≤ 6 e^{-0.56 d + 8.1 √d} ≤ 10⁻⁴`. -/
theorem eta_small {q : ℝ} (hq : 10 ≤ q) : 6 * exp (-(0.56 * q ^ 4) + 8.1 * q ^ 2) ≤ 1e-4 := by
  have hq2 : 100 ≤ q ^ 2 := by nlinarith
  have : -(0.56 * q ^ 4) + 8.1 * q ^ 2 ≤ -(13 : ℕ) := by
    have : q ^ 4 = q ^ 2 * q ^ 2 := by ring
    push_cast; nlinarith
  have h := exp_le_exp.2 this
  have h13 : exp (-((13 : ℕ) : ℝ)) ≤ 1 / 2.7182818283 ^ 13 := exp_neg_le_inv le_rfl
  have : 6 * (1 / (2.7182818283 : ℝ) ^ 13) ≤ 1e-4 := by norm_num
  linarith

/-! ## Lemma 4 -/

/-- Lemma 4: if `D ≤ ln(4 + d^{1/4}) + 1`, then `100 (D + 2) ≤ A/d = d^{3/4}/ε`. -/
theorem lemma4_size {q ε D : ℝ} (hq : 10 ≤ q) (hε0 : 0 < ε) (hε : ε ≤ 1 / 10)
    (hD : D ≤ log (4 + q) + 1) : 100 * (D + 2) ≤ q ^ 7 / ε / q ^ 4 := by
  have hq0 : 0 < q := by linarith
  have hlog : log (4 + q) ≤ 4 + q - 1 := log_le_sub_one_of_pos (by linarith)
  have e : q ^ 7 / ε / q ^ 4 = q ^ 3 / ε := by (first | (field_simp; done) | (field_simp; ring))
  rw [e, le_div_iff₀ hε0]
  have hq3 : 1000 ≤ q ^ 3 := by have := pow_le_pow_left₀ (by norm_num) hq 3; norm_num at this; linarith
  have hq2 : 100 ≤ q ^ 2 := by nlinarith
  have hq3q : 10 * (q + 6) ≤ q ^ 3 := by
    have := mul_le_mul_of_nonneg_left hq2 hq0.le
    nlinarith
  by_cases h : D + 2 ≤ 0
  · nlinarith
  · push Not at h
    have h1 : 100 * (D + 2) * ε ≤ 100 * (D + 2) * (1 / 10) :=
      mul_le_mul_of_nonneg_left hε (by linarith)
    nlinarith

/-- Lemma 4: `10.2 + 5 e^{-0.28 d + 8.2 √d} ≤ 11`. -/
theorem lemma4_const {q : ℝ} (hq : 10 ≤ q) : 10.2 + 5 * exp (-(0.28 * q ^ 4) + 8.2 * q ^ 2) ≤ 11 := by
  have hq2 : 100 ≤ q ^ 2 := by nlinarith
  have : -(0.28 * q ^ 4) + 8.2 * q ^ 2 ≤ -(2 : ℕ) := by
    have : q ^ 4 = q ^ 2 * q ^ 2 := by ring
    push_cast; nlinarith
  have h := exp_le_exp.2 this
  have h2 : exp (-((2 : ℕ) : ℝ)) ≤ 1 / 2.7182818283 ^ 2 := exp_neg_le_inv le_rfl
  have : 5 * (1 / (2.7182818283 : ℝ) ^ 2) ≤ 0.8 := by norm_num
  linarith

/-! ## Lemma 5 -/

/-- Lemma 5: `3.1 · 11 ε √d B/A = 34.1 δ d^{1/4}` and
`(2 ε²/d²)(1.01 A + 3.1 √d B) = (2.02 ε d^{-1/4} + 6.2 δ) A`-scale, that is `2.02 ε/q + 6.2 δ` per unit. -/
theorem lemma5_identities {q ε : ℝ} (hq : 0 < q) (hε : 0 < ε) :
    3.1 * 11 * ε * q ^ 2 * (1e-5 * q ^ 6 / ε ^ 2) / (q ^ 7 / ε) = 34.1e-5 * q ∧
      2 * ε ^ 2 / (q ^ 4) ^ 2 * (1.01 * (q ^ 7 / ε) + 3.1 * q ^ 2 * (1e-5 * q ^ 6 / ε ^ 2)) =
        2.02 * ε / q + 6.2e-5 := by
  constructor <;> ((first | (field_simp; done) | (field_simp; ring)))

/-- Lemma 5: `2.02 ε/q + 6.2 δ ≤ 1/e`. -/
theorem lemma5_contraction {q ε : ℝ} (hq : 10 ≤ q) (hε0 : 0 < ε) (hε : ε ≤ 1 / 10) :
    2.02 * ε / q + 6.2e-5 ≤ exp (-1) := by
  have hq0 : 0 < q := by linarith
  have h1 : 2.02 * ε / q ≤ 0.0202 := by rw [div_le_iff₀ hq0]; nlinarith
  have he : (0.36 : ℝ) ≤ exp (-1) := by
    rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos 1)]; linarith [exp_one_lt_d9]
  linarith

/-- Lemma 5: the recursion `ξ_{a+1} ≤ 1.01 A + ξ_a/e` gives `ξ_a ≤ 1.6 A + e^{-a} ξ₀`. -/
theorem xi_rec (ξ : ℕ → ℝ) {A : ℝ} (hA : 0 ≤ A) (h : ∀ a, ξ (a + 1) ≤ 1.01 * A + exp (-1) * ξ a) :
    ∀ a : ℕ, ξ a ≤ 1.6 * A + exp (-(a : ℝ)) * ξ 0 := by
  have he : exp (-1) ≤ (0.368 : ℝ) := by
    rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos 1)]; linarith [exp_one_gt_d9]
  intro a
  induction a with
  | zero =>
    simp
    linarith
  | succ n ih =>
    have h1 := h n
    have h2 : exp (-1) * ξ n ≤ exp (-1) * (1.6 * A + exp (-(n : ℝ)) * ξ 0) :=
      mul_le_mul_of_nonneg_left ih (exp_pos _).le
    have h3 : exp (-1) * (1.6 * A) ≤ 0.368 * (1.6 * A) := mul_le_mul_of_nonneg_right he (by linarith)
    have e : exp (-1) * (exp (-(n : ℝ)) * ξ 0) = exp (-((n + 1 : ℕ) : ℝ)) * ξ 0 := by
      rw [← mul_assoc, ← exp_add]; push_cast; ring_nf
    nlinarith

/-- Lemma 5: with `D ≥ ln(4 + q)` and `ξ₀ ≤ (2.2 + 35 δ q) A`, `1.6 A + e^{-D} ξ₀ ≤ 3A`. -/
theorem xi_final {q A D : ℝ} (hq : 10 ≤ q) (hA : 0 ≤ A) (hD : log (4 + q) ≤ D) :
    1.6 * A + exp (-D) * ((2.2 + 35e-5 * q) * A) ≤ 3 * A := by
  have hq0 : 0 < 4 + q := by linarith
  have he : exp (-D) ≤ 1 / (4 + q) := by
    rw [exp_neg, ← one_div]
    apply one_div_le_one_div_of_le hq0
    calc 4 + q = exp (log (4 + q)) := (exp_log hq0).symm
      _ ≤ exp D := exp_le_exp.2 hD
  have hr : (2.2 + 35e-5 * q) / (4 + q) ≤ 1.4 := by
    rw [div_le_iff₀ hq0]; nlinarith
  have : exp (-D) * ((2.2 + 35e-5 * q) * A) ≤ 1 / (4 + q) * ((2.2 + 35e-5 * q) * A) :=
    mul_le_mul_of_nonneg_right he (by positivity)
  have e : 1 / (4 + q) * ((2.2 + 35e-5 * q) * A) = (2.2 + 35e-5 * q) / (4 + q) * A := by ring
  nlinarith

/-! ## Theorem 2 -/

/-- Theorem 2: `9 ε⁴ A² · 2B/d⁵ = 18 δ`, `e^{18δ} - 1 ≤ 19 δ`, and with `s = 0.0724` and `|η| ≤ 10⁻⁴`,
`s + |η| + 16 δ + 19 δ/s² ≤ 0.109`. -/
theorem thm2_tv {q ε η : ℝ} (hq : 0 < q) (hε : 0 < ε) (hη : η ≤ 1e-4) :
    9 * ε ^ 4 * (q ^ 7 / ε) ^ 2 * (2 * (1e-5 * q ^ 6 / ε ^ 2)) / (q ^ 4) ^ 5 = 18e-5 ∧
      exp (18e-5) - 1 ≤ 19e-5 ∧ 0.0724 + η + 16e-5 + 19e-5 / 0.0724 ^ 2 ≤ 0.109 := by
  refine ⟨by (first | (field_simp; done) | (field_simp; ring)), ?_, by norm_num; linarith⟩
  -- `e^x ≤ 1/(1 - x)` for `x < 1`
  have h := add_one_le_exp (-(18e-5 : ℝ))
  have hpos : (0 : ℝ) < 1 - 18e-5 := by norm_num
  have : exp (18e-5 : ℝ) ≤ 1 / (1 - 18e-5) := by
    rw [le_div_iff₀ hpos]
    have e1 : exp (18e-5 : ℝ) * exp (-(18e-5)) = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos (18e-5 : ℝ)]
  have : (1 : ℝ) / (1 - 18e-5) - 1 ≤ 19e-5 := by norm_num
  linarith

/-! ## Theorem 1 -/

/-- The Haar fourth moment: `(tr ρ² + 1)/(m(m + 1)) ≤ 2/m²` when `tr ρ² ≤ 1`. -/
theorem haar_fourth {m p : ℝ} (hm : 0 < m) (hp0 : 0 ≤ p) (hp : p ≤ 1) :
    (p + 1) / (m * (m + 1)) ≤ 2 / m ^ 2 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

/-- Theorem 1: `n ≤ 0.05 m² B` gives `2 · 0.109 + 2n/(m² B) < 1/3`, and `0.05 m² B` with `ε₀ = 10 ε` is
`5·10⁻⁹ m² d^{3/2}/ε²`. -/
theorem thm1_count {m B n q ε : ℝ} (hm : 0 < m) (hB : 0 < B) (hn : n ≤ 0.05 * m ^ 2 * B) (hε : 0 < ε) :
    2 * 0.109 + 2 * n / (m ^ 2 * B) < 1 / 3 ∧
      0.05 * m ^ 2 * (1e-5 * q ^ 6 / (10 * ε) ^ 2) = 5e-9 * m ^ 2 * q ^ 6 / ε ^ 2 := by
  refine ⟨?_, by (first | (field_simp; done) | (field_simp; ring))⟩
  have : 2 * n / (m ^ 2 * B) ≤ 0.1 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith

/-! ## Theorem 3 -/

/-- Union of the two tails: for `0 ≤ x ≤ m`, `e^{-(x/4 - ln 2)} + e^{-0.193 m} ≤ 3 e^{-0.193 x}`. -/
theorem tail_union {x m : ℝ} (hx : 0 ≤ x) (hxm : x ≤ m) :
    exp (-(x / 4 - log 2)) + exp (-(0.193 * m)) ≤ 3 * exp (-(0.193 * x)) := by
  have h1 : exp (-(x / 4 - log 2)) = 2 * exp (-(x / 4)) := by
    rw [show -(x / 4 - log 2) = log 2 + -(x / 4) by ring, exp_add, exp_log (by norm_num)]
  have h2 : exp (-(x / 4)) ≤ exp (-(0.193 * x)) := exp_le_exp.2 (by linarith)
  have h3 : exp (-(0.193 * m)) ≤ exp (-(0.193 * x)) := exp_le_exp.2 (by linarith)
  linarith

/-- The Cauchy-Schwarz step: `√(24/m⁴ · 3 e^{-0.193 x}) ≤ 9 e^{-x/11}/m²` for `x ≥ 0`. -/
theorem tail_moment {x m : ℝ} (hx : 0 ≤ x) (hm : 0 < m) :
    √(24 / m ^ 4 * (3 * exp (-(0.193 * x)))) ≤ 9 * exp (-(x / 11)) / m ^ 2 := by
  rw [sqrt_le_left (by positivity)]
  have h : exp (-(0.193 * x)) ≤ exp (-(x / 11)) ^ 2 := by
    rw [← exp_nat_mul]; apply exp_le_exp.2; push_cast; linarith
  have e : (9 * exp (-(x / 11)) / m ^ 2) ^ 2 = 81 * exp (-(x / 11)) ^ 2 / m ^ 4 := by ring
  rw [e, mul_comm, ← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)]
  nlinarith

/-- `ln d ≥ 9.155` for `d = q⁴ ≥ 10⁴`. -/
theorem log_d_ge {q : ℝ} (hq : 10 ≤ q) : 9.155 ≤ log (q ^ 4) := by
  rw [le_log_iff_exp_le (by positivity)]
  have h02 : exp (0.2 : ℝ) < 1.222 := by
    by_contra h; push Not at h
    have := pow_le_pow_left₀ (by norm_num) h 5
    rw [← exp_nat_mul] at this; norm_num at this
    linarith [exp_one_lt_d9]
  have h9 : exp (9 : ℝ) ≤ 2.7182818286 ^ 9 := by
    rw [show (9:ℝ) = ((9:ℕ):ℝ) * 1 by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 9
  have : exp (9.155 : ℝ) ≤ exp 9 * exp 0.2 := by rw [← exp_add]; exact exp_le_exp.2 (by norm_num)
  have hq4 : 10000 ≤ q ^ 4 := by have := pow_le_pow_left₀ (by norm_num) hq 4; norm_num at this; linarith
  have : exp 9 * exp (0.2 : ℝ) ≤ 2.7182818286 ^ 9 * 1.222 :=
    mul_le_mul h9 h02.le (exp_pos _).le (by positivity)
  have : (2.7182818286 : ℝ) ^ 9 * 1.222 ≤ 10000 := by norm_num
  linarith

/-- Theorem 3: `2/(m² B) + (11 ln d + 9)/(2 m² B) ≤ 6.21 ln d/(m² B)` for `ln d ≥ 9.155`, and
`n ≤ 0.015 m² B/ln d` gives `2 · 0.109 + 6.21 n ln d/(m² B) < 1/3`. -/
theorem thm3_count {L mB n : ℝ} (hL : 9.155 ≤ L) (hmB : 0 < mB) (hn : n ≤ 0.015 * mB / L) :
    2 / mB + (11 * L + 9) / (2 * mB) ≤ 6.21 * L / mB ∧ 2 * 0.109 + 6.21 * n * L / mB < 1 / 3 := by
  have hL0 : 0 < L := by linarith
  constructor
  · rw [div_add_div _ _ hmB.ne' (by positivity), div_le_div_iff₀ (by positivity) hmB]
    nlinarith [mul_le_mul_of_nonneg_right hL (sq_nonneg mB)]
  · have : n * L ≤ 0.015 * mB := by rw [le_div_iff₀ hL0] at hn; linarith
    have : 6.21 * n * L / mB ≤ 0.09315 := by rw [div_le_iff₀ hmB]; nlinarith
    linarith

/-! ## Theorem 4 -/

/-- `e^x - 1 - x ≤ 0.51 x²` for `0 ≤ x ≤ 0.04`. -/
theorem exp_quad {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 0.04) : exp x - 1 - x ≤ 0.51 * x ^ 2 := by
  have hb := Real.exp_bound (x := x) (by rw [abs_of_nonneg h0]; linarith) (n := 3) (by norm_num)
  simp [Finset.sum_range_succ, Nat.factorial] at hb
  rw [abs_of_nonneg h0] at hb
  have := (abs_le.1 hb).2
  nlinarith [pow_two_nonneg x, mul_nonneg (pow_two_nonneg x) h0]

/-- Theorem 4: `2 (0.51 · 25)² ≤ 330`; for `n ≤ 10⁻⁵ d^{3/2}/(ε₀² t)` and `ε₀ t d^{3/4} ≤ 0.7`,
`√(165 ε₀⁴ t³ n) ≤ 0.029` and `0.109 + 0.029 < 1/3`; and `x = 5 ε₀ t ≤ 3.5·10⁻³`. -/
theorem thm4_count {q e0 t n : ℝ} (hq : 10 ≤ q) (he0 : 0 < e0) (ht : 0 < t)
    (hn : n ≤ 1e-5 * q ^ 6 / (e0 ^ 2 * t)) (hsmall : e0 * t * q ^ 3 ≤ 0.7) :
    2 * (0.51 * 25) ^ 2 ≤ (330 : ℝ) ∧ √(165 * e0 ^ 4 * t ^ 3 * n) ≤ 0.029 ∧
      (0.109 : ℝ) + 0.029 < 1 / 3 ∧ 5 * e0 * t ≤ 3.5e-3 := by
  have hq3 : 1000 ≤ q ^ 3 := by have := pow_le_pow_left₀ (by norm_num) hq 3; norm_num at this; linarith
  refine ⟨by norm_num, ?_, by norm_num, ?_⟩
  · rw [sqrt_le_left (by norm_num)]
    have h1 : n * (e0 ^ 2 * t) ≤ 1e-5 * q ^ 6 := by rw [le_div_iff₀ (by positivity)] at hn; linarith
    have hx : 0 ≤ e0 * t * q ^ 3 := by positivity
    have h2 : (e0 * t * q ^ 3) ^ 2 ≤ 0.49 := by nlinarith
    have e : 165 * e0 ^ 4 * t ^ 3 * n = 165 * (e0 ^ 2 * t ^ 2) * (n * (e0 ^ 2 * t)) := by ring
    rw [e]
    have h3 : 165 * (e0 ^ 2 * t ^ 2) * (n * (e0 ^ 2 * t)) ≤ 165 * (e0 ^ 2 * t ^ 2) * (1e-5 * q ^ 6) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have e2 : 165 * (e0 ^ 2 * t ^ 2) * (1e-5 * q ^ 6) = 165e-5 * (e0 * t * q ^ 3) ^ 2 := by ring
    nlinarith
  · have : e0 * t * 1000 ≤ 0.7 := le_trans (mul_le_mul_of_nonneg_left hq3 (by positivity)) hsmall
    linarith

/-! ## Non-vacuity -/

/-- The parameter range is nonempty: `q = 10`, `ε = 1/10` satisfy the hypotheses of `cond3`, and
`instance_far` has an instance `g = (1, -1)` with `d = 2`. -/
theorem params_sat : (10 : ℝ) ≤ 10 ∧ (0 : ℝ) < 1 / 10 ∧ (1 / 10 : ℝ) ≤ 1 / 10 ∧
    ∃ g : Fin 2 → ℝ, (∀ k, |g k| ≤ 5) ∧ (2 : ℝ) / 2 ≤ ∑ k, g k ^ 2 :=
  ⟨le_rfl, by norm_num, le_rfl, ![1, -1], by intro k; fin_cases k <;> norm_num, by simp⟩

/-- The hypotheses of `thm4_count` hold, for `q = 10`, `ε₀ = 7·10⁻⁴`, `t = 1` and `n` at the threshold. -/
theorem thm4_hyps_sat : ∃ q e0 t n : ℝ, 10 ≤ q ∧ 0 < e0 ∧ 0 < t ∧
    n ≤ 1e-5 * q ^ 6 / (e0 ^ 2 * t) ∧ e0 * t * q ^ 3 ≤ 0.7 :=
  ⟨10, 7e-4, 1, 1e-5 * 10 ^ 6 / ((7e-4) ^ 2 * 1), le_rfl, by norm_num, by norm_num,
    le_rfl, by norm_num⟩

/-- `instance_far` has content: without `∑ g² ≥ d/2` the one-norm can be `0` (`g = 0`). -/
theorem instance_can_fail : ¬ ((2 : ℝ) / 10 ≤ ∑ k : Fin 2, |(0 : ℝ)|) := by simp

end ChanCert
