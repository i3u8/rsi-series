import Mathlib

/-!
# Scalar and counting steps of the closeness tester with learned buckets

Notation of the README of `t-copy-closeness-testing`: `d` is the dimension, `s = √t`, `μ` are the eigenvalues of the estimate `σ̂`, a bucket collects the eigenvalues in
`(λ/2, λ]`, and the last bucket the eigenvalues in `[0, λ_J]`.

* `bucket_card`, `bucket_sq`, `bucket_frob`: a bucket of level `λ` has at most `2 m/λ` elements
  (`m` its mass), and `r ‖σ̂_aa‖_F ≤ D_a^{3/2} λ ≤ 2 √D_a m` for `r ≤ D_a`.
* `last_bucket_frob`: the last bucket gives `D_J^{3/2} λ_J`.
* `pair_bound`, `pair_bound_final`: the purity inequality of Step 3 and its final form
  `√D_U · r · ‖P_U σ P_U‖_F ≤ (3 + √C) d²/s` when `e² s² ≤ C d`, `λ_J ≤ 1/s` and `s ≤ d`.
* `rank_frob`: `‖X‖_1² ≤ r ‖X‖_F²` for `r` singular values.
* `inner_le_purity`: `⟪ρ, σ⟫ ≤ ‖σ‖ (‖σ‖ + ‖ρ − σ‖)` (the step of Lemma A).
* `geo_mean_le_max`: the extra term of Lemma A is below the two others.
* `learning_error`, `learning_cost`: Step 1 (averaging `k ≥ d/√t` estimates, and its cost).
-/

open Real Finset

namespace CloseTest

variable {ι : Type*}

/-- A bucket of level `λ`: every eigenvalue lies in `(λ/2, λ]`. Then `|S| λ ≤ 2 Σ μ`. -/
theorem bucket_card (S : Finset ι) (μ : ι → ℝ) (lam : ℝ)
    (h : ∀ i ∈ S, lam / 2 < μ i ∧ μ i ≤ lam) :
    (S.card : ℝ) * lam ≤ 2 * ∑ i ∈ S, μ i := by
  have : ∑ i ∈ S, lam / 2 ≤ ∑ i ∈ S, μ i := sum_le_sum fun i hi => (h i hi).1.le
  rw [sum_const, nsmul_eq_mul] at this
  linarith

theorem bucket_sq (S : Finset ι) (μ : ι → ℝ) (lam : ℝ)
    (h : ∀ i ∈ S, 0 ≤ μ i ∧ μ i ≤ lam) :
    ∑ i ∈ S, μ i ^ 2 ≤ lam * ∑ i ∈ S, μ i := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have := h i hi
  nlinarith

/-- `r ‖σ̂_aa‖_F ≤ 2 √D_a m_a` for a bucket of level `λ` and `r ≤ D_a`. -/
theorem bucket_frob (S : Finset ι) (μ : ι → ℝ) (lam r : ℝ) (hl : 0 < lam)
    (h : ∀ i ∈ S, lam / 2 < μ i ∧ μ i ≤ lam) (hr0 : 0 ≤ r) (hr : r ≤ S.card) :
    r * √(∑ i ∈ S, μ i ^ 2) ≤ 2 * √(S.card : ℝ) * ∑ i ∈ S, μ i := by
  set D : ℝ := (S.card : ℝ)
  set m := ∑ i ∈ S, μ i
  have hpos : ∀ i ∈ S, 0 ≤ μ i ∧ μ i ≤ lam := fun i hi =>
    ⟨by linarith [(h i hi).1], (h i hi).2⟩
  have hc := bucket_card S μ lam h
  have hq := bucket_sq S μ lam hpos
  have hm : 0 ≤ m := sum_nonneg fun i hi => (hpos i hi).1
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hsq : 0 ≤ ∑ i ∈ S, μ i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  -- (r √q)² ≤ D² λ m ≤ 4 D m², since D λ ≤ 2 m
  have key : (r * √(∑ i ∈ S, μ i ^ 2)) ^ 2 ≤ (2 * √D * m) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, sq_sqrt hsq, sq_sqrt hD]
    have h1 : r ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hr0 hr 2
    have h2 : r ^ 2 * ∑ i ∈ S, μ i ^ 2 ≤ D ^ 2 * (lam * m) :=
      mul_le_mul h1 hq hsq (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left hc (mul_nonneg hD hm)]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp key

/-- The last bucket: eigenvalues in `[0, λ_J]` give `r ‖σ̂_JJ‖_F ≤ D_J √D_J λ_J`. -/
theorem last_bucket_frob (S : Finset ι) (μ : ι → ℝ) (lam r : ℝ) (hl : 0 ≤ lam)
    (h : ∀ i ∈ S, 0 ≤ μ i ∧ μ i ≤ lam) (hr : r ≤ S.card) :
    r * √(∑ i ∈ S, μ i ^ 2) ≤ S.card * √(S.card : ℝ) * lam := by
  have hq : ∑ i ∈ S, μ i ^ 2 ≤ (S.card : ℝ) * lam ^ 2 := by
    have : ∑ i ∈ S, μ i ^ 2 ≤ ∑ i ∈ S, lam ^ 2 :=
      sum_le_sum fun i hi => pow_le_pow_left₀ (h i hi).1 (h i hi).2 2
    calc ∑ i ∈ S, μ i ^ 2 ≤ ∑ i ∈ S, lam ^ 2 := this
      _ = (S.card : ℝ) * lam ^ 2 := by rw [sum_const, nsmul_eq_mul]
  have hs : √(∑ i ∈ S, μ i ^ 2) ≤ √(S.card : ℝ) * lam := by
    calc √(∑ i ∈ S, μ i ^ 2) ≤ √((S.card : ℝ) * lam ^ 2) := sqrt_le_sqrt hq
      _ = √(S.card : ℝ) * lam := by rw [sqrt_mul (Nat.cast_nonneg _), sqrt_sq hl]
  calc r * √(∑ i ∈ S, μ i ^ 2) ≤ S.card * (√(S.card : ℝ) * lam) :=
        mul_le_mul hr hs (sqrt_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Combination step of the purity inequality: from `F ≤ F_a + F_b + e`, `r F_a ≤ A`, `r F_b ≤ B`,
`D_U ≤ d` and `r ≤ d`, one gets `√D_U r F ≤ √d (A + B) + d √d e`. -/
theorem pair_bound {d Du r F Fa Fb A B e : ℝ} (hDu : Du ≤ d) (hr0 : 0 ≤ r)
    (hr : r ≤ d) (he : 0 ≤ e) (hF : F ≤ Fa + Fb + e) (hA : r * Fa ≤ A) (hB : r * Fb ≤ B)
    (hAB : 0 ≤ A + B) :
    √Du * r * F ≤ √d * (A + B) + d * √d * e := by
  have hs : √Du ≤ √d := sqrt_le_sqrt hDu
  have h0 : 0 ≤ √Du := sqrt_nonneg _
  have : r * F ≤ (A + B) + d * e := by
    nlinarith [mul_le_mul_of_nonneg_left hF hr0, mul_le_mul_of_nonneg_right hr he]
  calc √Du * r * F = √Du * (r * F) := by ring
    _ ≤ √Du * ((A + B) + d * e) := mul_le_mul_of_nonneg_left this h0
    _ ≤ √d * ((A + B) + d * e) :=
        mul_le_mul_of_nonneg_right hs (by nlinarith [mul_nonneg (hr0.trans hr) he])
    _ = _ := by ring

/-- The final form of Step 3 for a pair `(a, J)` (the worst case; a pair of two ordinary buckets
has `B ≤ 2 √d m_b` instead and the same bound). Inputs: `r F_a ≤ 2 √d m_a`, `r F_b ≤ d √d λ_J`,
`m_a ≤ 1`, `λ_J ≤ 1/s`, `e² s² ≤ C d` and `1 ≤ s ≤ d`. -/
theorem pair_bound_final {d s C Du r F Fa Fb ma lamJ e : ℝ} (hs1 : 1 ≤ s) (hsd : s ≤ d)
    (hC : 0 ≤ C) (hDu : Du ≤ d) (hr0 : 0 ≤ r) (hr : r ≤ d) (he : 0 ≤ e)
    (hF : F ≤ Fa + Fb + e) (hA : r * Fa ≤ 2 * √d * ma) (hB : r * Fb ≤ d * √d * lamJ)
    (hma0 : 0 ≤ ma) (hma : ma ≤ 1) (hl0 : 0 ≤ lamJ) (hl : lamJ ≤ 1 / s)
    (herr : e ^ 2 * s ^ 2 ≤ C * d) :
    √Du * r * F ≤ (3 + √C) * (d ^ 2 / s) := by
  have hd0 : 0 < d := lt_of_lt_of_le one_pos (hs1.trans hsd)
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs1
  have hsqd : √d * √d = d := mul_self_sqrt hd0.le
  have hpb := pair_bound hDu hr0 hr he hF hA hB (by positivity)
  -- the three pieces
  have h1 : √d * (2 * √d * ma) ≤ 2 * (d ^ 2 / s) := by
    have : √d * (2 * √d * ma) = 2 * d * ma := by linear_combination (2 * ma) * hsqd
    rw [this, mul_div_assoc', le_div_iff₀ hs0]
    nlinarith [mul_le_mul hma hsd hs0.le zero_le_one]
  have h2 : √d * (d * √d * lamJ) ≤ d ^ 2 / s := by
    have : √d * (d * √d * lamJ) = d ^ 2 * lamJ := by linear_combination (d * lamJ) * hsqd
    rw [this, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hl (sq_nonneg _)
  have h3 : d * √d * e ≤ √C * (d ^ 2 / s) := by
    have hes : e * s ≤ √C * √d := by
      rw [← sqrt_mul hC, ← sqrt_sq (mul_nonneg he hs0.le)]
      exact sqrt_le_sqrt (by rw [mul_pow]; exact herr)
    have : d * √d * e * s ≤ √C * d ^ 2 := by
      calc d * √d * e * s = d * √d * (e * s) := by ring
        _ ≤ d * √d * (√C * √d) := mul_le_mul_of_nonneg_left hes (by positivity)
        _ = √C * d ^ 2 := by linear_combination (√C * d) * hsqd
    rw [mul_div_assoc', le_div_iff₀ hs0]; linarith
  nlinarith [hpb, h1, h2, h3]

/-- Cauchy-Schwarz for singular values: `‖X‖_1² ≤ r ‖X‖_F²`. -/
theorem rank_frob (S : Finset ι) (x : ι → ℝ) :
    (∑ i ∈ S, x i) ^ 2 ≤ S.card * ∑ i ∈ S, x i ^ 2 :=
  sq_sum_le_card_mul_sum_sq

/-- The step of Lemma A: in any real inner product space (Hermitian matrices with the trace inner
product are one), `⟪ρ, σ⟫ ≤ ‖σ‖ (‖σ‖ + ‖ρ − σ‖)`. -/
theorem inner_le_purity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ σ : E) :
    inner ℝ ρ σ ≤ ‖σ‖ * (‖σ‖ + ‖ρ - σ‖) := by
  have h1 : inner ℝ ρ σ = inner ℝ σ σ + inner ℝ (ρ - σ) σ := by
    rw [← inner_add_left]; congr 1; abel
  have h2 : inner ℝ (ρ - σ) σ ≤ ‖ρ - σ‖ * ‖σ‖ := real_inner_le_norm _ _
  rw [h1, real_inner_self_eq_norm_sq]
  nlinarith

/-- The extra term `√(xy)` of Lemma A (with `x = √D ‖σ‖/η²`, `y = √D/η`) is at most `max x y`. -/
theorem geo_mean_le_max {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : √(x * y) ≤ max x y := by
  rw [sqrt_le_iff]
  refine ⟨le_max_of_le_left hx, ?_⟩
  nlinarith [le_max_left x y, le_max_right x y, mul_le_mul (le_max_left x y) (le_max_right x y) hy
    (le_max_of_le_left hx)]

/-- Step 1: averaging `k ≥ d/s` estimates (`s = √t`, `1 ≤ s ≤ d`) with error `2d/s² + 2d²/s³` each
gives error at most `4d/s²`. -/
theorem learning_error {d s k : ℝ} (hs : 1 ≤ s) (hsd : s ≤ d) (hk : d / s ≤ k) :
    (2 * d / s ^ 2 + 2 * d ^ 2 / s ^ 3) / k ≤ 4 * d / s ^ 2 := by
  have hs0 : 0 < s := by linarith
  have hd0 : 0 < d := by linarith
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk
  rw [div_le_iff₀ hk0]
  have hk' : d ≤ k * s := by rwa [div_le_iff₀ hs0] at hk
  -- 2d/s² + 2d²/s³ ≤ (2/s)(d/s)·... ≤ 4d k/s²
  have hk1 : 1 ≤ k := by
    by_contra hc
    push Not at hc
    nlinarith [mul_lt_mul_of_pos_right hc hs0]
  have e1 : 2 * d / s ^ 2 ≤ 2 * d * k / s ^ 2 :=
    div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have e2 : 2 * d ^ 2 / s ^ 3 ≤ 2 * d * k / s ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hk' (by positivity : (0 : ℝ) ≤ 2 * d * s ^ 2)]
  have e3 : 4 * d / s ^ 2 * k = 2 * d * k / s ^ 2 + 2 * d * k / s ^ 2 := by ring
  linarith [e1, e2, e3]

/-- Step 1: for `t ≤ C d/ε²` (`s = √t`, `C ≥ 1`) the learning cost `d s + s²` is at most `2C` times
the bound `max(d²/(s ε²), d/ε²)` of Theorem 1. -/
theorem learning_cost {d s ε C : ℝ} (hd : 0 < d) (hs : 0 < s) (hε : 0 < ε) (hC : 1 ≤ C)
    (h : s ^ 2 ≤ C * d / ε ^ 2) :
    d * s + s ^ 2 ≤ 2 * C * max (d ^ 2 / (s * ε ^ 2)) (d / ε ^ 2) := by
  have he2 : 0 < ε ^ 2 := by positivity
  have h1 : d * s ≤ C * (d ^ 2 / (s * ε ^ 2)) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ he2] at h
    nlinarith [mul_le_mul_of_nonneg_left h hd.le]
  have h2 : s ^ 2 ≤ C * (d / ε ^ 2) := by rwa [mul_div_assoc] at h
  have hm1 := le_max_left (d ^ 2 / (s * ε ^ 2)) (d / ε ^ 2)
  have hm2 := le_max_right (d ^ 2 / (s * ε ^ 2)) (d / ε ^ 2)
  have hC0 : 0 ≤ C := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hm1 hC0, mul_le_mul_of_nonneg_left hm2 hC0]

/-! ## Non-vacuity -/

/-- The hypotheses of `pair_bound_final` can hold, with a left side close to the right side:
`d = s = 4`, `C = 1`, a single full bucket. -/
theorem pair_bound_final_sat : ∃ d s C Du r F Fa Fb ma lamJ e : ℝ,
    1 ≤ s ∧ s ≤ d ∧ 0 ≤ C ∧ 0 ≤ Du ∧ Du ≤ d ∧ 0 ≤ r ∧ r ≤ d ∧ 0 ≤ e ∧ F ≤ Fa + Fb + e ∧
    r * Fa ≤ 2 * √d * ma ∧ r * Fb ≤ d * √d * lamJ ∧ 0 ≤ ma ∧ ma ≤ 1 ∧ 0 ≤ lamJ ∧
    lamJ ≤ 1 / s ∧ e ^ 2 * s ^ 2 ≤ C * d ∧ (3 + √C) * (d ^ 2 / s) / 8 ≤ √Du * r * F := by
  refine ⟨4, 4, 1, 4, 4, 1, 1, 0, 1, 0, 0, by norm_num, le_refl _, by norm_num, by norm_num,
    le_refl _, by norm_num, le_refl _, le_refl _, by norm_num, ?_, by norm_num, by norm_num,
    le_refl _, le_refl _, by norm_num, by norm_num, ?_⟩
  · have : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    rw [this]; norm_num
  · have : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    rw [this, sqrt_one]; norm_num

/-- The cost bound of `learning_cost` needs `t ≤ C d/ε²`: with `C = 1` it fails at `d = ε = 1`, `t = 4`. -/
theorem learning_cost_content :
    ¬ ((1 : ℝ) * 2 + 2 ^ 2 ≤ 2 * max (1 ^ 2 / (2 * 1 ^ 2)) (1 / 1 ^ 2)) := by
  norm_num

end CloseTest
