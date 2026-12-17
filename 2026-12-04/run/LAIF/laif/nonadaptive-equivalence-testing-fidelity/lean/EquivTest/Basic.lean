import Mathlib

/-!
# Scalar steps of the lower bounds for non-adaptive equivalence and independence testing in fidelity

* `sqrt_taylor`, `fid_gap`, `fid_gap1`, `fid_gap2`, `light_pos`: the fidelity gap of Lemma 1,
  `F ≤ 1 - ε/1700` for `c₀ = 3/20` and `F ≤ 1 - ε/3800` for `c₀ = 1/10`.
* `net_exp`, `chi_tail`, `PE_bound`, `opnorm2`: the numbers of Lemma 2 and of the good event of Theorem 2.
* `prod_le_exp`: `∏ (1 + hᵢ) ≤ exp (∑ hᵢ)` (Lemma 3).
* `neg_half_log`, `lemma5_scalar`: the scalar part of Lemma 5.
* `phi_le_three`, `phi_le_inv`, `beta_tail_identity`, `choose_le`, `dim_cond`, `dim_cond2`: the aligned
  elements.
* `count1`, `count2`, `tv1`, `tv2`, `const_translate`: the final counts of Theorems 1 and 2.
-/

open Real Finset

namespace EquivTest

/-! ## Lemma 1 -/

/-- `√(1 + x) ≤ 1 + x/2 - 0.0539 x²` for `|x| ≤ 3/4`. -/
theorem sqrt_taylor {x : ℝ} (h1 : -(3/4) ≤ x) (h2 : x ≤ 3/4) :
    √(1 + x) ≤ 1 + x / 2 - 0.0539 * x ^ 2 := by
  have hy : 0 ≤ 1 + x / 2 - 0.0539 * x ^ 2 := by nlinarith
  rw [sqrt_le_left hy]
  nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) (by linarith : (0:ℝ) ≤ 3/4 - x),
    mul_nonneg (sq_nonneg x) (sq_nonneg x)]

/-- Fidelity gap: if `∑ g = 0` and `|c₀ gₖ| ≤ 3/4`, then
`(1 - ε) + (ε/D) ∑ √(1 + c₀ gₖ) ≤ 1 - 0.0539 ε c₀² ∑ g²/D`. -/
theorem fid_gap {ι : Type*} (s : Finset ι) (g : ι → ℝ) {c0 ε D : ℝ} (hD : 0 < D) (hε : 0 ≤ ε)
    (hsum : ∑ k ∈ s, g k = 0) (hg : ∀ k ∈ s, -(3/4) ≤ c0 * g k ∧ c0 * g k ≤ 3/4)
    (hcard : (s.card : ℝ) = D) :
    (1 - ε) + ε / D * ∑ k ∈ s, √(1 + c0 * g k) ≤
      1 - 0.0539 * ε * c0 ^ 2 * (∑ k ∈ s, g k ^ 2) / D := by
  have hb : ∑ k ∈ s, √(1 + c0 * g k) ≤ ∑ k ∈ s, (1 + c0 * g k / 2 - 0.0539 * (c0 * g k) ^ 2) :=
    Finset.sum_le_sum (fun k hk => sqrt_taylor (hg k hk).1 (hg k hk).2)
  have he : ∑ k ∈ s, (1 + c0 * g k / 2 - 0.0539 * (c0 * g k) ^ 2) =
      D - 0.0539 * c0 ^ 2 * ∑ k ∈ s, g k ^ 2 := by
    have ht : ∀ k ∈ s, 1 + c0 * g k / 2 - 0.0539 * (c0 * g k) ^ 2 =
        1 + c0 / 2 * g k - 0.0539 * c0 ^ 2 * g k ^ 2 := fun k _ => by ring
    rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hsum, Finset.sum_const, nsmul_eq_mul, hcard]
    ring
  have := mul_le_mul_of_nonneg_left (hb.trans he.le) (div_nonneg hε hD.le)
  have e2 : ε / D * (D - 0.0539 * c0 ^ 2 * ∑ k ∈ s, g k ^ 2) =
      ε - 0.0539 * ε * c0 ^ 2 * (∑ k ∈ s, g k ^ 2) / D := by field_simp
  linarith

/-- Theorem 1: `c₀ = 3/20`, `|gₖ| ≤ 5`, `‖G‖_F² ≥ D/2` give `F ≤ 1 - ε/1700`. -/
theorem fid_gap1 {ι : Type*} (s : Finset ι) (g : ι → ℝ) {ε D : ℝ} (hD : 0 < D) (hε : 0 ≤ ε)
    (hsum : ∑ k ∈ s, g k = 0) (hg : ∀ k ∈ s, |g k| ≤ 5) (hF : D / 2 ≤ ∑ k ∈ s, g k ^ 2)
    (hcard : (s.card : ℝ) = D) :
    (1 - ε) + ε / D * ∑ k ∈ s, √(1 + 3/20 * g k) ≤ 1 - ε / 1700 := by
  have h := fid_gap (c0 := 3/20) s g hD hε hsum (fun k hk => by
    obtain ⟨h1, h2⟩ := abs_le.1 (hg k hk); constructor <;> linarith) hcard
  have : ε / 1700 ≤ 0.0539 * ε * (3/20) ^ 2 * (∑ k ∈ s, g k ^ 2) / D := by
    rw [le_div_iff₀ hD]; nlinarith
  linarith

/-- Theorem 2: `c₀ = 1/10`, `|gₖ| ≤ 15/2`, `‖G‖_F² ≥ D/2` give `F ≤ 1 - ε/3800`. -/
theorem fid_gap2 {ι : Type*} (s : Finset ι) (g : ι → ℝ) {ε D : ℝ} (hD : 0 < D) (hε : 0 ≤ ε)
    (hsum : ∑ k ∈ s, g k = 0) (hg : ∀ k ∈ s, |g k| ≤ 15/2) (hF : D / 2 ≤ ∑ k ∈ s, g k ^ 2)
    (hcard : (s.card : ℝ) = D) :
    (1 - ε) + ε / D * ∑ k ∈ s, √(1 + 1/10 * g k) ≤ 1 - ε / 3800 := by
  have h := fid_gap (c0 := 1/10) s g hD hε hsum (fun k hk => by
    obtain ⟨h1, h2⟩ := abs_le.1 (hg k hk); constructor <;> linarith) hcard
  have : ε / 3800 ≤ 0.0539 * ε * (1/10) ^ 2 * (∑ k ∈ s, g k ^ 2) / D := by
    rw [le_div_iff₀ hD]; nlinarith
  linarith

/-- The light block stays positive: `|g| ≤ 5` gives `1 + (3/20) g ≥ 1/4`. -/
theorem light_pos {g : ℝ} (hg : |g| ≤ 5) : 1 / 4 ≤ 1 + 3 / 20 * g := by
  have := abs_le.1 hg; linarith

/-! ## Lemma 2 and the good events -/

lemma exp_ge_d9 (n : ℕ) : (2.7182818283 : ℝ) ^ n ≤ exp n := by
  rw [show (n : ℝ) = n * 1 by ring, exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le n

/-- The net bound: `2 · 21^{2D} e^{-3.8² D/2} ≤ 2 e^{-1.13 D}`. -/
theorem net_exp (D : ℕ) : 2 * (21 : ℝ) ^ (2 * D) * exp (-(D * 3.8 ^ 2 / 2)) ≤ 2 * exp (-(1.13 * D)) := by
  have h441 : (441 : ℝ) ≤ exp 6.09 := by
    have h6 := exp_ge_d9 6
    have h09 : (1.09405 : ℝ) ≤ exp 0.09 := by
      have := quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 0.09 by norm_num); nlinarith
    have : exp (6.09 : ℝ) = exp ((6:ℕ):ℝ) * exp 0.09 := by rw [← exp_add]; norm_num
    rw [this]
    calc (441 : ℝ) ≤ 2.7182818283 ^ 6 * 1.09405 := by norm_num
      _ ≤ exp ((6:ℕ):ℝ) * exp 0.09 := mul_le_mul h6 h09 (by norm_num) (exp_pos _).le
  have hpow : (21 : ℝ) ^ (2 * D) ≤ exp (6.09 * D) := by
    calc (21 : ℝ) ^ (2 * D) = 441 ^ D := by rw [pow_mul]; norm_num
      _ ≤ exp 6.09 ^ D := pow_le_pow_left₀ (by norm_num) h441 D
      _ = exp (6.09 * D) := by rw [← exp_nat_mul]; ring_nf
  have : exp (6.09 * D) * exp (-(D * 3.8 ^ 2 / 2)) ≤ exp (-(1.13 * D)) := by
    rw [← exp_add]; apply exp_le_exp.2
    have : (0:ℝ) ≤ D := Nat.cast_nonneg D
    nlinarith
  have h := mul_le_mul_of_nonneg_right hpow (exp_pos (-(D * 3.8 ^ 2 / 2))).le
  linarith

/-- The chi-square tail: for `k = D² - 1` and `x = k/36`, `k - 2√(k x) ≥ D²/2` when `D ≥ 2`. -/
theorem chi_tail {D : ℝ} (hD : 2 ≤ D) :
    D ^ 2 / 2 ≤ (D ^ 2 - 1) - 2 * √((D ^ 2 - 1) * ((D ^ 2 - 1) / 36)) := by
  have hk : 0 ≤ D ^ 2 - 1 := by nlinarith
  have : √((D ^ 2 - 1) * ((D ^ 2 - 1) / 36)) = (D ^ 2 - 1) / 6 := by
    rw [show (D ^ 2 - 1) * ((D ^ 2 - 1) / 36) = ((D ^ 2 - 1) / 6) ^ 2 by ring]
    exact sqrt_sq (by positivity)
  rw [this]; nlinarith

/-- `P(Eᶜ) ≤ 10⁻²⁸` for `D ≥ 60`. -/
theorem PE_bound {D : ℝ} (hD : 60 ≤ D) :
    2 * exp (-(1.13 * D)) + 2 * exp (-(D ^ 2 / 32)) + exp (-((D ^ 2 - 1) / 36)) ≤ 1e-28 := by
  have h67 : exp (-(67:ℝ)) ≤ 1 / 2.7182818283 ^ 67 := by
    rw [exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast exp_ge_d9 67
  have b1 : exp (-(1.13 * D)) ≤ exp (-(67:ℝ)) := exp_le_exp.2 (by linarith)
  have b2 : exp (-(D ^ 2 / 32)) ≤ exp (-(67:ℝ)) := exp_le_exp.2 (by nlinarith)
  have b3 : exp (-((D ^ 2 - 1) / 36)) ≤ exp (-(67:ℝ)) := exp_le_exp.2 (by nlinarith)
  have : 5 * (1 / (2.7182818283 : ℝ) ^ 67) ≤ 1e-28 := by norm_num
  linarith

/-- Theorem 2: the operator norm of the projected Gaussian, `4.75 + 4.75/2 + 5.6/56 + 1/4 ≤ 7.5`, and
`c₀ ‖G‖ ≤ 3/4` for `c₀ = 1/10`. -/
theorem opnorm2 : (4.75 : ℝ) + 4.75 / 2 + 5.6 / 56 + 1 / 4 ≤ 7.5 ∧ (1 / 10 : ℝ) * 7.5 ≤ 3 / 4 := by
  norm_num

/-! ## Lemmas 3 and 5 -/

/-- `∏ (1 + hᵢ) ≤ exp (∑ hᵢ)` when every factor is nonnegative. -/
theorem prod_le_exp {ι : Type*} (s : Finset ι) (h : ι → ℝ) (hpos : ∀ i ∈ s, 0 ≤ 1 + h i) :
    ∏ i ∈ s, (1 + h i) ≤ exp (∑ i ∈ s, h i) := by
  rw [exp_sum]
  exact Finset.prod_le_prod₀ hpos (fun i _ => by linarith [add_one_le_exp (h i)])

/-- `-½ ln(1 - x) ≤ x` for `0 ≤ x ≤ 1/2`. -/
theorem neg_half_log {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : -(1 / 2) * log (1 - x) ≤ x := by
  have hl := one_sub_inv_le_log_of_pos (show 0 < 1 - x by linarith)
  have hx : (1 - x) ≠ 0 := by intro h; linarith
  have : 1 - (1 - x)⁻¹ = -(x / (1 - x)) := by field_simp; ring
  rw [this] at hl
  have : x / (1 - x) ≤ 2 * x := by rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- Scalar part of Lemma 5: if `0 ≤ τₖ ≤ a`, `∑ τₖ ≤ t` and `γ² a² ≤ D²/2`, then
`-½ ∑ ln(1 - γ² τₖ²/D²) ≤ γ² a t/D²`. -/
theorem lemma5_scalar {ι : Type*} (s : Finset ι) (τ : ι → ℝ) {a t γ D : ℝ} (hD : 0 < D)
    (ha : 0 ≤ a) (hτ : ∀ k ∈ s, 0 ≤ τ k ∧ τ k ≤ a) (ht : ∑ k ∈ s, τ k ≤ t) (hcond : γ ^ 2 * a ^ 2 ≤ D ^ 2 / 2) :
    -(1 / 2) * ∑ k ∈ s, log (1 - γ ^ 2 * τ k ^ 2 / D ^ 2) ≤ γ ^ 2 * a * t / D ^ 2 := by
  have hD2 : 0 < D ^ 2 := by positivity
  have hx : ∀ k ∈ s, 0 ≤ γ ^ 2 * τ k ^ 2 / D ^ 2 ∧ γ ^ 2 * τ k ^ 2 / D ^ 2 ≤ 1 / 2 := by
    intro k hk
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hD2]
    have : τ k ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (hτ k hk).1 (hτ k hk).2 2
    nlinarith [sq_nonneg γ]
  rw [Finset.mul_sum]
  calc ∑ k ∈ s, -(1 / 2) * log (1 - γ ^ 2 * τ k ^ 2 / D ^ 2)
      ≤ ∑ k ∈ s, γ ^ 2 * τ k ^ 2 / D ^ 2 :=
        Finset.sum_le_sum (fun k hk => neg_half_log (hx k hk).1 (hx k hk).2)
    _ ≤ ∑ k ∈ s, γ ^ 2 * a * τ k / D ^ 2 := Finset.sum_le_sum (fun k hk => by
        apply div_le_div_of_nonneg_right _ hD2.le
        have := hτ k hk
        have h3 : τ k ^ 2 ≤ a * τ k := by nlinarith
        have := mul_le_mul_of_nonneg_left h3 (sq_nonneg γ)
        linarith)
    _ = γ ^ 2 * a * (∑ k ∈ s, τ k) / D ^ 2 := by rw [Finset.mul_sum, Finset.sum_div]
    _ ≤ γ ^ 2 * a * t / D ^ 2 := by
        gcongr

/-! ## Aligned elements -/

/-- `φ(t) = t/((1 - ε)(1 - t) + εt) ≤ 3` for `0 ≤ t ≤ 3/4` and `0 ≤ ε ≤ 1/2`. -/
theorem phi_le_three {t ε : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 3 / 4) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) :
    t / ((1 - ε) * (1 - t) + ε * t) ≤ 3 := by
  have hden : 0 < (1 - ε) * (1 - t) + ε * t := by nlinarith
  rw [div_le_iff₀ hden]; nlinarith

/-- `φ(t) ≤ 1/ε` for `0 ≤ t ≤ 1` and `0 < ε ≤ 1`. -/
theorem phi_le_inv {t ε : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1) (hε0 : 0 < ε) (hε : ε ≤ 1) :
    t / ((1 - ε) * (1 - t) + ε * t) ≤ 1 / ε := by
  rcases eq_or_lt_of_le ht0 with h | h
  · rw [← h]; simp; positivity
  have hden : 0 < (1 - ε) * (1 - t) + ε * t := by nlinarith
  rw [div_le_div_iff₀ hden hε0]; nlinarith

/-- `¼ D 2^{2D-1} (3/16)^{D-1} = (D/2)(3/4)^{D-1}` for `D ≥ 1`. -/
theorem beta_tail_identity {D : ℕ} (hD : 1 ≤ D) :
    (1 / 4 : ℝ) * D * 2 ^ (2 * D - 1) * (3 / 16) ^ (D - 1) = (D / 2) * (3 / 4) ^ (D - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, D = m + 1 := ⟨D - 1, by omega⟩
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show m + 1 - 1 = m by omega, pow_succ, pow_mul,
    div_pow, div_pow, show ((2:ℝ) ^ 2) ^ m = 4 ^ m by norm_num,
    show (16 : ℝ) ^ m = 4 ^ m * 4 ^ m by rw [← mul_pow]; norm_num]
  field_simp
  ring

/-- `C(2D - 1, D) ≤ 2^{2D-1}`, so `1/B(D, D) = D C(2D - 1, D) ≤ D 2^{2D-1}`. -/
theorem choose_le (D : ℕ) : (2 * D - 1).choose D ≤ 2 ^ (2 * D - 1) := Nat.choose_le_two_pow _ _

lemma log_four_thirds : (2 / 7 : ℝ) ≤ log (4 / 3) := by
  rw [le_log_iff_exp_le (by norm_num)]
  by_contra h
  push Not at h
  have h7 : ((4 : ℝ) / 3) ^ 7 < exp (2 / 7) ^ 7 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
  rw [← exp_nat_mul] at h7
  have : exp ((7:ℕ) * (2 / 7 : ℝ)) = exp 1 ^ 2 := by rw [← exp_nat_mul]; norm_num
  rw [this] at h7
  have := pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos 1).le (show (2:ℕ) ≠ 0 by norm_num)
  norm_num at h7 this
  linarith

lemma log_twenty : log (20 : ℝ) ≤ 3 := by
  rw [log_le_iff_le_exp (by norm_num)]
  have := exp_ge_d9 3
  calc (20 : ℝ) ≤ 2.7182818283 ^ 3 := by norm_num
    _ ≤ exp ((3:ℕ):ℝ) := this
    _ = exp 3 := by norm_num

lemma log_sixty : log (60 : ℝ) ≤ 4.1 := by
  rw [log_le_iff_le_exp (by norm_num)]
  have h4 := exp_ge_d9 4
  have h01 : (1.1 : ℝ) ≤ exp 0.1 := by have := add_one_le_exp (0.1 : ℝ); linarith
  have : exp (4.1 : ℝ) = exp ((4:ℕ):ℝ) * exp 0.1 := by rw [← exp_add]; norm_num
  rw [this]
  calc (60 : ℝ) ≤ 2.7182818283 ^ 4 * 1.1 := by norm_num
    _ ≤ exp ((4:ℕ):ℝ) * exp 0.1 := mul_le_mul h4 h01 (by norm_num) (exp_pos _).le

/-- Theorem 1, dimension condition: `D ≥ 60 + 4 ln(1/ε)` gives `20 D² (3/4)^{D-1} ≤ ε`. -/
theorem dim_cond {ε : ℝ} {D : ℕ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hD : 60 + 4 * log (1 / ε) ≤ D) :
    20 * (D : ℝ) ^ 2 * (3 / 4) ^ (D - 1) ≤ ε := by
  have hL : 0 ≤ log (1 / ε) := log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have hx : (60 : ℝ) ≤ D := by linarith
  have hD1 : 1 ≤ D := by exact_mod_cast (show (1:ℝ) ≤ D by linarith)
  have hpos : 0 < 20 * (D : ℝ) ^ 2 * (3 / 4) ^ (D - 1) := by positivity
  rw [← log_le_log_iff hpos hε0]
  rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity), log_pow,
    log_pow]
  have h34 : log (3 / 4 : ℝ) = -log (4 / 3) := by
    rw [← log_inv]; norm_num
  have hcast : ((D - 1 : ℕ) : ℝ) = D - 1 := by rw [Nat.cast_sub hD1]; simp
  rw [h34, hcast]
  have hlogD : log (D : ℝ) ≤ 4.1 + ((D : ℝ) - 60) / 60 := by
    have := log_le_sub_one_of_pos (show (0:ℝ) < D / 60 by positivity)
    rw [log_div (by positivity) (by norm_num)] at this
    have := log_sixty
    linarith
  have hlogε : log ε = -log (1 / ε) := by rw [one_div, log_inv]; ring
  have := log_four_thirds
  have := log_twenty
  have hD1' : (0 : ℝ) ≤ (D : ℝ) - 1 := by linarith
  have := mul_le_mul_of_nonneg_left this hD1'
  push_cast
  nlinarith

/-- Theorem 2, dimension condition: `D_A ≥ 56` and `D_A ≥ 1 + 4 ln(41 D/ε)` give
`40 D √(D_A/(D_A - 1)) e^{-(D_A - 1)/4} ≤ ε`. -/
theorem dim_cond2 {ε D DA : ℝ} (hε : 0 < ε) (hD : 0 < D) (hDA : 56 ≤ DA)
    (hc : 1 + 4 * log (41 * D / ε) ≤ DA) :
    40 * D * √(DA / (DA - 1)) * exp (-((DA - 1) / 4)) ≤ ε := by
  have hs : √(DA / (DA - 1)) ≤ 41 / 40 := by
    rw [sqrt_le_left (by norm_num), div_le_iff₀ (by linarith)]; nlinarith
  have he : 41 * D / ε ≤ exp ((DA - 1) / 4) := by
    rw [← exp_log (show 0 < 41 * D / ε by positivity)]
    exact exp_le_exp.2 (by linarith)
  have he' : exp (-((DA - 1) / 4)) ≤ ε / (41 * D) := by
    rw [exp_neg, ← one_div, div_le_div_iff₀ (exp_pos _) (by positivity)]
    rw [div_le_iff₀ hε] at he; linarith
  calc 40 * D * √(DA / (DA - 1)) * exp (-((DA - 1) / 4))
      ≤ 40 * D * (41 / 40) * (ε / (41 * D)) := by gcongr
    _ = ε := by field_simp

/-! ## Counts -/

/-- Theorem 1: with `γ = ε² c₀²/D`, `c₀ = 3/20`, `‖A‖ ≤ 7N`, `tr A ≤ 7ND` and `N ≤ 3 D^{3/2}/ε²`, the
exponent `γ² ‖A‖ tr A/D²` is at most `0.2233`, and the condition `γ² ‖A‖² ≤ D²/2` of Lemma 5 holds. -/
theorem count1 {ε D N a t : ℝ} (hε : 0 < ε) (hD : 1 ≤ D) (hN0 : 0 ≤ N)
    (hN : N ≤ 3 * D * √D / ε ^ 2) (ha0 : 0 ≤ a) (ha : a ≤ 7 * N) (ht0 : 0 ≤ t) (ht : t ≤ 7 * N * D) :
    (ε ^ 2 * (3 / 20) ^ 2 / D) ^ 2 * a * t / D ^ 2 ≤ 0.2233 ∧
      (ε ^ 2 * (3 / 20) ^ 2 / D) ^ 2 * a ^ 2 ≤ D ^ 2 / 2 := by
  have hD0 : 0 < D := by linarith
  have hM : ε ^ 2 * N ≤ 3 * D * √D := by
    rw [le_div_iff₀ (by positivity)] at hN; linarith
  have hM2 : (ε ^ 2 * N) ^ 2 ≤ 9 * D ^ 3 := by
    have h0 : 0 ≤ ε ^ 2 * N := by positivity
    have := pow_le_pow_left₀ h0 hM 2
    have hs : (3 * D * √D) ^ 2 = 9 * D ^ 3 := by
      rw [mul_pow, sq_sqrt hD0.le]; ring
    linarith
  have hat : a * t ≤ 49 * N ^ 2 * D := by
    calc a * t ≤ 7 * N * (7 * N * D) := mul_le_mul ha ht ht0 (by positivity)
      _ = 49 * N ^ 2 * D := by ring
  have ha2 : a ^ 2 ≤ 49 * N ^ 2 := by nlinarith
  constructor
  · have e : (ε ^ 2 * (3 / 20) ^ 2 / D) ^ 2 * a * t / D ^ 2 =
        (3 / 20) ^ 4 * ε ^ 4 * (a * t) / D ^ 4 := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have : ε ^ 4 * (a * t) ≤ 49 * (ε ^ 2 * N) ^ 2 * D := by
      have := mul_le_mul_of_nonneg_left hat (show 0 ≤ ε ^ 4 by positivity); nlinarith
    have h2 : 49 * (ε ^ 2 * N) ^ 2 * D ≤ 49 * (9 * D ^ 3) * D := by gcongr
    nlinarith
  · have e : (ε ^ 2 * (3 / 20) ^ 2 / D) ^ 2 * a ^ 2 = (3 / 20) ^ 4 * ε ^ 4 * a ^ 2 / D ^ 2 := by
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have : ε ^ 4 * a ^ 2 ≤ 49 * (ε ^ 2 * N) ^ 2 := by
      have := mul_le_mul_of_nonneg_left ha2 (show 0 ≤ ε ^ 4 by positivity); nlinarith
    have h2 : 49 * (ε ^ 2 * N) ^ 2 ≤ 49 * (9 * D ^ 3) := by gcongr
    nlinarith

/-- Theorem 2: with `c₀ = 1/10`, `‖A‖ ≤ 4N`, `tr A ≤ 4ND` and `N ≤ 13 D^{3/2}/ε²`, the exponent is at
most `0.2704`, and the condition of Lemma 5 holds. -/
theorem count2 {ε D N a t : ℝ} (hε : 0 < ε) (hD : 1 ≤ D) (hN0 : 0 ≤ N)
    (hN : N ≤ 13 * D * √D / ε ^ 2) (ha0 : 0 ≤ a) (ha : a ≤ 4 * N) (ht0 : 0 ≤ t) (ht : t ≤ 4 * N * D) :
    (ε ^ 2 * (1 / 10) ^ 2 / D) ^ 2 * a * t / D ^ 2 ≤ 0.2704 ∧
      (ε ^ 2 * (1 / 10) ^ 2 / D) ^ 2 * a ^ 2 ≤ D ^ 2 / 2 := by
  have hD0 : 0 < D := by linarith
  have hM : ε ^ 2 * N ≤ 13 * D * √D := by
    rw [le_div_iff₀ (by positivity)] at hN; linarith
  have hM2 : (ε ^ 2 * N) ^ 2 ≤ 169 * D ^ 3 := by
    have h0 : 0 ≤ ε ^ 2 * N := by positivity
    have := pow_le_pow_left₀ h0 hM 2
    have hs : (13 * D * √D) ^ 2 = 169 * D ^ 3 := by
      rw [mul_pow, sq_sqrt hD0.le]; ring
    linarith
  have hat : a * t ≤ 16 * N ^ 2 * D := by
    calc a * t ≤ 4 * N * (4 * N * D) := mul_le_mul ha ht ht0 (by positivity)
      _ = 16 * N ^ 2 * D := by ring
  have ha2 : a ^ 2 ≤ 16 * N ^ 2 := by nlinarith
  constructor
  · have e : (ε ^ 2 * (1 / 10) ^ 2 / D) ^ 2 * a * t / D ^ 2 =
        (1 / 10) ^ 4 * ε ^ 4 * (a * t) / D ^ 4 := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have : ε ^ 4 * (a * t) ≤ 16 * (ε ^ 2 * N) ^ 2 * D := by
      have := mul_le_mul_of_nonneg_left hat (show 0 ≤ ε ^ 4 by positivity); nlinarith
    have h2 : 16 * (ε ^ 2 * N) ^ 2 * D ≤ 16 * (169 * D ^ 3) * D := by gcongr
    nlinarith
  · have e : (ε ^ 2 * (1 / 10) ^ 2 / D) ^ 2 * a ^ 2 = (1 / 10) ^ 4 * ε ^ 4 * a ^ 2 / D ^ 2 := by
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have : ε ^ 4 * a ^ 2 ≤ 16 * (ε ^ 2 * N) ^ 2 := by
      have := mul_le_mul_of_nonneg_left ha2 (show 0 ≤ ε ^ 4 by positivity); nlinarith
    have h2 : 16 * (ε ^ 2 * N) ^ 2 ≤ 16 * (169 * D ^ 3) := by gcongr
    nlinarith

/-- Theorem 1: `1/20 + ½ √(e^{0.2233}/P(E)² - 1) < 1/3` for `P(E) ≥ 1 - 10⁻²⁸`. -/
theorem tv1 {p : ℝ} (hp : 1 - 1e-28 ≤ p) :
    1 / 20 + √(exp 0.2233 / p ^ 2 - 1) / 2 < 1 / 3 := by
  have he : exp (0.2233 : ℝ) < 1.3 := by
    have h1 : exp (0.2233 : ℝ) ≤ exp (1 / 4) := exp_le_exp.2 (by norm_num)
    have h2 : exp (1 / 4 : ℝ) < 1.3 := by
      by_contra h; push Not at h
      have := pow_le_pow_left₀ (by norm_num) h 4
      rw [← exp_nat_mul] at this; norm_num at this
      linarith [exp_one_lt_d9]
    linarith
  have hp0 : 0 < p := by linarith
  have hX : exp 0.2233 / p ^ 2 < 1.32 := by
    rw [div_lt_iff₀ (by positivity)]
    have : (0.99 : ℝ) ≤ p ^ 2 := by nlinarith
    nlinarith
  have : √(exp 0.2233 / p ^ 2 - 1) < 17 / 30 := by
    rw [sqrt_lt' (by norm_num)]; linarith
  linarith

/-- Theorem 2: `1/20 + ½ √(e^{0.2704}/P(E)² - 1) < 1/3` for `P(E) ≥ 1 - 2·10⁻³`. -/
theorem tv2 {p : ℝ} (hp : 1 - 2e-3 ≤ p) :
    1 / 20 + √(exp 0.2704 / p ^ 2 - 1) / 2 < 1 / 3 := by
  have he : exp (0.2704 : ℝ) < 1.3157 := by
    have h1 : exp (0.2704 : ℝ) ≤ exp (3 / 11) := exp_le_exp.2 (by norm_num)
    have h2 : exp (3 / 11 : ℝ) < 1.3157 := by
      by_contra h; push Not at h
      have := pow_le_pow_left₀ (by norm_num) h 11
      rw [← exp_nat_mul] at this
      have h3 : exp ((11:ℕ) * (3 / 11 : ℝ)) = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
      rw [h3] at this
      have := pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos 1).le (show (3:ℕ) ≠ 0 by norm_num)
      norm_num at this
      linarith
    linarith
  have hp0 : 0 < p := by linarith
  have hX : exp 0.2704 / p ^ 2 < 1.32109 := by
    rw [div_lt_iff₀ (by positivity)]
    have : (0.996004 : ℝ) ≤ p ^ 2 := by nlinarith
    nlinarith
  have : √(exp 0.2704 / p ^ 2 - 1) < 17 / 30 := by
    rw [sqrt_lt' (by norm_num)]; linarith
  linarith

/-- The stated constants: `3/(2√2 · 1700²) ≥ 3.6·10⁻⁷` and `13/3800² ≥ 9.0·10⁻⁷`. -/
theorem const_translate : (3.6e-7 : ℝ) ≤ 3 / (2 * √2 * 1700 ^ 2) ∧ (9.0e-7 : ℝ) ≤ 13 / 3800 ^ 2 := by
  have h2 : √2 ≤ 1.415 := by rw [sqrt_le_left (by norm_num)]; norm_num
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · norm_num

/-! ## Non-vacuity -/

/-- The hypotheses of `fid_gap1` hold: `g = (1, -1)` with `D = 2`. -/
theorem fid_gap1_hyps_sat : ∃ g : Fin 2 → ℝ, ∑ k, g k = 0 ∧ (∀ k, |g k| ≤ 5) ∧
    (2 : ℝ) / 2 ≤ ∑ k, g k ^ 2 ∧ ((Finset.univ : Finset (Fin 2)).card : ℝ) = 2 :=
  ⟨![1, -1], by simp, by intro k; fin_cases k <;> norm_num, by simp, by simp⟩

/-- The hypotheses of `count1` hold with `N` at the threshold `3 D^{3/2}/ε²`. -/
theorem count1_hyps_sat : ∃ ε D N a t : ℝ, 0 < ε ∧ 1 ≤ D ∧ 0 ≤ N ∧ N ≤ 3 * D * √D / ε ^ 2 ∧
    0 ≤ a ∧ a ≤ 7 * N ∧ 0 ≤ t ∧ t ≤ 7 * N * D :=
  ⟨1, 1, 3, 21, 21, by norm_num, le_refl _, by norm_num, by simp, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

/-- `fid_gap1` has content: without `∑ g = 0` the bound fails (`g = (1, 1)`, `ε = 1`, `D = 2`). -/
theorem fid_gap_can_fail :
    ¬ ((1 - 1) + 1 / 2 * (√(1 + 3/20 * 1) + √(1 + 3/20 * 1)) ≤ (1 : ℝ) - 1 / 1700) := by
  have : (1 : ℝ) ≤ √(1 + 3/20 * 1) := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
  intro h; linarith

end EquivTest
