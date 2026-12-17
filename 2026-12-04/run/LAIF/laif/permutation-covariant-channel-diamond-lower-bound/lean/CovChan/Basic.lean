import Mathlib

/-!
# Scalar chain of the lower bounds for learning covariant channels in diamond distance

The proof identifies a member of a packing of `G`-covariant channels and applies a discrimination bound.
This file checks the deterministic steps that turn the probabilistic lemmas into the theorems.

* `prop2_tail`: the success bound `3 m² exp(-C m + √(8 n ε² m))` is below `2/3` when `n ε² < (C²/32) m`
  and `2 log m + log(9/2) ≤ C m/2`.
* `sep_strict`, `nn_identify`: for `0 < ε ≤ 1/2` the separation `ε √(1-ε²)/216` exceeds `ε/250`, and an
  estimate within `δ` of a member identifies it when members are more than `2δ` apart.
* `count6`, `count9`: the union bound over pairs leaves the stated number of members.
* `mcond8`, `const8`, `members8`: the numbers of Theorems 1 and 8 (`m ≥ 1.8·10⁸`, constant `2.4·10⁻²⁰`).
* `floor_half`, `dim8`, `particular8`: the dimension bound `m_G ≥ (D_G - 2 D_1)/9` and its consequence.
* `c0_bound`, `eps9`, `delta9`, `const9`, `C9_bound`, `mcond9`: the numbers of Theorem 9.
-/

open Real

namespace CovChan

/-! ## Discrimination bound -/

/-- The success bound of the discrimination argument is below `2/3`. -/
theorem prop2_tail {C m n ε : ℝ} (hC : 0 < C) (hm : 1 ≤ m) (hn : 0 ≤ n)
    (hlog : 2 * log m + log (9 / 2) ≤ C * m / 2) (hsmall : n * ε ^ 2 < C ^ 2 / 32 * m) :
    3 * m ^ 2 * exp (-(C * m) + √(8 * n * ε ^ 2 * m)) < 2 / 3 := by
  have hm0 : 0 < m := by linarith
  have hsq : √(8 * n * ε ^ 2 * m) < C * m / 2 := by
    rw [sqrt_lt' (by positivity)]
    have : 8 * n * ε ^ 2 * m < 8 * (C ^ 2 / 32 * m) * m := by
      have := mul_lt_mul_of_pos_right hsmall hm0; nlinarith
    nlinarith
  have hexp : exp (-(C * m) + √(8 * n * ε ^ 2 * m)) < exp (-(C * m / 2)) :=
    exp_lt_exp.2 (by linarith)
  have hbound : exp (-(C * m / 2)) ≤ exp (-(2 * log m + log (9 / 2))) := exp_le_exp.2 (by linarith)
  have hval : exp (-(2 * log m + log (9 / 2))) = 2 / (9 * m ^ 2) := by
    rw [exp_neg, exp_add, show 2 * log m = log (m ^ 2) by rw [log_pow]; norm_num,
      exp_log (by positivity), exp_log (by norm_num)]
    first | (field_simp; done) | (field_simp; ring)
  have h3 : 0 < 3 * m ^ 2 := by positivity
  calc 3 * m ^ 2 * exp (-(C * m) + √(8 * n * ε ^ 2 * m)) < 3 * m ^ 2 * exp (-(C * m / 2)) :=
        mul_lt_mul_of_pos_left hexp h3
    _ ≤ 3 * m ^ 2 * (2 / (9 * m ^ 2)) := by rw [← hval]; exact mul_le_mul_of_nonneg_left hbound h3.le
    _ = 2 / 3 := by field_simp; ring

/-! ## Separation and identification -/

/-- `ε/250 < ε √(1 - ε²)/216` for `0 < ε ≤ 1/2`. -/
theorem sep_strict {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) : ε / 250 < ε * √(1 - ε ^ 2) / 216 := by
  have hs : (216 / 250 : ℝ) < √(1 - ε ^ 2) := by
    rw [lt_sqrt (by norm_num)]; nlinarith
  have := mul_lt_mul_of_pos_left hs h0
  linarith

/-- Nearest-member identification. -/
theorem nn_identify {X : Type*} [PseudoMetricSpace X] {x T T' : X} {δ : ℝ} (hx : dist x T ≤ δ)
    (hsep : 2 * δ < dist T T') : dist x T < dist x T' := by
  have := dist_triangle_left T T' x
  linarith

/-! ## Union bounds over pairs -/

/-- Theorem 6: with `x = m/(48·216²)`, tail `e^{-2x}` per pair and `N = e^x - 1` members, the expected
number of close pairs is below one. -/
theorem count6 {x : ℝ} (hx : 0 ≤ x) : (exp x - 1) ^ 2 * exp (-(2 * x)) < 1 := by
  have h : (exp x - 1) ^ 2 < exp x ^ 2 := by
    have := one_le_exp hx; nlinarith
  rw [show exp (-(2 * x)) = (exp x ^ 2)⁻¹ by rw [← exp_nat_mul, ← exp_neg]; ring_nf]
  rw [← div_eq_mul_inv, div_lt_one (by positivity)]; exact h

/-- Theorem 9: with `y = c₀² D/2304`, tail `e^{-3y}` per pair and `⌈e^y⌉ ≤ e^y + 1` members, the expected
number of close pairs is below one once `y ≥ 1`. -/
theorem count9 {y : ℝ} (hy : 1 ≤ y) : (exp y + 1) ^ 2 * exp (-(3 * y)) < 1 := by
  have e1 : (2.7 : ℝ) ≤ exp y :=
    le_trans (by linarith [exp_one_gt_d9]) (exp_le_exp.2 hy)
  have h : (exp y + 1) ^ 2 < exp y ^ 3 := by
    nlinarith [sq_nonneg (exp y - 2.7), mul_nonneg (sub_nonneg.2 e1) (sq_nonneg (exp y))]
  rw [show exp (-(3 * y)) = (exp y ^ 3)⁻¹ by rw [← exp_nat_mul, ← exp_neg]; ring_nf]
  rw [← div_eq_mul_inv, div_lt_one (by positivity)]; exact h

/-! ## Numbers of Theorems 1 and 8 -/

/-- `C = 0.99/(48·216²)`. -/
noncomputable def C8 : ℝ := 0.99 / (48 * 216 ^ 2)

lemma exp_nat_ge (n : ℕ) : (2.7182818283 : ℝ) ^ n ≤ exp n := by
  rw [show (n : ℝ) = n * 1 by ring, exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le n

lemma log_m0 : log (1.8e8 : ℝ) ≤ 19.01 := by
  rw [log_le_iff_le_exp (by norm_num)]
  have h1 := exp_nat_ge 19
  have h2 : (1.01 : ℝ) ≤ exp 0.01 := by have := add_one_le_exp (0.01 : ℝ); linarith
  have : exp (19.01 : ℝ) = exp ((19:ℕ):ℝ) * exp 0.01 := by rw [← exp_add]; norm_num
  rw [this]
  calc (1.8e8 : ℝ) ≤ (2.7182818283 : ℝ) ^ 19 * 1.01 := by norm_num
    _ ≤ exp ((19:ℕ):ℝ) * exp 0.01 := mul_le_mul h1 h2 (by norm_num) (exp_pos _).le

lemma log_nine_halves : log (9 / 2 : ℝ) ≤ 1.7 := by
  rw [log_le_iff_le_exp (by norm_num)]
  have h1 := exp_one_gt_d9
  have h2 : (1.7 : ℝ) ≤ exp 0.7 := by have := add_one_le_exp (0.7 : ℝ); linarith
  rw [show (1.7 : ℝ) = 1 + 0.7 by norm_num, exp_add]
  nlinarith [exp_pos (0.7:ℝ)]

/-- Theorems 1 and 8: `m ≥ 1.8·10⁸` gives `2 log m + log(9/2) ≤ C m/2`. -/
theorem mcond8 {m : ℝ} (hm : 1.8e8 ≤ m) : 2 * log m + log (9 / 2) ≤ C8 * m / 2 := by
  have hm0 : (0:ℝ) < 1.8e8 := by norm_num
  have ht : log (m / 1.8e8) ≤ m / 1.8e8 - 1 := log_le_sub_one_of_pos (by positivity)
  rw [log_div (by linarith) hm0.ne'] at ht
  have h1 := log_m0
  have h2 := log_nine_halves
  unfold C8
  -- C8 * 1.8e8 / 2 ≥ 39.78 and the slope C8/2 ≥ 2/1.8e8
  nlinarith

/-- Theorems 1 and 8: the members of Theorem 6 outnumber `e^{C m}`. -/
theorem members8 {m : ℝ} (hm : 1.8e8 ≤ m) : exp (C8 * m) ≤ exp (m / (48 * 216 ^ 2)) - 1 := by
  set x := m / (48 * 216 ^ 2) with hx
  have hx0 : 80 ≤ x := by rw [hx, le_div_iff₀ (by norm_num)]; linarith
  have hCx : C8 * m = 0.99 * x := by rw [hx]; unfold C8; ring
  rw [hCx]
  have hsplit : exp x = exp (0.99 * x) * exp (0.01 * x) := by rw [← exp_add]; ring_nf
  have h2 : (2 : ℝ) ≤ exp (0.01 * x) := by
    have := quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 0.01 * x by linarith); nlinarith
  have h1 : (1 : ℝ) ≤ exp (0.99 * x) := one_le_exp (by linarith)
  rw [hsplit]; nlinarith

/-- Theorems 1 and 8: `min(1/(2e⁴), C²/32) = C²/32` and `C²/32/500² ≥ 2.4·10⁻²⁰`. -/
theorem const8 : C8 ^ 2 / 32 ≤ 1 / (2 * exp 4) ∧ (2.4e-20 : ℝ) ≤ C8 ^ 2 / 32 / 500 ^ 2 := by
  have he : exp (4 : ℝ) < 100 := by
    have h := exp_one_lt_d9
    rw [show (4:ℝ) = ((4:ℕ):ℝ) * 1 by norm_num, exp_nat_mul]
    calc exp 1 ^ 4 < (2.7182818286 : ℝ) ^ 4 := pow_lt_pow_left₀ h (exp_pos 1).le (by norm_num)
      _ < 100 := by norm_num
  unfold C8
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith [exp_pos (4:ℝ)]
  · norm_num

/-- `⌊r/2⌋ ≥ r/3` for `r ≥ 2`. -/
theorem floor_half {r : ℕ} (hr : 2 ≤ r) : (r : ℝ) / 3 ≤ (r / 2 : ℕ) := by
  have h : r ≤ 3 * (r / 2) := by omega
  have : (r : ℝ) ≤ 3 * ((r / 2 : ℕ) : ℝ) := by exact_mod_cast h
  linarith

/-- Theorem 8, dimension: if `0 ≤ (f ν - e ν)/3 ≤ p ν` and `e ν ≥ 0`, then
`∑ p² ≥ (∑ f² - 2 ∑ e f)/9`. -/
theorem dim8 {ι : Type*} (s : Finset ι) (p f e : ι → ℝ) (hfe : ∀ i ∈ s, e i ≤ f i)
    (he : ∀ i ∈ s, 0 ≤ e i) (hp : ∀ i ∈ s, (f i - e i) / 3 ≤ p i) :
    ((∑ i ∈ s, f i ^ 2) - 2 * ∑ i ∈ s, e i * f i) / 9 ≤ ∑ i ∈ s, p i ^ 2 := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_le_sum; intro i hi
  have h0 : 0 ≤ (f i - e i) / 3 := by linarith [hfe i hi]
  have := pow_le_pow_left₀ h0 (hp i hi) 2
  nlinarith [he i hi, hfe i hi]

/-- Theorem 8, "in particular": `D₁ ≤ D_G/4` and `D_G ≥ 3.3·10⁹` give `m_G ≥ 1.8·10⁸` and
`2.4·10⁻²⁰ m_G ≥ 1.3·10⁻²¹ D_G`. -/
theorem particular8 {DG D1 mG : ℝ} (hD1 : D1 ≤ DG / 4) (hm : (DG - 2 * D1) / 9 ≤ mG)
    (hDG : 3.3e9 ≤ DG) : 1.8e8 ≤ mG ∧ 1.3e-21 * DG ≤ 2.4e-20 * mG := by
  constructor <;> nlinarith

/-! ## Numbers of Theorem 9 -/

/-- `c₀ = κ/(2√(C₁ C₂))` with `C₁ = 8 + 8·147456/κ²`, `C₂ = 5605` is at least `6.149·10⁻⁶ κ²`. -/
theorem c0_bound {κ : ℝ} (h0 : 0 < κ) (h1 : κ ≤ 1) :
    6.149e-6 * κ ^ 2 ≤ κ / (2 * √((8 + 8 * 147456 / κ ^ 2) * 5605)) := by
  have hκ2 : 0 < κ ^ 2 := by positivity
  have hC1 : 8 + 8 * 147456 / κ ^ 2 ≤ 1179656 / κ ^ 2 := by
    have : 8 ≤ 8 / κ ^ 2 := by
      rw [le_div_iff₀ hκ2]; nlinarith [mul_le_mul h1 h1 h0.le zero_le_one]
    have e : (1179656 : ℝ) / κ ^ 2 = 8 / κ ^ 2 + 8 * 147456 / κ ^ 2 := by ring
    linarith
  have hS : √((8 + 8 * 147456 / κ ^ 2) * 5605) ≤ 81314.0325 / κ := by
    rw [sqrt_le_left (by positivity)]
    calc (8 + 8 * 147456 / κ ^ 2) * 5605 ≤ 1179656 / κ ^ 2 * 5605 :=
          mul_le_mul_of_nonneg_right hC1 (by norm_num)
      _ ≤ (81314.0325 / κ) ^ 2 := by rw [div_pow]; rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hκ2]; norm_num
  have hSpos : 0 < √((8 + 8 * 147456 / κ ^ 2) * 5605) := sqrt_pos.2 (by positivity)
  rw [le_div_iff₀ (by positivity)]
  calc 6.149e-6 * κ ^ 2 * (2 * √((8 + 8 * 147456 / κ ^ 2) * 5605))
      ≤ 6.149e-6 * κ ^ 2 * (2 * (81314.0325 / κ)) := by gcongr
    _ = 6.149e-6 * 2 * 81314.0325 * κ := by first | (field_simp; done) | (field_simp; ring)
    _ ≤ κ := by nlinarith

/-- Theorem 9: with `ε = 13δ/c₀`, the separation `ε c₀/6` exceeds `2δ`, and `δ ≤ c₀²/208` gives
`ε ≤ c₀/16`. -/
theorem eps9 {c0 δ : ℝ} (hc : 0 < c0) (hδ : 0 < δ) (hδs : δ ≤ c0 ^ 2 / 208) :
    2 * δ < 13 * δ / c0 * c0 / 6 ∧ 13 * δ / c0 ≤ c0 / 16 := by
  constructor
  · rw [div_mul_cancel₀ _ hc.ne']; linarith
  · rw [div_le_div_iff₀ hc (by norm_num)]; nlinarith

/-- Theorem 9: `δ ≤ 1.8·10⁻¹³ κ⁴` gives `δ ≤ c₀²/208`. -/
theorem delta9 {κ c0 δ : ℝ} (hc : 6.149e-6 * κ ^ 2 ≤ c0) (hκ : 0 < κ) (hδ : δ ≤ 1.8e-13 * κ ^ 4) :
    δ ≤ c0 ^ 2 / 208 := by
  have h0 : 0 ≤ 6.149e-6 * κ ^ 2 := by positivity
  have := pow_le_pow_left₀ h0 hc 2
  have hk : 0 ≤ κ ^ 4 := by positivity
  nlinarith

/-- Theorem 9: with `C = c₀²/4608`, `m ≥ D`, `ε = 13δ/c₀` and `c₀ ≥ 6.149·10⁻⁶ κ²`, the bound
`(C²/32) m/ε²` is at least `4.7·10⁻⁴³ κ¹² D/δ²`. -/
theorem const9 {κ c0 δ D m : ℝ} (hκ : 0 < κ) (hc : 6.149e-6 * κ ^ 2 ≤ c0) (hδ : 0 < δ)
    (hD : 0 ≤ D) (hm : D ≤ m) :
    4.7e-43 * κ ^ 12 * D / δ ^ 2 ≤ (c0 ^ 2 / 4608) ^ 2 / 32 * m / (13 * δ / c0) ^ 2 := by
  have hc0 : 0 < c0 := lt_of_lt_of_le (by positivity) hc
  have e : (c0 ^ 2 / 4608) ^ 2 / 32 * m / (13 * δ / c0) ^ 2 = c0 ^ 6 * m / (4608 ^ 2 * 32 * 169 * δ ^ 2) := by
    field_simp; ring
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have h6 : (6.149e-6 * κ ^ 2) ^ 6 ≤ c0 ^ 6 := pow_le_pow_left₀ (by positivity) hc 6
  have hk : 0 ≤ κ ^ 12 := by positivity
  have hmD : κ ^ 12 * D ≤ κ ^ 12 * m := mul_le_mul_of_nonneg_left hm hk
  have : 4.7e-43 * (4608 ^ 2 * 32 * 169) ≤ (6.149e-6 : ℝ) ^ 6 := by norm_num
  have hm0 : 0 ≤ m := hD.trans hm
  calc 4.7e-43 * κ ^ 12 * D * (4608 ^ 2 * 32 * 169 * δ ^ 2)
      ≤ (6.149e-6 : ℝ) ^ 6 * (κ ^ 12 * m) * δ ^ 2 := by
        have := mul_le_mul this hmD (by positivity) (by positivity)
        nlinarith [sq_nonneg δ]
    _ = (6.149e-6 * κ ^ 2) ^ 6 * m * δ ^ 2 := by ring
    _ ≤ c0 ^ 6 * m * δ ^ 2 := by gcongr

lemma log_2e16 : log (2e16 : ℝ) ≤ 37.6 := by
  rw [log_le_iff_le_exp (by norm_num)]
  have h1 := exp_nat_ge 37
  have h2 : (1.78 : ℝ) ≤ exp 0.6 := by have := quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 0.6 by norm_num); nlinarith
  have : exp (37.6 : ℝ) = exp ((37:ℕ):ℝ) * exp 0.6 := by rw [← exp_add]; norm_num
  rw [this]
  calc (2e16 : ℝ) ≤ (2.7182818283 : ℝ) ^ 37 * 1.78 := by norm_num
    _ ≤ exp ((37:ℕ):ℝ) * exp 0.6 := mul_le_mul h1 h2 (by norm_num) (exp_pos _).le

/-- Theorem 9: if `C ≥ 8.2·10⁻¹⁵ κ⁴` and `m ≥ D ≥ 2·10¹⁶ κ⁻⁴ log(e/κ)`, then
`2 log m + log(9/2) ≤ C m/2`. -/
theorem mcond9 {κ C D m : ℝ} (h0 : 0 < κ) (h1 : κ ≤ 1) (hC : 8.2e-15 * κ ^ 4 ≤ C)
    (hD : 2e16 / κ ^ 4 * log (exp 1 / κ) ≤ D) (hm : D ≤ m) :
    2 * log m + log (9 / 2) ≤ C * m / 2 := by
  set L := -log κ with hL
  have hL0 : 0 ≤ L := by rw [hL]; have := log_nonpos h0.le h1; linarith
  have hlogek : log (exp 1 / κ) = 1 + L := by rw [log_div (exp_pos 1).ne' h0.ne', log_exp]; linarith
  rw [hlogek] at hD
  set D0 := 2e16 / κ ^ 4 * (1 + L) with hD0
  have hκ4 : 0 < κ ^ 4 := by positivity
  have hD0pos : 0 < D0 := by positivity
  -- log D0 ≤ 37.6 + 4L + L
  have hlogD0 : log D0 ≤ 37.6 + 5 * L := by
    rw [hD0, log_mul (by positivity) (by positivity), log_div (by norm_num) hκ4.ne', log_pow]
    have h1L : log (1 + L) ≤ L := by have := log_le_sub_one_of_pos (show 0 < 1 + L by linarith); linarith
    have := log_2e16
    push_cast; linarith
  -- tangent line at D0
  have hm0 : 0 < m := lt_of_lt_of_le hD0pos (hD.trans hm)
  have ht : log (m / D0) ≤ m / D0 - 1 := log_le_sub_one_of_pos (by positivity)
  rw [log_div hm0.ne' hD0pos.ne'] at ht
  -- C D0 / 2 ≥ 82 (1 + L)
  have hCD0 : 82 * (1 + L) ≤ C * D0 / 2 := by
    have : 8.2e-15 * κ ^ 4 * D0 = 1.64e2 * (1 + L) := by rw [hD0]; field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_right hC hD0pos.le]
  -- slope: C/2 ≥ 2/D0
  have hslope : 2 / D0 ≤ C / 2 := by
    rw [div_le_div_iff₀ hD0pos (by norm_num)]; nlinarith
  have h45 := log_nine_halves
  have hmD0 : D0 ≤ m := hD.trans hm
  have key : 2 * log m ≤ 2 * log D0 + 2 * (m - D0) / D0 := by
    have : m / D0 - 1 = (m - D0) / D0 := by field_simp
    rw [this] at ht
    have e2 : 2 * (m - D0) / D0 = 2 * ((m - D0) / D0) := by ring
    linarith
  have hlin : 2 * (m - D0) / D0 ≤ C * (m - D0) / 2 := by
    have hnn : 0 ≤ m - D0 := by linarith
    have := mul_le_mul_of_nonneg_right hslope hnn
    calc 2 * (m - D0) / D0 = 2 / D0 * (m - D0) := by ring
      _ ≤ C / 2 * (m - D0) := this
      _ = C * (m - D0) / 2 := by ring
  nlinarith

/-- Theorem 9: `C = c₀²/4608` with `c₀ ≥ 6.149·10⁻⁶ κ²` satisfies the hypothesis `C ≥ 8.2·10⁻¹⁵ κ⁴`
of `mcond9`. -/
theorem C9_bound {κ c0 : ℝ} (hc : 6.149e-6 * κ ^ 2 ≤ c0) : 8.2e-15 * κ ^ 4 ≤ c0 ^ 2 / 4608 := by
  have h0 : 0 ≤ 6.149e-6 * κ ^ 2 := by positivity
  have := pow_le_pow_left₀ h0 hc 2
  have hk : 0 ≤ κ ^ 4 := by positivity
  nlinarith

/-! ## Non-vacuity -/

/-- The hypotheses of `mcond9` hold, for `κ = 1`, `C = 8.2·10⁻¹⁵`, `m = D = 2·10¹⁶`. -/
theorem mcond9_hyps_sat : ∃ κ C D m : ℝ, 0 < κ ∧ κ ≤ 1 ∧ 8.2e-15 * κ ^ 4 ≤ C ∧
    2e16 / κ ^ 4 * log (exp 1 / κ) ≤ D ∧ D ≤ m :=
  ⟨1, 8.2e-15, 2e16, 2e16, by norm_num, by norm_num, by norm_num, by simp, le_refl _⟩

/-- The hypotheses of `prop2_tail` hold, for `C = C8` and `m = 1.8·10⁸`, `n = 0`. -/
theorem prop2_hyps_sat : ∃ C m n ε : ℝ, 0 < C ∧ 1 ≤ m ∧ 0 ≤ n ∧
    2 * log m + log (9 / 2) ≤ C * m / 2 ∧ n * ε ^ 2 < C ^ 2 / 32 * m :=
  ⟨C8, 1.8e8, 0, 1, by unfold C8; norm_num, by norm_num, le_refl _, mcond8 (le_refl _),
    by unfold C8; norm_num⟩

/-- The conclusion of `prop2_tail` has content: with `m = 1` and exponent `0` the bound is `3`. -/
theorem prop2_can_fail : ¬ (3 * (1:ℝ) ^ 2 * exp (-(0 * 1) + √(8 * 0 * 0 ^ 2 * 1)) < 2 / 3) := by
  norm_num

end CovChan
