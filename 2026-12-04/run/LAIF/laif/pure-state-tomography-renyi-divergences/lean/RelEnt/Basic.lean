import Mathlib

/-!
# Pointwise chains of the pure-state tomography lower bounds in relative entropy and Rényi-type divergences

A pure state has weights `p i ≥ 0` (summing to one) in the eigenbasis of the estimate `σ`, with
eigenvalues `q i > 0`. Then `S(ψ ‖ σ) = ∑ p i (-log q i)` and `Z_b = ∑ p i q i ^ (-b)`.

* `log_jensen`: `∑ w i log x i ≤ log (∑ w i x i)` for probability weights `w`.
* `top_bound`, `neg_log_one_sub`: if every `q i ≤ 1 - δ`, then `S ≥ -log (1 - δ) ≥ δ`.
* `pure_floor`: if `0 < q i ≤ 1` and `∑_B q ≤ δ` on a set `B`, and `p i ≥ e i > 0` on `B`, then
  `∑_B p i (-log q i) ≥ A log (A² / (Q δ))` with `A = ∑_B e`, `Q = ∑_B e²`.
* `Z_top`, `delta_le`: if every `q i ≤ 1 - δ`, then `Z_b ≥ (1 - δ)^(-b)`, and `Z_b ≤ 1 + η`
  forces `δ ≤ 1 - (1 + η)^(-1/b)`.
* `holder_floor`: if `0 < q i ≤ δ ≤ 1`, `∑_B q ≤ δ` and `0 ≤ w i ≤ p i` on `B`, then
  `∑_B p i (q i^(-b) - 1) ≥ (δ^(-b) - 1) (∑_B w i^(1/(1+b)))^(1+b)`.
* `hedge_bound`: for the hedged estimate with eigenvalues `1 - δ₁` and `δ₁/(d-1)` and infidelity `g`,
  `Z_b ≤ (1 - δ₁)^(-b) + g ((d-1)/δ₁)^b`.
-/

open Finset Real

namespace RelEnt

variable {ι : Type*}

/-- Jensen's inequality for the logarithm. -/
theorem log_jensen (t : Finset ι) (w x : ι → ℝ) (hw : ∀ i ∈ t, 0 ≤ w i) (hs : ∑ i ∈ t, w i = 1)
    (hx : ∀ i ∈ t, 0 < x i) :
    ∑ i ∈ t, w i * log (x i) ≤ log (∑ i ∈ t, w i * x i) := by
  have := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum hw hs (fun i hi => Set.mem_Ioi.2 (hx i hi))
  simpa [smul_eq_mul] using this

/-- If every eigenvalue is at most `m`, the relative entropy of a pure state is at least `-log m`. -/
theorem top_bound (t : Finset ι) (p q : ι → ℝ) {m : ℝ} (hp : ∀ i ∈ t, 0 ≤ p i)
    (hs : ∑ i ∈ t, p i = 1) (hq : ∀ i ∈ t, 0 < q i) (hm : ∀ i ∈ t, q i ≤ m) :
    -log m ≤ ∑ i ∈ t, p i * (-log (q i)) := by
  calc -log m = ∑ i ∈ t, p i * (-log m) := by rw [← sum_mul, hs, one_mul]
    _ ≤ ∑ i ∈ t, p i * (-log (q i)) := by
      apply sum_le_sum; intro i hi
      apply mul_le_mul_of_nonneg_left _ (hp i hi)
      exact neg_le_neg (log_le_log (hq i hi) (hm i hi))

/-- `δ ≤ -log (1 - δ)` for `δ < 1`. -/
theorem neg_log_one_sub {δ : ℝ} (h : δ < 1) : δ ≤ -log (1 - δ) := by
  have := log_le_sub_one_of_pos (show 0 < 1 - δ by linarith)
  linarith

/-- The floor of the pure-state proof. -/
theorem pure_floor (B : Finset ι) (p q e : ι → ℝ) {δ : ℝ} (hB : B.Nonempty) (hδ : 0 < δ)
    (hq0 : ∀ i ∈ B, 0 < q i) (hq1 : ∀ i ∈ B, q i ≤ 1) (hsq : ∑ i ∈ B, q i ≤ δ)
    (he : ∀ i ∈ B, 0 < e i) (hpe : ∀ i ∈ B, e i ≤ p i) :
    (∑ i ∈ B, e i) * log ((∑ i ∈ B, e i) ^ 2 / ((∑ i ∈ B, e i ^ 2) * δ)) ≤
      ∑ i ∈ B, p i * (-log (q i)) := by
  set A := ∑ i ∈ B, e i with hA
  set Q := ∑ i ∈ B, e i ^ 2 with hQ
  have hA0 : 0 < A := sum_pos he hB
  have hQ0 : 0 < Q := sum_pos (fun i hi => pow_pos (he i hi) 2) hB
  -- weights w = e/A
  have hw : ∀ i ∈ B, 0 ≤ e i / A := fun i hi => div_nonneg (he i hi).le hA0.le
  have hws : ∑ i ∈ B, e i / A = 1 := by rw [← sum_div, div_self hA0.ne']
  -- step 1: p ≥ e and -log q ≥ 0
  have s1 : ∑ i ∈ B, e i * (-log (q i)) ≤ ∑ i ∈ B, p i * (-log (q i)) := by
    apply sum_le_sum; intro i hi
    apply mul_le_mul_of_nonneg_right (hpe i hi)
    have := log_nonpos (hq0 i hi).le (hq1 i hi); linarith
  -- step 2: two Jensen steps
  have j1 := log_jensen B (fun i => e i / A) (fun i => q i / e i) hw hws
    (fun i hi => div_pos (hq0 i hi) (he i hi))
  have j2 := log_jensen B (fun i => e i / A) e hw hws he
  have e1 : ∑ i ∈ B, e i / A * (q i / e i) = (∑ i ∈ B, q i) / A := by
    rw [sum_div]; apply sum_congr rfl; intro i hi
    field_simp [(he i hi).ne']
  have e2 : ∑ i ∈ B, e i / A * e i = Q / A := by
    rw [hQ, sum_div]; apply sum_congr rfl; intro i _; ring
  rw [e1] at j1; rw [e2] at j2
  have hsq0 : 0 < ∑ i ∈ B, q i := sum_pos hq0 hB
  have j1' : log ((∑ i ∈ B, q i) / A) ≤ log (δ / A) :=
    log_le_log (div_pos hsq0 hA0) (div_le_div_of_nonneg_right hsq hA0.le)
  have split : ∑ i ∈ B, e i / A * log (q i) =
      ∑ i ∈ B, e i / A * log (q i / e i) + ∑ i ∈ B, e i / A * log (e i) := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro i hi
    rw [log_div (hq0 i hi).ne' (he i hi).ne']; ring
  have key : ∑ i ∈ B, e i / A * log (q i) ≤ log (Q * δ / A ^ 2) := by
    rw [split]
    have : log (Q * δ / A ^ 2) = log (δ / A) + log (Q / A) := by
      rw [← log_mul (by positivity) (by positivity)]; congr 1; field_simp
    rw [this]; linarith
  have e3 : ∑ i ∈ B, e i * (-log (q i)) = -(A * ∑ i ∈ B, e i / A * log (q i)) := by
    rw [mul_sum, ← sum_neg_distrib]; apply sum_congr rfl; intro i _
    field_simp
  have e4 : A * log (A ^ 2 / (Q * δ)) = -(A * log (Q * δ / A ^ 2)) := by
    rw [show A ^ 2 / (Q * δ) = (Q * δ / A ^ 2)⁻¹ by field_simp, log_inv]; ring
  rw [e4]
  calc -(A * log (Q * δ / A ^ 2)) ≤ -(A * ∑ i ∈ B, e i / A * log (q i)) := by
        apply neg_le_neg; exact mul_le_mul_of_nonneg_left key hA0.le
    _ = ∑ i ∈ B, e i * (-log (q i)) := e3.symm
    _ ≤ _ := s1

/-- If every eigenvalue is at most `m`, then `Z_b ≥ m^(-b)`. -/
theorem Z_top (t : Finset ι) (p q : ι → ℝ) {m b : ℝ} (hb : 0 ≤ b) (hp : ∀ i ∈ t, 0 ≤ p i)
    (hs : ∑ i ∈ t, p i = 1) (hq : ∀ i ∈ t, 0 < q i) (hm : ∀ i ∈ t, q i ≤ m) :
    m ^ (-b) ≤ ∑ i ∈ t, p i * q i ^ (-b) := by
  calc m ^ (-b) = ∑ i ∈ t, p i * m ^ (-b) := by rw [← sum_mul, hs, one_mul]
    _ ≤ ∑ i ∈ t, p i * q i ^ (-b) := by
      apply sum_le_sum; intro i hi
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (hq i hi) (hm i hi) (by linarith))
        (hp i hi)

/-- `(1 - δ)^(-b) ≤ 1 + η` forces `δ ≤ 1 - (1 + η)^(-1/b)`. -/
theorem delta_le {b δ η : ℝ} (hb : 0 < b) (hδ : δ < 1)
    (h : (1 - δ) ^ (-b) ≤ 1 + η) : δ ≤ 1 - (1 + η) ^ (-1 / b) := by
  have h1 : 0 < 1 - δ := by linarith
  have h2 : (1 + η) ^ (-1 / b) ≤ ((1 - δ) ^ (-b)) ^ (-1 / b) :=
    rpow_le_rpow_of_nonpos (rpow_pos_of_pos h1 _) h (by
      have : 0 < 1 / b := by positivity
      rw [neg_div]; linarith)
  rw [← rpow_mul h1.le, show -b * (-1 / b) = 1 by field_simp, rpow_one] at h2
  linarith

/-- The Hölder step of the lower bound for `Z_b`. -/
theorem holder_floor (B : Finset ι) (p q w : ι → ℝ) {b δ : ℝ} (hb : 0 < b) (hδ1 : δ ≤ 1)
    (hq0 : ∀ i ∈ B, 0 < q i) (hqδ : ∀ i ∈ B, q i ≤ δ) (hsq : ∑ i ∈ B, q i ≤ δ)
    (hw0 : ∀ i ∈ B, 0 ≤ w i) (hwp : ∀ i ∈ B, w i ≤ p i) :
    (δ ^ (-b) - 1) * (∑ i ∈ B, w i ^ (1 / (1 + b))) ^ (1 + b) ≤
      ∑ i ∈ B, p i * (q i ^ (-b) - 1) := by
  rcases B.eq_empty_or_nonempty with hBe | hB
  · subst hBe; simp [zero_rpow (by linarith : (1 + b) ≠ 0)]
  have hδ : 0 < δ := lt_of_lt_of_le (hq0 _ hB.choose_spec) (hqδ _ hB.choose_spec)
  have hqb : ∀ i ∈ B, 1 ≤ q i ^ (-b) := fun i hi =>
    one_le_rpow_of_pos_of_le_one_of_nonpos (hq0 i hi) ((hqδ i hi).trans hδ1) (by linarith)
  -- (i) p ≥ w
  have s1 : ∑ i ∈ B, w i * (q i ^ (-b) - 1) ≤ ∑ i ∈ B, p i * (q i ^ (-b) - 1) :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hwp i hi) (by linarith [hqb i hi])
  -- (ii) q^-b - 1 ≥ (1 - δ^b) q^-b
  have hδb : δ ^ b ≤ 1 := rpow_le_one hδ.le hδ1 hb.le
  have s2 : (1 - δ ^ b) * ∑ i ∈ B, w i * q i ^ (-b) ≤ ∑ i ∈ B, w i * (q i ^ (-b) - 1) := by
    rw [mul_sum]; apply sum_le_sum; intro i hi
    have hq := hq0 i hi
    have : δ ^ b * q i ^ (-b) ≥ 1 := by
      rw [rpow_neg hq.le, ← div_eq_mul_inv, ge_iff_le, one_le_div (rpow_pos_of_pos hq _)]
      exact rpow_le_rpow hq.le (hqδ i hi) hb.le
    nlinarith [hw0 i hi, rpow_pos_of_pos hq (-b)]
  -- (iii) Hölder
  set r := 1 + b with hr
  have hr1 : 1 < r := by linarith
  set s := r / (r - 1) with hs
  have hpq : r.HolderConjugate s := (Real.holderConjugate_iff_eq_conjExponent hr1).2 rfl
  let f : ι → ℝ := fun i => (w i * q i ^ (-b)) ^ (1 / r)
  let g : ι → ℝ := fun i => q i ^ (b / r)
  have hf0 : ∀ i ∈ B, 0 ≤ f i := fun i hi =>
    rpow_nonneg (mul_nonneg (hw0 i hi) (rpow_pos_of_pos (hq0 i hi) _).le) _
  have hg0 : ∀ i ∈ B, 0 ≤ g i := fun i hi => (rpow_pos_of_pos (hq0 i hi) _).le
  have hol := inner_le_Lp_mul_Lq_of_nonneg B hpq hf0 hg0
  have hr0 : r ≠ 0 := by linarith
  have hfg : ∀ i ∈ B, f i * g i = w i ^ (1 / r) := by
    intro i hi
    have hq := hq0 i hi
    simp only [f, g]
    rw [mul_rpow (hw0 i hi) (rpow_pos_of_pos hq _).le, ← rpow_mul hq.le, mul_assoc,
      ← rpow_add hq]
    rw [show -b * (1 / r) + b / r = 0 by ring, rpow_zero, mul_one]
  have hfp : ∀ i ∈ B, f i ^ r = w i * q i ^ (-b) := by
    intro i hi
    simp only [f]
    rw [← rpow_mul (mul_nonneg (hw0 i hi) (rpow_pos_of_pos (hq0 i hi) _).le),
      show 1 / r * r = 1 by field_simp, rpow_one]
  have hgs : ∀ i ∈ B, g i ^ s = q i := by
    intro i hi
    simp only [g]
    rw [← rpow_mul (hq0 i hi).le, show b / r * s = 1 by
      rw [hs, hr]; first | (field_simp [hb.ne']; done) | (field_simp [hb.ne']; ring), rpow_one]
  rw [sum_congr rfl hfg, sum_congr rfl hfp, sum_congr rfl hgs] at hol
  set Zw := ∑ i ∈ B, w i * q i ^ (-b) with hZw
  set SW := ∑ i ∈ B, w i ^ (1 / r) with hSW
  have hZw0 : 0 ≤ Zw := sum_nonneg fun i hi => mul_nonneg (hw0 i hi) (rpow_pos_of_pos (hq0 i hi) _).le
  have hSW0 : 0 ≤ SW := sum_nonneg fun i hi => rpow_nonneg (hw0 i hi) _
  have hsq0 : 0 ≤ ∑ i ∈ B, q i := sum_nonneg fun i hi => (hq0 i hi).le
  have h1s : 1 / s = b / r := by rw [hs, hr]; first | (field_simp [hb.ne']; done) | (field_simp [hb.ne']; ring)
  rw [h1s] at hol
  -- raise to the power r
  have hpow : SW ^ r ≤ Zw * δ ^ b := by
    have := rpow_le_rpow hSW0 hol (by linarith : (0:ℝ) ≤ r)
    rw [mul_rpow (rpow_nonneg hZw0 _) (rpow_nonneg hsq0 _), ← rpow_mul hZw0, ← rpow_mul hsq0,
      show 1 / r * r = 1 by field_simp, show b / r * r = b by field_simp, rpow_one] at this
    calc SW ^ r ≤ Zw * (∑ i ∈ B, q i) ^ b := this
      _ ≤ Zw * δ ^ b := mul_le_mul_of_nonneg_left (rpow_le_rpow hsq0 hsq hb.le) hZw0
  -- (iv) combine
  have hδnb : δ ^ (-b) * δ ^ b = 1 := by
    rw [← rpow_add hδ, neg_add_cancel, rpow_zero]
  have : (δ ^ (-b) - 1) * SW ^ r ≤ (1 - δ ^ b) * Zw := by
    have hc : 0 ≤ δ ^ (-b) - 1 := by
      have := one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith : -b ≤ 0); linarith
    calc (δ ^ (-b) - 1) * SW ^ r ≤ (δ ^ (-b) - 1) * (Zw * δ ^ b) := mul_le_mul_of_nonneg_left hpow hc
      _ = (δ ^ (-b) * δ ^ b - δ ^ b) * Zw := by ring
      _ = (1 - δ ^ b) * Zw := by rw [hδnb]
  linarith

/-- Hedge bound: weight `1 - g` on the top eigenvalue `1 - δ₁` and weight `g` on eigenvalues `δ₁/(d-1)`. -/
theorem hedge_bound {b g δ₁ D : ℝ} (hg0 : 0 ≤ g) (hδ0 : 0 < δ₁)
    (hδ1 : δ₁ < 1) (hD : 0 < D) :
    (1 - g) * (1 - δ₁) ^ (-b) + g * (δ₁ / D) ^ (-b) ≤ (1 - δ₁) ^ (-b) + g * (D / δ₁) ^ b := by
  have e : (δ₁ / D) ^ (-b) = (D / δ₁) ^ b := by
    rw [rpow_neg (by positivity), ← inv_rpow (by positivity), inv_div]
  rw [e]
  have : 0 ≤ g * (1 - δ₁) ^ (-b) := mul_nonneg hg0 (rpow_pos_of_pos (by linarith) _).le
  nlinarith

/-! ## Non-vacuity -/

/-- The hypotheses of `pure_floor` hold for one index with `q = δ = 1/2`, `e = p = 1`, and then the
conclusion is the nontrivial bound `log 2 ≤ log 2`. -/
theorem pure_floor_hyps_sat :
    ∃ (B : Finset ℕ) (p q e : ℕ → ℝ) (δ : ℝ), B.Nonempty ∧ 0 < δ ∧ (∀ i ∈ B, 0 < q i) ∧
      (∀ i ∈ B, q i ≤ 1) ∧ ∑ i ∈ B, q i ≤ δ ∧ (∀ i ∈ B, 0 < e i) ∧ (∀ i ∈ B, e i ≤ p i) ∧
      0 < (∑ i ∈ B, e i) * log ((∑ i ∈ B, e i) ^ 2 / ((∑ i ∈ B, e i ^ 2) * δ)) :=
  ⟨{0}, fun _ => 1, fun _ => 1/2, fun _ => 1, 1/2, by simp, by norm_num, by simp, by simp; norm_num,
    by simp, by simp, by simp, by norm_num; exact log_pos (by norm_num)⟩

/-- The hypotheses of `holder_floor` hold with a positive left-hand side. -/
theorem holder_floor_hyps_sat :
    ∃ (B : Finset ℕ) (p q w : ℕ → ℝ) (b δ : ℝ), 0 < b ∧ δ ≤ 1 ∧ (∀ i ∈ B, 0 < q i) ∧
      (∀ i ∈ B, q i ≤ δ) ∧ ∑ i ∈ B, q i ≤ δ ∧ (∀ i ∈ B, 0 ≤ w i) ∧ (∀ i ∈ B, w i ≤ p i) ∧
      0 < (δ ^ (-b) - 1) * (∑ i ∈ B, w i ^ (1 / (1 + b))) ^ (1 + b) := by
  refine ⟨{0}, fun _ => 1, fun _ => 1/2, fun _ => 1, 1, 1/2, by norm_num, by norm_num, by simp,
    by simp, by simp, by simp, by simp, ?_⟩
  simp only [sum_singleton, one_rpow]
  have : (1:ℝ) < (1/2) ^ (-1:ℝ) := by rw [rpow_neg_one]; norm_num
  nlinarith

/-- `Z_b ≤ 1 + η` is a real restriction: for `q = (1/2, 1/2)` and `p = (1, 0)` one has
`Z_1 = 2`. -/
theorem Z_can_exceed : (1:ℝ) * (1/2:ℝ) ^ (-(1:ℝ)) + 0 * (1/2:ℝ) ^ (-(1:ℝ)) = 2 := by
  rw [rpow_neg_one]; norm_num

end RelEnt
