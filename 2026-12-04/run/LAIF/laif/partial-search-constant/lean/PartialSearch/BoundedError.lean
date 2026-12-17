import PartialSearch.QueryStep

/-!
# Partial search with error: Lemma D and the arcsin inequality of Theorem 4

* `arcsin_sub_le`: `|arcsin a - arcsin b| ≤ π √(|a - b| / 2)` on `[-1, 1]`.
* `lemmaD`: Lemma D. Let `φ_j` (`j < K`) be the block means of the final states, `φ̄` their mean,
  `p = ‖φ̄‖` and `K (K - 1) s² = ∑_j ‖φ_j - φ̄‖²`, and let the final measurement have Kraus operators
  `A_i` with `∑_i ‖A_i v‖² = ‖v‖²`. If `∑_i ∑_{j ≠ i} ‖A_i φ_j‖² ≤ K δ`, then
  `u = √((K - 1) / K) (p - s) ≤ √δ`.
* `lemmaD_herr`: the hypothesis of `lemmaD` holds when the error, averaged over all `N = K b` inputs,
  is at most `δ`.
-/

open Real Finset
open scoped InnerProductSpace

namespace PartialSearch

/-! ## The arcsin inequality -/

/-- `|arcsin a - arcsin b| ≤ π √(|a - b| / 2)` for `a, b ∈ [-1, 1]`. -/
theorem arcsin_sub_le {a b : ℝ} (ha : -1 ≤ a) (ha' : a ≤ 1) (hb : -1 ≤ b) (hb' : b ≤ 1) :
    |arcsin a - arcsin b| ≤ π * √(|a - b| / 2) := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (arcsin a), abs_sub_comm a]
    exact this hb hb' ha ha' (by linarith)
  have hmono : arcsin a ≤ arcsin b := arcsin_le_arcsin hab
  rw [abs_of_nonpos (show arcsin a - arcsin b ≤ 0 by linarith),
    abs_of_nonpos (show a - b ≤ 0 by linarith), neg_sub, neg_sub]
  have hα := neg_pi_div_two_le_arcsin a
  have hα' := arcsin_le_pi_div_two a
  have hβ := neg_pi_div_two_le_arcsin b
  have hβ' := arcsin_le_pi_div_two b
  have e1 : sin (arcsin b) = b := sin_arcsin hb hb'
  have e2 : sin (arcsin a) = a := sin_arcsin ha ha'
  have hsub : b - a = 2 * sin ((arcsin b - arcsin a) / 2) * cos ((arcsin b + arcsin a) / 2) := by
    rw [← sin_sub_sin, e1, e2]
  set d := (arcsin b - arcsin a) / 2 with hd
  set m := (arcsin b + arcsin a) / 2 with hm
  have hd0 : 0 ≤ d := by rw [hd]; linarith
  have hd1 : d ≤ π / 2 := by rw [hd]; linarith
  have hmd : |m| ≤ π / 2 - d := abs_le.2 ⟨by rw [hm, hd]; linarith, by rw [hm, hd]; linarith⟩
  have hsd : sin d ≤ cos m := by
    rw [← cos_abs m, ← cos_pi_div_two_sub d]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) hmd
  have hs0 : 0 ≤ sin d := sin_nonneg_of_nonneg_of_le_pi hd0 (by linarith [pi_pos])
  have hj := mul_le_sin hd0 hd1
  have hj0 : 0 ≤ 2 / π * d := by have := pi_pos; positivity
  have hsq : (2 / π * d) ^ 2 ≤ (b - a) / 2 := by
    rw [hsub]
    nlinarith [mul_le_mul hj hj hj0 hs0, mul_le_mul_of_nonneg_left hsd hs0]
  have hle := le_sqrt_of_sq_le hsq
  have hpi := pi_pos.ne'
  calc arcsin b - arcsin a = π * (2 / π * d) := by rw [hd]; field_simp
    _ ≤ π * √((b - a) / 2) := mul_le_mul_of_nonneg_left hle pi_pos.le

/-- Content of `arcsin_sub_le`: at `a = 0`, `b = 1` it reads `π / 2 ≤ π √(1/2)`, and the exponent
`1/2` cannot be raised: the left side is not Lipschitz in `b` at `b = 1`. -/
theorem arcsin_sub_le_instance : |arcsin 0 - arcsin 1| ≤ π * √(|(0 : ℝ) - 1| / 2) :=
  arcsin_sub_le (by norm_num) (by norm_num) (by norm_num) le_rfl

/-! ## Lemma D -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma norm_sum_sq_le_card {ι : Type*} (s : Finset ι) (v : ι → H) :
    ‖∑ j ∈ s, v j‖ ^ 2 ≤ #s * ∑ j ∈ s, ‖v j‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq

/-- `∑_j ‖v_j - v̄‖² = ∑_j ‖v_j‖² - n ‖v̄‖²`. -/
lemma var_identity {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → H) :
    ∑ j, ‖v j - mean v‖ ^ 2 = ∑ j, ‖v j‖ ^ 2 - Fintype.card ι * ‖mean v‖ ^ 2 := by
  have h := congrArg RCLike.re (inner_sum_decomp v v)
  rw [map_sum, map_add, re_natCast_mul, map_sum] at h
  simp only [inner_self_eq_norm_sq] at h
  linarith

lemma map_mean {ι : Type*} [Fintype ι] (A : H →ₗ[ℂ] H) (v : ι → H) :
    A (mean v) = mean (fun j => A (v j)) := by
  simp only [mean, map_smul, map_sum]

/-- Minkowski in `ℝⁿ`: `‖Y‖ ≤ ‖X‖ + ‖Y - X‖`. -/
lemma sqrt_sum_sq_le {n : ℕ} (X Y : Fin n → ℝ) :
    √(∑ i, Y i ^ 2) ≤ √(∑ i, X i ^ 2) + √(∑ i, (Y i - X i) ^ 2) := by
  have cs := Real.sum_mul_le_sqrt_mul_sqrt univ X (fun i => Y i - X i)
  have e : ∑ i, Y i ^ 2 = ∑ i, X i ^ 2 + 2 * ∑ i, X i * (Y i - X i) + ∑ i, (Y i - X i) ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h1 : √(∑ i, X i ^ 2) ^ 2 = ∑ i, X i ^ 2 := sq_sqrt (by positivity)
  have h2 : √(∑ i, (Y i - X i) ^ 2) ^ 2 = ∑ i, (Y i - X i) ^ 2 := sq_sqrt (by positivity)
  calc √(∑ i, Y i ^ 2) ≤ √((√(∑ i, X i ^ 2) + √(∑ i, (Y i - X i) ^ 2)) ^ 2) :=
        sqrt_le_sqrt (by nlinarith)
    _ = _ := sqrt_sq (by positivity)

/-- Lemma D. With `p = ‖φ̄‖`, `K (K - 1) s² = ∑_j ‖φ_j - φ̄‖²`, Kraus operators `A_i` and
`∑_i ∑_{j ≠ i} ‖A_i φ_j‖² ≤ K δ`, the end point satisfies `√((K - 1) / K) (p - s) ≤ √δ`. -/
theorem lemmaD {K : ℕ} (hK : 1 < K) (A : Fin K → H →ₗ[ℂ] H)
    (hA : ∀ v, ∑ i, ‖A i v‖ ^ 2 = ‖v‖ ^ 2) (φ : Fin K → H) {s δ : ℝ} (hs0 : 0 ≤ s)
    (hs : (K : ℝ) * (K - 1) * s ^ 2 = ∑ j, ‖φ j - mean φ‖ ^ 2)
    (herr : ∑ i, ∑ j ∈ univ.erase i, ‖A i (φ j)‖ ^ 2 ≤ K * δ) :
    √(((K : ℝ) - 1) / K) * (‖mean φ‖ - s) ≤ √δ := by
  have : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  have hKr : (1 : ℝ) < K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hK1 : (0 : ℝ) < K - 1 := by linarith
  have hK1' := hK1.ne'
  have hc : 0 ≤ ((K : ℝ) - 1) / K := div_nonneg hK1.le hK0.le
  obtain ⟨a, ha⟩ : ∃ a : Fin K → ℝ, ∀ i, a i = ‖A i (φ i)‖ := ⟨_, fun _ => rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Fin K → ℝ, ∀ i, W i = ‖∑ j ∈ univ.erase i, A i (φ j)‖ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Fin K → ℝ, ∀ i, R i = ∑ j ∈ univ.erase i, ‖A i (φ j)‖ ^ 2 :=
    ⟨_, fun _ => rfl⟩
  have ha0 : ∀ i, 0 ≤ a i := fun i => by rw [ha]; exact norm_nonneg _
  have hW0 : ∀ i, 0 ≤ W i := fun i => by rw [hW]; exact norm_nonneg _
  -- `‖∑_{j ≠ i} A_i φ_j‖² ≤ (K - 1) ∑_{j ≠ i} ‖A_i φ_j‖²`
  have hWR : ∀ i, W i ^ 2 ≤ (K - 1) * R i := fun i => by
    have h := norm_sum_sq_le_card (univ.erase i) (fun j => A i (φ j))
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, Nat.cast_sub hK.le,
      Nat.cast_one] at h
    rw [hW, hR]; exact h
  -- `K A_i φ̄ = A_i φ_i + ∑_{j ≠ i} A_i φ_j`
  have hmean : ∀ i, ‖A i (mean φ)‖ = ‖A i (φ i) + ∑ j ∈ univ.erase i, A i (φ j)‖ / K := by
    intro i
    rw [map_mean (A i) φ, mean, ← add_sum_erase _ (fun j => A i (φ j)) (mem_univ i), norm_smul,
      norm_div, norm_one, Fintype.card_fin, Complex.norm_natCast]
    ring
  have hY : ∀ i, ‖A i (mean φ)‖ ≤ (a i + W i) / K := fun i => by
    rw [hmean, ha, hW]; exact div_le_div_of_nonneg_right (norm_add_le _ _) hK0.le
  -- per outcome: `(K - 1) / K · X_i² ≤ ∑_j ‖A_i (φ_j - φ̄)‖²`, `X_i = (a_i - W_i / (K - 1))₊`
  have hX : ∀ i, ((K : ℝ) - 1) / K * max (a i - W i / (K - 1)) 0 ^ 2 ≤
      ∑ j, ‖A i (φ j - mean φ)‖ ^ 2 := by
    intro i
    have hv := var_identity (fun j => A i (φ j))
    rw [← map_mean (A i) φ, Fintype.card_fin] at hv
    have hsplit : ∑ j, ‖A i (φ j)‖ ^ 2 = a i ^ 2 + R i := by
      rw [ha, hR]; exact (add_sum_erase _ _ (mem_univ i)).symm
    simp only [map_sub]
    rw [hv, hsplit]
    have h1 : (K : ℝ) * ‖A i (mean φ)‖ ^ 2 ≤ (a i + W i) ^ 2 / K := by
      have hy := hY i
      have h0 := norm_nonneg (A i (mean φ))
      rw [le_div_iff₀ hK0] at hy
      rw [le_div_iff₀ hK0]
      have := pow_le_pow_left₀ (by positivity) hy 2
      nlinarith [this]
    have h2 : W i ^ 2 / (K - 1) ≤ R i := by rw [div_le_iff₀ hK1]; linarith [hWR i]
    have hid : a i ^ 2 + W i ^ 2 / (K - 1) - (a i + W i) ^ 2 / K =
        ((K : ℝ) - 1) / K * (a i - W i / (K - 1)) ^ 2 := by
      field_simp; ring
    have hXsq : max (a i - W i / (K - 1)) 0 ^ 2 ≤ (a i - W i / (K - 1)) ^ 2 := by
      rcases le_total 0 (a i - W i / (K - 1)) with h | h
      · rw [max_eq_left h]
      · rw [max_eq_right h, sq, zero_mul]; positivity
    nlinarith [mul_le_mul_of_nonneg_left hXsq hc]
  obtain ⟨X, hXd⟩ : ∃ X : Fin K → ℝ, ∀ i, X i = max (a i - W i / (K - 1)) 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y : Fin K → ℝ, ∀ i, Y i = a i + W i := ⟨_, fun _ => rfl⟩
  -- `s ≥ ‖X‖ / K`
  have hsX : √(∑ i, X i ^ 2) / K ≤ s := by
    have hsum : ∑ j, ‖φ j - mean φ‖ ^ 2 = ∑ i, ∑ j, ‖A i (φ j - mean φ)‖ ^ 2 := by
      rw [sum_comm]; exact sum_congr rfl fun j _ => (hA _).symm
    have hge : ((K : ℝ) - 1) / K * ∑ i, X i ^ 2 ≤ (K : ℝ) * (K - 1) * s ^ 2 := by
      rw [hs, hsum, mul_sum]; exact sum_le_sum fun i _ => by rw [hXd]; exact hX i
    have hc' : 0 < ((K : ℝ) - 1) / K := div_pos hK1 hK0
    have e : ((K : ℝ) - 1) / K * (K ^ 2 * s ^ 2) = K * (K - 1) * s ^ 2 := by field_simp
    have h3 : ∑ i, X i ^ 2 ≤ K ^ 2 * s ^ 2 := le_of_mul_le_mul_left (by rw [e]; exact hge) hc'
    rw [div_le_iff₀ hK0]
    calc √(∑ i, X i ^ 2) ≤ √(K ^ 2 * s ^ 2) := sqrt_le_sqrt h3
      _ = K * s := by rw [sqrt_mul (sq_nonneg _), sqrt_sq hK0.le, sqrt_sq hs0]
      _ = s * K := by ring
  -- `p ≤ ‖Y‖ / K`
  have hpY : ‖mean φ‖ ≤ √(∑ i, Y i ^ 2) / K := by
    rw [le_div_iff₀ hK0]
    apply le_sqrt_of_sq_le
    rw [mul_pow, ← hA, sum_mul]
    refine sum_le_sum fun i _ => ?_
    have hy := hY i
    rw [le_div_iff₀ hK0] at hy
    rw [hYd]
    calc ‖A i (mean φ)‖ ^ 2 * (K : ℝ) ^ 2 = (‖A i (mean φ)‖ * K) ^ 2 := by ring
      _ ≤ (a i + W i) ^ 2 := pow_le_pow_left₀ (by positivity) hy 2
  -- `0 ≤ Y_i - X_i ≤ K ε_i`, `ε_i = W_i / (K - 1)`
  have hYX : ∀ i, (Y i - X i) ^ 2 ≤ (K : ℝ) ^ 2 * (W i / (K - 1)) ^ 2 := by
    intro i
    rw [hXd, hYd]
    have hWe : ((K : ℝ) - 1) * (W i / (K - 1)) = W i := mul_div_cancel₀ _ hK1'
    rcases le_total 0 (a i - W i / (K - 1)) with h | h
    · rw [max_eq_left h]
      have : a i + W i - (a i - W i / (K - 1)) = K * (W i / (K - 1)) := by
        linear_combination -hWe
      rw [this, mul_pow]
    · rw [max_eq_right h, sub_zero]
      have hlo : 0 ≤ a i + W i := add_nonneg (ha0 i) (hW0 i)
      have hhi : a i + W i ≤ K * (W i / (K - 1)) := by linarith
      rw [← mul_pow]
      exact pow_le_pow_left₀ hlo hhi 2
  set Q := ∑ i, (W i / (K - 1)) ^ 2 with hQ
  have hD : √(∑ i, (Y i - X i) ^ 2) ≤ K * √Q := by
    calc √(∑ i, (Y i - X i) ^ 2) ≤ √(K ^ 2 * Q) := by
          rw [hQ, mul_sum]; exact sqrt_le_sqrt (sum_le_sum fun i _ => hYX i)
      _ = K * √Q := by rw [sqrt_mul (sq_nonneg _), sqrt_sq hK0.le]
  have hps : ‖mean φ‖ - s ≤ √Q := by
    have hm := sqrt_sum_sq_le X Y
    have : (√(∑ i, Y i ^ 2) - √(∑ i, X i ^ 2)) / K ≤ √Q := by
      rw [div_le_iff₀ hK0]; linarith
    have e : √(∑ i, Y i ^ 2) / K - √(∑ i, X i ^ 2) / K =
        (√(∑ i, Y i ^ 2) - √(∑ i, X i ^ 2)) / K := by ring
    linarith
  -- `Q ≤ K δ / (K - 1)`
  have hQδ : ((K : ℝ) - 1) / K * Q ≤ δ := by
    have hQR : Q ≤ (∑ i, R i) / (K - 1) := by
      rw [hQ, sum_div]
      refine sum_le_sum fun i _ => ?_
      rw [div_pow, div_le_div_iff₀ (by positivity) hK1]
      nlinarith [hWR i]
    have hRδ : ∑ i, R i ≤ K * δ := by simp only [hR]; exact herr
    rw [div_mul_eq_mul_div, div_le_iff₀ hK0]
    calc ((K : ℝ) - 1) * Q ≤ (K - 1) * ((∑ i, R i) / (K - 1)) :=
          mul_le_mul_of_nonneg_left hQR hK1.le
      _ = ∑ i, R i := by field_simp
      _ ≤ K * δ := hRδ
      _ = δ * K := by ring
  calc √(((K : ℝ) - 1) / K) * (‖mean φ‖ - s) ≤ √(((K : ℝ) - 1) / K) * √Q :=
        mul_le_mul_of_nonneg_left hps (sqrt_nonneg _)
    _ = √(((K : ℝ) - 1) / K * Q) := (sqrt_mul hc _).symm
    _ ≤ √δ := sqrt_le_sqrt hQδ

lemma sum_erase_comm {K : ℕ} (G : Fin K → Fin K → ℝ) :
    ∑ i, ∑ j ∈ univ.erase i, G i j = ∑ j, ∑ i ∈ univ.erase j, G i j := by
  simp only [sum_erase_eq_sub (mem_univ _), sum_sub_distrib]
  rw [sum_comm]

/-- The hypothesis of `lemmaD` from the average error. Block `j` holds the states `ψ (j, k)` and
`φ_j` is their mean; the outcome `i` has Kraus operator `A_i`, and the error on input `x` is
`∑_{i ≠ x.1} ‖A_i ψ_x‖²`. If the error averaged over the `N = K b` inputs is at most `δ`, then
`∑_i ∑_{j ≠ i} ‖A_i φ_j‖² ≤ K δ`. -/
theorem lemmaD_herr {K b : ℕ} (hK : 0 < K) (hb : 0 < b) (A : Fin K → H →ₗ[ℂ] H)
    (ψ : Fin K × Fin b → H) {δ : ℝ}
    (herr : 1 / ((K : ℝ) * b) * ∑ x, ∑ i ∈ univ.erase x.1, ‖A i (ψ x)‖ ^ 2 ≤ δ) :
    ∑ i, ∑ j ∈ univ.erase i, ‖A i (mean fun k => ψ (j, k))‖ ^ 2 ≤ K * δ := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hj : ∀ i j, ‖A i (mean fun k => ψ (j, k))‖ ^ 2 ≤
      1 / (b : ℝ) * ∑ k, ‖A i (ψ (j, k))‖ ^ 2 := by
    intro i j
    have h := norm_sum_sq_le_card univ (fun k => A i (ψ (j, k)))
    rw [card_univ, Fintype.card_fin] at h
    rw [mean, map_smul, map_sum, Fintype.card_fin, norm_smul, mul_pow, norm_div, norm_one,
      Complex.norm_natCast]
    calc (1 / (b : ℝ)) ^ 2 * ‖∑ k, A i (ψ (j, k))‖ ^ 2
        ≤ (1 / (b : ℝ)) ^ 2 * (b * ∑ k, ‖A i (ψ (j, k))‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = 1 / (b : ℝ) * ∑ k, ‖A i (ψ (j, k))‖ ^ 2 := by field_simp
  have hS : ∑ x : Fin K × Fin b, ∑ i ∈ univ.erase x.1, ‖A i (ψ x)‖ ^ 2 ≤ K * b * δ := by
    rw [one_div, inv_mul_le_iff₀ (by positivity)] at herr
    exact herr
  calc ∑ i, ∑ j ∈ univ.erase i, ‖A i (mean fun k => ψ (j, k))‖ ^ 2
      ≤ ∑ i, ∑ j ∈ univ.erase i, 1 / (b : ℝ) * ∑ k, ‖A i (ψ (j, k))‖ ^ 2 :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => hj i j
    _ = 1 / (b : ℝ) * ∑ x : Fin K × Fin b, ∑ i ∈ univ.erase x.1, ‖A i (ψ x)‖ ^ 2 := by
        rw [sum_erase_comm (fun i j => 1 / (b : ℝ) * ∑ k, ‖A i (ψ (j, k))‖ ^ 2),
          Fintype.sum_prod_type]
        simp only [mul_sum]
        exact sum_congr rfl fun j _ => sum_comm
    _ ≤ 1 / (b : ℝ) * (K * b * δ) := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = K * δ := by field_simp

/-- Non-vacuity of `lemmaD`: on `ℂ²` the two coordinate projections are Kraus operators of a
measurement, and the orthogonal block means `φ_j = e_j` of an exact algorithm give error `δ = 0`. -/
theorem lemmaD_instance :
    ∃ (A : Fin 2 → EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
      (φ : Fin 2 → EuclideanSpace ℂ (Fin 2)),
      (∀ v, ∑ i, ‖A i v‖ ^ 2 = ‖v‖ ^ 2) ∧
      (∑ i, ∑ j ∈ univ.erase i, ‖A i (φ j)‖ ^ 2 ≤ ((2 : ℕ) : ℝ) * 0) ∧ ∀ j, ‖φ j‖ = 1 := by
  set e : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun i => EuclideanSpace.single i 1 with he
  refine ⟨fun i => (innerₛₗ ℂ (e i)).smulRight (e i), e, fun v => ?_, ?_, fun j => by simp [he]⟩
  · simp only [LinearMap.smulRight_apply, innerₛₗ_apply_apply, norm_smul, he,
      EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.norm_single, norm_one,
      mul_one]
    rw [EuclideanSpace.norm_eq, sq_sqrt (sum_nonneg fun i _ => sq_nonneg _)]
  · have hz : ∀ i j, j ∈ univ.erase i →
        ‖(innerₛₗ ℂ (e i)).smulRight (e i) (e j)‖ ^ 2 = 0 := fun i j hj => by
      have hji : j ≠ i := ne_of_mem_erase hj
      simp [he, EuclideanSpace.inner_single_left, hji.symm]
    rw [sum_eq_zero fun i _ => sum_eq_zero fun j hj => hz i j hj]
    simp

end PartialSearch
