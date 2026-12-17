import Mathlib

/-!
# Scalar steps of the approximation rates of fixed-encoding quantum neural networks

* `log_le_mul_log_two`: `log y ≤ y log 2` for `y > 0`, that is `log₂ y ≤ y`.
* `vc_arith`: if `2^m ≤ 2 (A m/T)^{2T}` (in logarithms), then `m ≤ 2 + 4T log₂(4A)`; with
  `A = 2egU` this is the VC bound `4T log₂(8egU) + 2` of Theorem 1.
* `bump_deriv`, `bump_holder`: with `h = n^{-β}/(2C)`, `h n^a C ≤ 1/2` for `a ≤ β` and
  `h n^β C = 1/2`.
* `grid_size`: for `0 < 2Cε ≤ 2^{-β}` there is an integer `n ≥ 1` with `n^{-β} > 2Cε` and
  `n ≥ (2Cε)^{-1/β}/2`.
* `lambda_bound`: `(∑ |c_k|)² ≤ n ∑ |c_k|²`.
* `tree_angles`: `2^{⌈log₂ n⌉} - 1 < 2n` for `n ≥ 1`.
-/

open Real Finset

namespace QnnApprox

/-- `log y ≤ y log 2` for `y > 0`. -/
theorem log_le_mul_log_two {y : ℝ} (hy : 0 < y) : log y ≤ y * log 2 := by
  have h1 : log y ≤ y / exp 1 := by
    have := log_le_sub_one_of_pos (div_pos hy (exp_pos 1))
    rw [log_div hy.ne' (exp_pos 1).ne', log_exp] at this
    linarith
  have h2 : 1 / exp 1 ≤ log 2 := by
    have he : 2.7 < exp 1 := lt_trans (by norm_num) exp_one_gt_d9
    have hl : 0.6931471803 < log 2 := log_two_gt_d9
    rw [div_le_iff₀ (exp_pos 1)]
    nlinarith
  calc log y ≤ y / exp 1 := h1
    _ = y * (1 / exp 1) := by ring
    _ ≤ y * log 2 := mul_le_mul_of_nonneg_left h2 hy.le

/-- Theorem 1: `m log 2 ≤ log 2 + 2T log(A m/T)` gives `m ≤ 2 + 4T log(4A)/log 2`. -/
theorem vc_arith {m T A : ℝ} (hm : 0 < m) (hT : 0 < T) (hA : 0 < A)
    (h : m * log 2 ≤ log 2 + 2 * T * log (A * m / T)) :
    m ≤ 2 + 4 * T * (log (4 * A) / log 2) := by
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have e : log (A * m / T) = log (4 * A) + log (m / (4 * T)) := by
    rw [← log_mul (by positivity) (by positivity)]
    congr 1; field_simp
  have hy := log_le_mul_log_two (show 0 < m / (4 * T) by positivity)
  have : m / (4 * T) * log 2 * (2 * T) = m / 2 * log 2 := by field_simp; ring
  have key : m / 2 * log 2 ≤ log 2 + 2 * T * log (4 * A) := by
    rw [e] at h; nlinarith
  rw [mul_div_assoc', show 2 + 4 * T * log (4 * A) / log 2 =
    (2 * log 2 + 4 * T * log (4 * A)) / log 2 by field_simp, le_div_iff₀ hl2]
  linarith

/-- Theorem 2: `h n^a C ≤ 1/2` for `h = n^{-β}/(2C)`, `n ≥ 1` and `a ≤ β`. -/
theorem bump_deriv {n C a β : ℝ} (hn : 1 ≤ n) (hC : 0 < C) (ha : a ≤ β) :
    n ^ (-β) / (2 * C) * n ^ a * C ≤ 1 / 2 := by
  have hn0 : 0 < n := by linarith
  have e : n ^ (-β) / (2 * C) * n ^ a * C = n ^ (a - β) / 2 := by
    rw [sub_eq_add_neg, rpow_add hn0]; field_simp
  rw [e]
  have : n ^ (a - β) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hn (by linarith)
  linarith

/-- Theorem 2: `h n^β C = 1/2`. -/
theorem bump_holder {n C β : ℝ} (hn : 0 < n) (hC : 0 < C) :
    n ^ (-β) / (2 * C) * n ^ β * C = 1 / 2 := by
  rw [rpow_neg hn.le]
  have : 0 < n ^ β := rpow_pos_of_pos hn β
  field_simp

/-- Theorem 2: the grid. For `β > 0` and `0 < x ≤ 2^{-β}` (with `x = 2Cε`) there is an integer
`n ≥ 1` with `n^{-β} > x` and `n ≥ x^{-1/β}/2`. -/
theorem grid_size {x β : ℝ} (hβ : 0 < β) (hx : 0 < x) (hxb : x ≤ (2 : ℝ) ^ (-β)) :
    ∃ n : ℕ, 1 ≤ n ∧ x < (n : ℝ) ^ (-β) ∧ x ^ (-1 / β) / 2 ≤ n := by
  set t := x ^ (-1 / β) with ht
  have ht2 : 2 ≤ t := by
    have hl : log x ≤ -β * log 2 := by
      have := log_le_log hx hxb
      rwa [log_rpow (by norm_num)] at this
    rw [ht, rpow_def_of_pos hx, show (2 : ℝ) = exp (log 2) by rw [exp_log (by norm_num)]]
    apply exp_le_exp.2
    rw [show log x * (-1 / β) = -log x / β by ring, le_div_iff₀ hβ]
    linarith
  refine ⟨⌈t⌉₊ - 1, ?_, ?_, ?_⟩
  · have : 2 ≤ ⌈t⌉₊ := by
      have := Nat.le_ceil t; exact_mod_cast (show (2 : ℝ) ≤ ⌈t⌉₊ by linarith)
    omega
  · have hc1 : 1 ≤ ⌈t⌉₊ := by
      have := Nat.le_ceil t; exact_mod_cast (show (1 : ℝ) ≤ ⌈t⌉₊ by linarith)
    have hlt : ((⌈t⌉₊ - 1 : ℕ) : ℝ) < t := by
      rw [Nat.cast_sub hc1, Nat.cast_one]; linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ t)]
    have hpos : (0 : ℝ) < ((⌈t⌉₊ - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hc1, Nat.cast_one]
      have := Nat.le_ceil t; linarith
    have htb : t ^ (-β) = x := by
      rw [ht, ← rpow_mul hx.le]; field_simp; simp
    rw [← htb]
    exact rpow_lt_rpow_of_neg hpos hlt (by linarith)
  · have hc1 : 1 ≤ ⌈t⌉₊ := by
      have := Nat.le_ceil t; exact_mod_cast (show (1 : ℝ) ≤ ⌈t⌉₊ by linarith)
    rw [Nat.cast_sub hc1, Nat.cast_one]
    have := Nat.le_ceil t
    linarith

/-- Theorem 3: `(∑ |c_k|)² ≤ n ∑ |c_k|²`, so `λ ≤ n^{1/2} (∑ |c_k|²)^{1/2}`. -/
theorem lambda_bound {ι : Type*} (s : Finset ι) (c : ι → ℂ) :
    (∑ k ∈ s, ‖c k‖) ^ 2 ≤ s.card * ∑ k ∈ s, ‖c k‖ ^ 2 :=
  sq_sum_le_card_mul_sum_sq

/-- Theorem 3: the tree of rotations has `2^{⌈log₂ n⌉} - 1 < 2n` angles. -/
theorem tree_angles (n : ℕ) (hn : 1 ≤ n) : 2 ^ Nat.clog 2 n - 1 < 2 * n := by
  rcases Nat.lt_or_ge 1 n with h | h
  · have hp := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) h
    have hc : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) h
    have : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n).pred := by
      rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel hc]
    omega
  · have : n = 1 := by omega
    subst this; simp

/-! ## Non-vacuity -/

/-- The hypothesis of `vc_arith` holds for `m = T = A = 1`. -/
theorem vc_arith_hyps_sat : (1 : ℝ) * log 2 ≤ log 2 + 2 * 1 * log (1 * 1 / 1) := by simp

/-- The conclusion of `vc_arith` is not automatic: `m = 100`, `T = A = 1` violates it, so the
hypothesis rules out such `m`. -/
theorem vc_arith_can_fail : ¬ ((100 : ℝ) ≤ 2 + 4 * 1 * (log (4 * 1) / log 2)) := by
  have h4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  rw [mul_one, h4, mul_div_assoc, div_self hl2.ne']
  norm_num

/-- The hypotheses of `grid_size` hold: `β = 1`, `x = 1/4`. -/
theorem grid_size_hyps_sat : ∃ x β : ℝ, 0 < β ∧ 0 < x ∧ x ≤ (2 : ℝ) ^ (-β) :=
  ⟨1 / 4, 1, by norm_num, by norm_num, by rw [rpow_neg_one]; norm_num⟩

end QnnApprox
