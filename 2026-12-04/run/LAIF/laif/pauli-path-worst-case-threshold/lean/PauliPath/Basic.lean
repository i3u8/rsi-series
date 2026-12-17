import Mathlib

/-!
# Steps of the exact failure threshold of path truncation on majority circuits

* `threshold_root`, `p_star_bounds`: `t = (√17 - 3)/2` solves `(3/2)t + t²/2 = 1`, so
  `Ĝ₃(z) = 1` at `z² = t`, and `0.2505 < 1 - √t < 0.2507`; `old_threshold`: `1 - √(2/3) < 0.1836`.
* `I_pow_odd`: `i^{1 + j} = -(-1)^{(j - 1)/2}` for odd `j = 2m + 1`.
* `pigeon`: nonnegative terms over `N` indices have one at least their sum over `N`.
* `half_tail`: `|a - b| ≥ c` gives `|a| ≥ c/2` or `|b| ≥ c/2`.
* `tail_le`: for `0 < r ≤ 1` and weights `w > ℓ`, `∑ a_w r^w ≤ r^ℓ ∑ a_w` with `a_w ≥ 0`.
* `central_binom_sq`: `16^m ≤ 4m · C(2m, m)²`, that is `C(2m, m)/4^m ≥ 1/(2√m)`.
* `level_one`: `((2m + 1) C(2m, m)/4^m)² ≥ (2m + 1)/2`, the bound `≥ √(k/2)` on the first level.
* `every_rate`: `k > 2 z^{-4}` gives `z² √(k/2) > 1`.
-/

open Real Finset

namespace PauliPath

/-- `t = (√17 - 3)/2` solves `(3/2) t + t²/2 = 1`. -/
theorem threshold_root : 3 / 2 * ((√17 - 3) / 2) + ((√17 - 3) / 2) ^ 2 / 2 = 1 := by
  have h : √17 ^ 2 = 17 := sq_sqrt (by norm_num)
  nlinarith [h]

/-- `0.2505 < p* = 1 - √((√17 - 3)/2) < 0.2507`. -/
theorem p_star_bounds :
    0.2505 < 1 - √((√17 - 3) / 2) ∧ 1 - √((√17 - 3) / 2) < 0.2507 := by
  have h17a : (4.1231056 : ℝ) ≤ √17 := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h17b : √17 ≤ (4.1231057 : ℝ) := by rw [sqrt_le_left (by norm_num)]; norm_num
  constructor
  · have : √((√17 - 3) / 2) < 0.7495 := by
      rw [sqrt_lt' (by norm_num)]; nlinarith
    linarith
  · have : 0.7493 < √((√17 - 3) / 2) := by
      rw [lt_sqrt (by norm_num)]; nlinarith
    linarith

/-- The earlier threshold `1 - √(2/3)` is below `0.1836`. -/
theorem old_threshold : 1 - √(2 / 3) < 0.1836 := by
  have : (0.8164 : ℝ) < √(2 / 3) := by rw [lt_sqrt (by norm_num)]; norm_num
  linarith

/-- `i^{1 + j} = -(-1)^m` for `j = 2m + 1`. -/
theorem I_pow_odd (m : ℕ) : Complex.I ^ (1 + (2 * m + 1)) = -(-1) ^ m := by
  rw [show 1 + (2 * m + 1) = 2 * (m + 1) by ring, pow_mul, Complex.I_sq, pow_succ]
  ring

/-- Pigeonhole: some term is at least the sum over the number of terms. -/
theorem pigeon {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (a : ι → ℝ) :
    ∃ i ∈ s, (∑ j ∈ s, a j) / s.card ≤ a i := by
  by_contra h
  push Not at h
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have : ∑ j ∈ s, a j < ∑ _j ∈ s, (∑ j ∈ s, a j) / s.card := Finset.sum_lt_sum_of_nonempty hs h
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc.ne'] at this
  exact lt_irrefl _ this

/-- `|a - b| ≥ c` gives `|a| ≥ c/2` or `|b| ≥ c/2`. -/
theorem half_tail {a b c : ℝ} (h : c ≤ |a - b|) : c / 2 ≤ |a| ∨ c / 2 ≤ |b| := by
  by_contra hn
  push Not at hn
  have := abs_sub a b
  linarith [hn.1, hn.2]

/-- `∑_{w ∈ s} a_w r^w ≤ r^ℓ ∑_{w ∈ s} a_w` for `0 ≤ r ≤ 1`, `a ≥ 0` and all `w ∈ s` above `ℓ`. -/
theorem tail_le (s : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ w ∈ s, 0 ≤ a w) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (ℓ : ℕ) (hs : ∀ w ∈ s, ℓ < w) :
    ∑ w ∈ s, a w * r ^ w ≤ r ^ ℓ * ∑ w ∈ s, a w := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun w hw => ?_)
  rw [mul_comm (r ^ ℓ)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1 (hs w hw).le) (ha w hw)

/-- `16^m ≤ 4m · C(2m, m)²` for `m ≥ 1`, that is `C(2m, m)/4^m ≥ 1/(2√m)`. -/
theorem central_binom_sq (m : ℕ) (hm : 1 ≤ m) :
    (16 : ℝ) ^ m ≤ 4 * m * (Nat.centralBinom m : ℝ) ^ 2 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [Nat.centralBinom, Nat.choose]
  | succ m hm ih =>
    have hrec : ((m + 1 : ℕ) : ℝ) * Nat.centralBinom (m + 1) = 2 * (2 * m + 1) * Nat.centralBinom m := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    set c := (Nat.centralBinom m : ℝ)
    set c' := (Nat.centralBinom (m + 1) : ℝ)
    push_cast at hrec ⊢
    have hc' : c' = 2 * (2 * m + 1) * c / (m + 1) := by
      rw [eq_div_iff (by positivity)]; linarith
    rw [hc', pow_succ]
    have hpos : (0 : ℝ) < m + 1 := by positivity
    rw [show 4 * ((m : ℝ) + 1) * (2 * (2 * m + 1) * c / (m + 1)) ^ 2 =
      16 * (2 * m + 1) ^ 2 * c ^ 2 / (m + 1) by field_simp; ring]
    rw [le_div_iff₀ hpos]
    have key : 16 ^ m * 16 * (m + 1) * (4 * m) ≤ 16 * (2 * m + 1) ^ 2 * (4 * m * c ^ 2) := by
      have h1 : (4 * (m : ℝ) * (m + 1)) ≤ (2 * m + 1) ^ 2 := by nlinarith
      have h16 : (0 : ℝ) ≤ 16 ^ m := by positivity
      nlinarith [mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ 16 * (2 * m + 1) ^ 2),
        mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 16 * 16 ^ m)]
    have h4m : (0 : ℝ) < 4 * m := by positivity
    nlinarith

/-- The first level of majority on `k = 2m + 1` bits: `((2m + 1) C(2m, m)/4^m)² ≥ (2m + 1)/2`. -/
theorem level_one (m : ℕ) :
    (2 * m + 1 : ℝ) / 2 ≤ ((2 * m + 1) * Nat.centralBinom m / 4 ^ m) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; norm_num
  · have hb := central_binom_sq m h
    have hm : (1 : ℝ) ≤ m := by exact_mod_cast h
    have h4 : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
    have e : ((4 : ℝ) ^ m) ^ 2 = 16 ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [div_pow, le_div_iff₀ (by positivity), e, mul_pow]
    have : (2 * m + 1 : ℝ) / 2 * 16 ^ m * (4 * m) ≤ (2 * m + 1) ^ 2 * (4 * m * (Nat.centralBinom m : ℝ) ^ 2) := by
      have hk : (2 * m + 1 : ℝ) / 2 * (4 * m) ≤ (2 * m + 1) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ (2 * m + 1) ^ 2),
        mul_le_mul_of_nonneg_right hk (by positivity : (0 : ℝ) ≤ 16 ^ m)]
    nlinarith [sq_nonneg ((Nat.centralBinom m : ℝ)), (by positivity : (0 : ℝ) < 4 * m)]

/-- `k > 2 z^{-4}` gives `z² √(k/2) > 1`. -/
theorem every_rate {z k : ℝ} (hz : 0 < z) (hk : 2 / z ^ 4 < k) : 1 < z ^ 2 * √(k / 2) := by
  have hz4 : 0 < z ^ 4 := by positivity
  have hk2 : 1 / z ^ 4 < k / 2 := by
    rw [div_lt_div_iff₀ hz4 (by norm_num)]; rw [div_lt_iff₀ hz4] at hk; linarith
  have hs : 1 / z ^ 2 < √(k / 2) := by
    rw [lt_sqrt (by positivity), div_pow, one_pow, ← pow_mul]; simpa using hk2
  rw [div_lt_iff₀ (by positivity)] at hs
  linarith

/-! ## Non-vacuity -/

/-- `tail_le` is used with a strict cut: for `s = {1}`, `ℓ = 0`, `r = 1/2`, `a = 1` the bound is
`1/2 ≤ 1`, strict. -/
theorem tail_le_strict : ∑ w ∈ ({1} : Finset ℕ), (1 : ℝ) * (1 / 2) ^ w < (1 / 2) ^ 0 * ∑ w ∈ ({1} : Finset ℕ), (1 : ℝ) := by
  norm_num

/-- `central_binom_sq` is tight at `m = 1`: `16 = 4 · 1 · 2²`. -/
theorem central_binom_tight : (16 : ℝ) ^ 1 = 4 * 1 * (Nat.centralBinom 1 : ℝ) ^ 2 := by
  norm_num [Nat.centralBinom, Nat.choose]

/-- `every_rate` needs `k` above the threshold: `z = 1/2`, `k = 2` gives `z²√(k/2) = 1/4 < 1`. -/
theorem every_rate_can_fail : ¬ (1 < (1 / 2 : ℝ) ^ 2 * √(2 / 2)) := by norm_num

end PauliPath
