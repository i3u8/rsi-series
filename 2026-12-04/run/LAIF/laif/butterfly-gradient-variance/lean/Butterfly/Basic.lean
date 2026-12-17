import Mathlib

/-!
# Closed form of the butterfly gradient variance at quarter filling

With `n = 2^K` the variance of Theorem 1 is
`V(K) = 9^K/(18 n⁶) + 4·9^K/(3 n⁷) - 1/(16 n³) - 3/(2 n⁴)`.

* `V_three`, `V_four`, `V_five`: the values `17/131072`, `1085/67108864`, `17255/8589934592`.
* `V_lt_k3`: `V(K) < 1/(64 n²) = k³/n⁵` for `k = n/4` and every `K ≥ 3`.
* `V_lt_k4`: `V(K) < 1/(256 n²) = k⁴/n⁶` for every `K ≥ 5`.
* `uniform_value`: at `k = n/4` the uniform lower bound
  `2(k - 1)²(k/n)(1 - 2k/n)/(n²(n² - 1))` equals `(n/4 - 1)²/(4n²(n² - 1))`.
* `leading_ratio`: `(9^K/(18 n⁶))/(1/(64 n²)) = (32/9) · 9^K/n⁴`.
* `rec_unique`, `geom_rec`: two solutions of a linear recurrence of order `d` that agree on `d`
  consecutive values agree from there on, and `r^K` solves the recurrence when `r` is a root of its
  characteristic polynomial. These are the two facts the certificate of Theorem 1 combines.
* `cos4_moment`: `9/64 = (3/8)²`, the square of `E[cos⁴ θ] = 3/8`.
-/

open Finset

namespace Butterfly

/-- The variance of Theorem 1 as a function of `K`, with `n = 2^K`. -/
def V (K : ℕ) : ℚ :=
  9 ^ K / (18 * (2 ^ K) ^ 6) + 4 * 9 ^ K / (3 * (2 ^ K) ^ 7) - 1 / (16 * (2 ^ K) ^ 3) -
    3 / (2 * (2 ^ K) ^ 4)

theorem V_three : V 3 = 17 / 131072 := by norm_num [V]
theorem V_four : V 4 = 1085 / 67108864 := by norm_num [V]
theorem V_five : V 5 = 17255 / 8589934592 := by norm_num [V]

/-- `20 · 9^K ≤ 16^K` for `K ≥ 6`. -/
theorem nine_sixteen (K : ℕ) (hK : 6 ≤ K) : 20 * 9 ^ K ≤ 16 ^ K := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ K _ ih => rw [pow_succ, pow_succ]; omega

/-- `V(K) < 1/(256 n²)` for `K ≥ 6`. -/
theorem V_lt_k4_six (K : ℕ) (hK : 6 ≤ K) : V K < 1 / (256 * (2 ^ K) ^ 2) := by
  have h := nine_sixteen K hK
  have hq : (20 : ℚ) * 9 ^ K ≤ 16 ^ K := by exact_mod_cast h
  have hn : (64 : ℚ) ≤ 2 ^ K := by
    calc (64 : ℚ) = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hK
  set n : ℚ := 2 ^ K with hn_def
  have h16 : (16 : ℚ) ^ K = n ^ 4 := by rw [hn_def, ← pow_mul, show (16 : ℚ) = 2 ^ 4 by norm_num, ← pow_mul, mul_comm]
  rw [h16] at hq
  set a : ℚ := 9 ^ K
  have hn0 : 0 < n := by linarith
  have ha : 0 ≤ a := by positivity
  unfold V
  rw [← hn_def]
  -- drop the negative terms and use `n ≥ 64`
  have h1 : 4 * a / (3 * n ^ 7) ≤ a / (48 * n ^ 6) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ a * n ^ 6 := by positivity
    nlinarith
  have h2 : 0 < 1 / (16 * n ^ 3) := by positivity
  have h3 : 0 < 3 / (2 * n ^ 4) := by positivity
  have h4 : a / (18 * n ^ 6) + a / (48 * n ^ 6) < 1 / (256 * n ^ 2) := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
    have : 0 < n ^ 6 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hq (le_of_lt (by positivity : (0:ℚ) < n ^ 6 * n ^ 2 * 18 * 48)),
      pow_pos hn0 8, pow_pos hn0 12]
  linarith

/-- `V(K) < 1/(256 n²) = k⁴/n⁶` for every `K ≥ 5`. -/
theorem V_lt_k4 (K : ℕ) (hK : 5 ≤ K) : V K < 1 / (256 * (2 ^ K) ^ 2) := by
  rcases Nat.eq_or_lt_of_le hK with h | h
  · subst h; norm_num [V]
  · exact V_lt_k4_six K h

/-- `V(K) < 1/(64 n²) = k³/n⁵` for every `K ≥ 3`. -/
theorem V_lt_k3 (K : ℕ) (hK : 3 ≤ K) : V K < 1 / (64 * (2 ^ K) ^ 2) := by
  rcases Nat.lt_or_ge K 5 with h | h
  · interval_cases K <;> norm_num [V]
  · have := V_lt_k4 K h
    have : 1 / (256 * ((2 : ℚ) ^ K) ^ 2) < 1 / (64 * (2 ^ K) ^ 2) :=
      one_div_lt_one_div_of_lt (by positivity) (by nlinarith [pow_pos (by norm_num : (0:ℚ) < 2) K])
    linarith

/-- The uniform lower bound at `k = n/4`. -/
theorem uniform_value {n : ℚ} (hn : n ≠ 0) :
    2 * (n / 4 - 1) ^ 2 * ((n / 4) / n) * (1 - 2 * (n / 4) / n) / (n ^ 2 * (n ^ 2 - 1)) =
      (n / 4 - 1) ^ 2 / (4 * n ^ 2 * (n ^ 2 - 1)) := by
  by_cases h1 : n ^ 2 - 1 = 0
  · simp [h1]
  · field_simp; ring

/-- The ratio of the leading term to `1/(64 n²)`: `(32/9) · 9^K/n⁴`. -/
theorem leading_ratio {a n : ℚ} (hn : n ≠ 0) :
    (a / (18 * n ^ 6)) / (1 / (64 * n ^ 2)) = 32 / 9 * (a / n ^ 4) := by
  field_simp; ring

/-- Uniqueness for a linear recurrence of order `d`: two sequences that satisfy
`s (K + d) = ∑_{i<d} c_i s (K + i)` for `K ≥ K₀` and agree on `K₀, …, K₀ + d - 1` agree for all
`K ≥ K₀`. -/
theorem rec_unique (d K₀ : ℕ) (c : ℕ → ℚ) (s t : ℕ → ℚ)
    (hs : ∀ K, K₀ ≤ K → s (K + d) = ∑ i ∈ range d, c i * s (K + i))
    (ht : ∀ K, K₀ ≤ K → t (K + d) = ∑ i ∈ range d, c i * t (K + i))
    (h0 : ∀ i < d, s (K₀ + i) = t (K₀ + i)) : ∀ K, K₀ ≤ K → s K = t K := by
  intro K hK
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    by_cases hlt : K < K₀ + d
    · have := h0 (K - K₀) (by omega)
      rwa [Nat.add_sub_cancel' hK] at this
    · obtain ⟨m, rfl⟩ : ∃ m, K = m + d := ⟨K - d, by omega⟩
      rw [hs m (by omega), ht m (by omega)]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [ih (m + i) (by have := Finset.mem_range.1 hi; omega) (by omega)]

/-- `r^K` solves the recurrence when `r^d = ∑_{i<d} c_i r^i`. -/
theorem geom_rec (d : ℕ) (c : ℕ → ℚ) (r : ℚ) (hr : r ^ d = ∑ i ∈ range d, c i * r ^ i) (K : ℕ) :
    r ^ (K + d) = ∑ i ∈ range d, c i * r ^ (K + i) := by
  rw [pow_add, hr, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [pow_add]; ring

/-- `9/64 = (3/8)²`. -/
theorem cos4_moment : (9 / 64 : ℚ) = (3 / 8) ^ 2 := by norm_num

/-! ## Non-vacuity -/

/-- The variance is positive at `n = 8`, so `V_lt_k3` compares a positive quantity. -/
theorem V_pos_three : 0 < V 3 := by rw [V_three]; norm_num

/-- `V_lt_k4` fails at `K = 4`, so the range `K ≥ 5` is needed. -/
theorem V_k4_fails_four : ¬ V 4 < 1 / (256 * (2 ^ 4) ^ 2) := by norm_num [V]

/-- `rec_unique` needs agreement on `d` values: for `d = 1`, `c = 2`, the sequences `2^K` and
`0` satisfy the recurrence but differ. -/
theorem rec_needs_start :
    (∀ K, (2 : ℚ) ^ (K + 1) = ∑ i ∈ range 1, (fun _ => (2 : ℚ)) i * 2 ^ (K + i)) ∧
      (2 : ℚ) ^ 0 ≠ 0 := by
  refine ⟨fun K => ?_, by norm_num⟩
  simp [pow_succ, mul_comm]

end Butterfly
