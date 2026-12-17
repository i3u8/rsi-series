import Mathlib

/-!
# Scalar steps for the nonadaptive learning base of the ternary family

Throughout `0 < u < 1/2` and `q = 2/(3 - u)`.

* `base_between`: `3/(2(1 + u)) < (3 - u)/2 < 2`, so the base lies strictly between the two bases of
  the earlier bounds.
* `m3`: the sum of the two largest of three numbers.
* `pi1_sum`: the site weights `π₁(X) = π₁(Z) = 1/(3 - u)`, `π₁(Y) = (1 - u)/(3 - u)` sum to one.
* `weights_plus`, `weights_minus`: for both marker outcomes the weights `π₁(·) p(z|·)` have
  `m = 1/(3 - u)`.
* `budget`: `∑_{z ∈ {±1}^L} ∏_l 1/(3 - u) = q^L`.
* `prop2_bounds`: the value `(3 + u)/(1 + u)` of Proposition 2 lies between the bounds of Theorem 1
  for `L = 1`.
* `q_lt_B`: `q < 2(1 + u)/3`, so `q^L` is exponentially smaller than the base of `B_L`.
-/

open Finset

namespace NonadaptBase

/-- The sum of the two largest of three numbers. -/
noncomputable def m3 (x y z : ℝ) : ℝ := max (x + y) (max (x + z) (y + z))

/-- `3/(2(1 + u)) < (3 - u)/2 < 2`. -/
theorem base_between {u : ℝ} (h0 : 0 < u) (h1 : u < 1 / 2) :
    3 / (2 * (1 + u)) < (3 - u) / 2 ∧ (3 - u) / 2 < 2 := by
  constructor
  · rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  · linarith

/-- The site weights sum to one. -/
theorem pi1_sum {u : ℝ} (h1 : u < 1 / 2) : 1 / (3 - u) + (1 - u) / (3 - u) + 1 / (3 - u) = 1 := by
  have h3 : 3 - u ≠ 0 := by linarith
  field_simp
  ring

/-- Marker outcome `+1`: weights `(1 - u)/(2(3 - u))` on `X` and `Y`, `(1 + u)/(2(3 - u))` on
`Z`, with `m = 1/(3 - u)`. -/
theorem weights_plus {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1 / 2) :
    m3 (1 / (3 - u) * ((1 - u) / 2)) ((1 - u) / (3 - u) * (1 / 2)) (1 / (3 - u) * ((1 + u) / 2)) =
      1 / (3 - u) := by
  have h3 : 0 < 3 - u := by linarith
  unfold m3
  have e1 : 1 / (3 - u) * ((1 - u) / 2) + 1 / (3 - u) * ((1 + u) / 2) = 1 / (3 - u) := by
    field_simp; ring
  have e2 : (1 - u) / (3 - u) * (1 / 2) + 1 / (3 - u) * ((1 + u) / 2) = 1 / (3 - u) := by
    field_simp; ring
  have e3 : 1 / (3 - u) * ((1 - u) / 2) + (1 - u) / (3 - u) * (1 / 2) ≤ 1 / (3 - u) := by
    rw [show 1 / (3 - u) * ((1 - u) / 2) + (1 - u) / (3 - u) * (1 / 2) = (1 - u) / (3 - u) by ring]
    exact div_le_div_of_nonneg_right (by linarith) h3.le
  rw [e1, e2, max_self, max_eq_right e3]

/-- Marker outcome `-1`: weights `(1 + u)/(2(3 - u))` on `X`, `(1 - u)/(2(3 - u))` on `Y` and `Z`,
with `m = 1/(3 - u)`. -/
theorem weights_minus {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1 / 2) :
    m3 (1 / (3 - u) * ((1 + u) / 2)) ((1 - u) / (3 - u) * (1 / 2)) (1 / (3 - u) * ((1 - u) / 2)) =
      1 / (3 - u) := by
  have h3 : 0 < 3 - u := by linarith
  unfold m3
  have e1 : 1 / (3 - u) * ((1 + u) / 2) + (1 - u) / (3 - u) * (1 / 2) = 1 / (3 - u) := by
    field_simp; ring
  have e2 : 1 / (3 - u) * ((1 + u) / 2) + 1 / (3 - u) * ((1 - u) / 2) = 1 / (3 - u) := by
    field_simp; ring
  have e3 : (1 - u) / (3 - u) * (1 / 2) + 1 / (3 - u) * ((1 - u) / 2) ≤ 1 / (3 - u) := by
    rw [show (1 - u) / (3 - u) * (1 / 2) + 1 / (3 - u) * ((1 - u) / 2) = (1 - u) / (3 - u) by ring]
    exact div_le_div_of_nonneg_right (by linarith) h3.le
  rw [e1, e2, max_eq_left e3, max_self]

/-- Lemma 4: `∑_{z ∈ {±1}^L} ∏_l 1/(3 - u) = q^L`. -/
theorem budget {u : ℝ} (L : ℕ) :
    ∑ _z : Fin L → Bool, ∏ _l : Fin L, (1 / (3 - u)) = (2 / (3 - u)) ^ L := by
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.sum_const,
    Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  rw [div_pow, div_pow, one_pow]; ring

/-- Proposition 2 lies between the bounds of Theorem 1 for `L = 1`:
`max(3/(1 + u), (3 - u)/2) ≤ (3 + u)/(1 + u) ≤ 2 (3 - u)/2`. -/
theorem prop2_bounds {u : ℝ} (h0 : 0 < u) (h1 : u < 1 / 2) :
    3 / (1 + u) ≤ (3 + u) / (1 + u) ∧ (3 - u) / 2 ≤ (3 + u) / (1 + u) ∧
      (3 + u) / (1 + u) ≤ 2 * ((3 - u) / 2) := by
  have hp : 0 < 1 + u := by linarith
  refine ⟨div_le_div_of_nonneg_right (by linarith) hp.le, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by norm_num) hp]; nlinarith
  · rw [div_le_iff₀ hp]; nlinarith

/-- `q = 2/(3 - u) < 2(1 + u)/3`. -/
theorem q_lt_B {u : ℝ} (h0 : 0 < u) (h1 : u < 1 / 2) : 2 / (3 - u) < 2 * (1 + u) / 3 := by
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith

/-! ## Non-vacuity -/

/-- The hypotheses hold for `u = 1/4`. -/
theorem hyps_sat : ∃ u : ℝ, 0 < u ∧ u < 1 / 2 := ⟨1 / 4, by norm_num, by norm_num⟩

/-- `base_between` fails at `u = 0`: the lower base `3/2` equals `(3 - 0)/2`, so `u > 0` is
needed. -/
theorem base_needs_u : ¬ (3 / (2 * (1 + (0 : ℝ))) < (3 - 0) / 2) := by norm_num

end NonadaptBase
