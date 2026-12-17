import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Inequalities used in the lower bounds for winner-take-all at every stability time

A group of firing outputs has a binomial size with `m` trials and success probability `μ`. This file contains
the real inequalities behind the two tail bounds, the choice of the constant `Λ = 6 ln (1/ε)`, and the product
bound of the lemma on steps with one firing inhibitor.

* `pow_one_sub_le_exp`: `(1 - μ) ^ m ≤ exp (-(m μ))`, the probability that the group is empty.
* `one_member_le`: `m μ (1 - μ) ^ (m - 1) ≤ m μ exp (-(m μ) / 2)` for `m ≥ 2`, the probability of exactly one
  member.
* `tail_at_Lambda`: `(1 + Λ) exp (-Λ / 2) ≤ ε` for `0 < ε ≤ 1/100` and `Λ = 6 ln (1/ε)`.
* `window_product`: with `ρ = (5/2) l / E`, `ρ ≤ A B`, `A' B' ≤ ρ`, `A' ≤ A` and `B' ≤ B`,
  `((5/2) l / A + E B') ((5/2) l / B + E A') ≤ 10 l E`.
* `tail_at_Lambda_strict`: the left side of `tail_at_Lambda` is positive, so the bound is not met trivially.
-/

namespace WTALowerBound

theorem pow_one_sub_le_exp (μ : ℝ) (m : ℕ) (h1 : μ ≤ 1) :
    (1 - μ) ^ m ≤ Real.exp (-(m * μ)) := by
  have h : (1 - μ) ^ m ≤ Real.exp (-μ) ^ m :=
    pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg μ) m
  have e : Real.exp (-μ) ^ m = Real.exp (-(m * μ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [e] at h
  exact h

theorem one_member_le (μ : ℝ) (m : ℕ) (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (hm : 2 ≤ m) :
    m * μ * (1 - μ) ^ (m - 1) ≤ m * μ * Real.exp (-(m * μ) / 2) := by
  have hp := pow_one_sub_le_exp μ (m - 1) h1
  have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    simp
  have hexp : Real.exp (-(((m - 1 : ℕ) : ℝ) * μ)) ≤ Real.exp (-(m * μ) / 2) := by
    apply Real.exp_le_exp.mpr
    rw [hcast]
    nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ (m : ℝ) - 2)]
  exact mul_le_mul_of_nonneg_left (hp.trans hexp) (mul_nonneg (by positivity) h0)

theorem tail_at_Lambda (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 100) :
    (1 + 6 * Real.log (1 / ε)) * Real.exp (-(6 * Real.log (1 / ε)) / 2) ≤ ε := by
  have hL : Real.log (1 / ε) ≤ 1 / ε - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hLε : Real.log (1 / ε) * ε ≤ 1 - ε := by
    have h := mul_le_mul_of_nonneg_right hL hε.le
    have e : (1 / ε - 1) * ε = 1 - ε := by
      rw [sub_mul, one_mul, one_div, inv_mul_cancel₀ hε.ne']
    rw [e] at h
    exact h
  have hexp : Real.exp (-(6 * Real.log (1 / ε)) / 2) = ε ^ 3 := by
    have e : -(6 * Real.log (1 / ε)) / 2 = ((3 : ℕ) : ℝ) * Real.log ε := by
      rw [one_div, Real.log_inv]
      push_cast
      ring
    rw [e, Real.exp_nat_mul, Real.exp_log hε]
  rw [hexp]
  have h4 : Real.log (1 / ε) * ε * ε ^ 2 ≤ (1 - ε) * ε ^ 2 :=
    mul_le_mul_of_nonneg_right hLε (sq_nonneg ε)
  have h2 : ε ^ 2 ≤ ε / 100 := by nlinarith
  have h3 : 0 ≤ ε ^ 3 := by positivity
  nlinarith [h4, h2, h3]

theorem tail_at_Lambda_strict (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 100) :
    0 < (1 + 6 * Real.log (1 / ε)) * Real.exp (-(6 * Real.log (1 / ε)) / 2) := by
  have hlog : 0 ≤ Real.log (1 / ε) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hε]
    linarith
  exact mul_pos (by linarith) (Real.exp_pos _)

theorem window_product (l E A B A' B' ρ : ℝ) (hl : 0 < l) (hE : 0 < E) (hA : 0 < A) (hB : 0 < B)
    (hA' : A' ≤ A) (hB' : B' ≤ B) (hρ : E * ρ = 5 / 2 * l)
    (hAB : ρ ≤ A * B) (hAB' : A' * B' ≤ ρ) :
    (5 / 2 * l / A + E * B') * (5 / 2 * l / B + E * A') ≤ 10 * l * E := by
  have hlE : 0 ≤ 5 / 2 * l * E := by positivity
  have h : 5 / 2 * l ≤ E * (A * B) := by
    rw [← hρ]
    exact mul_le_mul_of_nonneg_left hAB hE.le
  have key1 : 5 / 2 * l / A * (5 / 2 * l / B) ≤ 5 / 2 * l * E := by
    rw [div_mul_div_comm, div_le_iff₀ (mul_pos hA hB)]
    nlinarith [mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 5 / 2 * l)]
  have key2 : 5 / 2 * l / A * (E * A') ≤ 5 / 2 * l * E := by
    have e : 5 / 2 * l / A * (E * A') = 5 / 2 * l * E * (A' / A) := by ring
    rw [e]
    exact mul_le_of_le_one_right hlE ((div_le_one hA).2 hA')
  have key3 : E * B' * (5 / 2 * l / B) ≤ 5 / 2 * l * E := by
    have e : E * B' * (5 / 2 * l / B) = 5 / 2 * l * E * (B' / B) := by ring
    rw [e]
    exact mul_le_of_le_one_right hlE ((div_le_one hB).2 hB')
  have key4 : E * B' * (E * A') ≤ 5 / 2 * l * E := by
    have h5 : E * (A' * B') ≤ E * ρ := mul_le_mul_of_nonneg_left hAB' hE.le
    nlinarith [mul_le_mul_of_nonneg_left h5 hE.le]
  calc (5 / 2 * l / A + E * B') * (5 / 2 * l / B + E * A')
      = 5 / 2 * l / A * (5 / 2 * l / B) + 5 / 2 * l / A * (E * A') + E * B' * (5 / 2 * l / B)
        + E * B' * (E * A') := by ring
    _ ≤ 10 * l * E := by linarith

end WTALowerBound
