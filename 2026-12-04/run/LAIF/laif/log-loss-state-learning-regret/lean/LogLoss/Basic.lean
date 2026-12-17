import Mathlib

/-!
# Scalar steps of the regret lower bound for online learning of quantum states with log loss

Write `k = d² - 1`.

* `frob_identity`: for a rank-one projector `P` on `ℂ^d`, `tr(((d + 1)P - I)²) = d² + d - 1`.
* `purity_ge`: eigenvalues summing to one have `∑ λ² ≥ 1/d`.
* `second_moment`: `(d² + d - 1 - tr ρ²)/T ≤ (d + 1) k/(d T)`.
* `mi_identity`: `log V - (k/2) log(2πe (d + 1)/(d T)) = (k/2) log T - c_d`.
* `threshold`: `T ≥ (2.47 d³)^{1+δ}` gives `log(T/(2.47 d³)) ≥ (δ/(1 + δ)) log T`.
* `C2_bound`: `c_2 < (3/2) log(2.47 · 2³)`, that is `C_2 < 2.47`.
-/

open Real Finset Matrix

namespace LogLoss

/-- `tr(((d + 1)P - I)²) = d² + d - 1` for an idempotent `P` with trace one on `ℂ^d`. -/
theorem frob_identity {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ) (hP : P * P = P) (htr : P.trace = 1) :
    (((d + 1 : ℂ) • P - 1) * ((d + 1 : ℂ) • P - 1)).trace = (d : ℂ) ^ 2 + d - 1 := by
  have e : ((d + 1 : ℂ) • P - 1) * ((d + 1 : ℂ) • P - 1) =
      ((d + 1 : ℂ) ^ 2 - 2 * (d + 1)) • P + 1 := by
    simp only [sub_mul, mul_sub, smul_mul_smul_comm, hP, smul_mul_assoc, mul_smul_comm, mul_one,
      one_mul]
    module
  rw [e, trace_add, trace_smul, htr, trace_one, Fintype.card_fin, smul_eq_mul, mul_one]
  ring

/-- Purity: `∑ λ = 1` over `d` eigenvalues gives `∑ λ² ≥ 1/d`. -/
theorem purity_ge {ι : Type*} [Fintype ι] [Nonempty ι] (l : ι → ℝ) (h1 : ∑ i, l i = 1) :
    1 / (Fintype.card ι : ℝ) ≤ ∑ i, l i ^ 2 := by
  have h := sq_sum_div_le_sum_sq_div (Finset.univ : Finset ι) l (g := fun _ => (1 : ℝ))
    (fun _ _ => one_pos)
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, div_one, one_pow] at h
  exact h

/-- The second moment of linear inversion: `(d² + d - 1 - p)/T ≤ (d + 1)(d² - 1)/(d T)` for `p ≥ 1/d`. -/
theorem second_moment {d T p : ℝ} (hd : 0 < d) (hT : 0 < T) (hp : 1 / d ≤ p) :
    (d ^ 2 + d - 1 - p) / T ≤ (d + 1) * (d ^ 2 - 1) / (d * T) := by
  have e : (d + 1) * (d ^ 2 - 1) / (d * T) = (d ^ 2 + d - 1 - 1 / d) / T := by field_simp; ring
  rw [e]
  apply div_le_div_of_nonneg_right _ hT.le
  linarith

/-- `log V - (k/2) log(2πe(d + 1)/(dT)) = (k/2) log T - c_d` with
`c_d = (k/2) log(2πe(d + 1)/d) - log V`. -/
theorem mi_identity {d T V k : ℝ} (hd : 0 < d) (hT : 0 < T) :
    log V - k / 2 * log (2 * π * exp 1 * (d + 1) / (d * T)) =
      k / 2 * log T - (k / 2 * log (2 * π * exp 1 * (d + 1) / d) - log V) := by
  have e : 2 * π * exp 1 * (d + 1) / (d * T) = (2 * π * exp 1 * (d + 1) / d) / T := by
    field_simp
  rw [e, log_div (by positivity) hT.ne']
  ring

/-- `T ≥ (2.47 d³)^{1+δ}` gives `log(T/(2.47 d³)) ≥ (δ/(1 + δ)) log T`. -/
theorem threshold {d T δ : ℝ} (hd : 0 < d) (hδ : 0 < δ) (hT : (2.47 * d ^ 3) ^ (1 + δ) ≤ T) :
    δ / (1 + δ) * log T ≤ log (T / (2.47 * d ^ 3)) := by
  have hc : 0 < 2.47 * d ^ 3 := by positivity
  have hT0 : 0 < T := lt_of_lt_of_le (rpow_pos_of_pos hc _) hT
  have hl : (1 + δ) * log (2.47 * d ^ 3) ≤ log T := by
    rw [← log_rpow hc]; exact log_le_log (rpow_pos_of_pos hc _) hT
  rw [log_div hT0.ne' hc.ne', div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith

/-- `C_2 < 2.47`: with `V_2 = √2 · 2π/6` and `c_2 = (3/2) log(2πe · 3/2) - log V_2`,
`c_2 < (3/2) log(2.47 · 2³)`. -/
theorem C2_bound :
    3 / 2 * log (2 * π * exp 1 * (3 / 2)) - log (√2 * (2 * π) / 6) < 3 / 2 * log (2.47 * 2 ^ 3) := by
  have hπ : 0 < π := pi_pos
  have hV : 0 < √2 * (2 * π) / 6 := by positivity
  have hX : 0 < 2 * π * exp 1 * (3 / 2) := by positivity
  -- multiply by 2 and compare `X³/V² < Y³`
  suffices h : 3 * log (2 * π * exp 1 * (3 / 2)) - 2 * log (√2 * (2 * π) / 6) <
      3 * log (2.47 * 2 ^ 3) by linarith
  have l3 : ∀ x : ℝ, 3 * log x = log (x ^ 3) := fun x => by rw [log_pow]; norm_num
  have l2 : ∀ x : ℝ, 2 * log x = log (x ^ 2) := fun x => by rw [log_pow]; norm_num
  rw [l3, l3, l2, ← log_div (by positivity) (by positivity)]
  apply log_lt_log (by positivity)
  have hs : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have e : (2 * π * exp 1 * (3 / 2)) ^ 3 / (√2 * (2 * π) / 6) ^ 2 = 243 / 2 * π * exp 1 ^ 3 := by
    field_simp
    rw [hs]; norm_num
  rw [e]
  have h1 : π < 3.1416 := pi_lt_d4
  have h2 : exp 1 ^ 3 < 2.7182818286 ^ 3 :=
    pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos 1).le (by norm_num)
  have h3 : 0 < exp 1 ^ 3 := by positivity
  calc 243 / 2 * π * exp 1 ^ 3 < 243 / 2 * 3.1416 * 2.7182818286 ^ 3 := by
        have := mul_lt_mul h1 h2.le h3 (by norm_num)
        nlinarith
    _ < (2.47 * 2 ^ 3) ^ 3 := by norm_num

/-! ## Non-vacuity -/

/-- `purity_ge` is attained by the uniform weights, so the bound `1/d` is sharp. -/
theorem purity_tight (d : ℕ) [NeZero d] :
    ∑ _i : Fin d, (1 / (d : ℝ)) ^ 2 = 1 / (Fintype.card (Fin d) : ℝ) := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  simp [Finset.sum_const, Fintype.card_fin]
  field_simp

/-- The hypotheses of `threshold` hold, for `d = 1`, `δ = 1`, `T = 2.47²`. -/
theorem threshold_hyps_sat : ∃ d T δ : ℝ, 0 < d ∧ 0 < δ ∧ (2.47 * d ^ 3) ^ (1 + δ) ≤ T :=
  ⟨1, (2.47 * 1 ^ 3) ^ ((1 : ℝ) + 1), 1, by norm_num, by norm_num, le_rfl⟩

end LogLoss
