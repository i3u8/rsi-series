import Mathlib

/-!
# Scalar steps of the instance-dependent closeness tester

Notation of the README of `instance-dependent-closeness-testing`: `δ₀ = ε/m²` is the threshold of a pair of
buckets, `w_ρ, w_σ` are the masses of the two states in the span `U` of a pair, `W` is the planned scale of the
conditional test, `D_a` the dimension and `w_a` the mass of bucket `a`, `μ` and `λ` the sorted spectra of the
estimate and of the state.

* `skip_sound`: the skip rule of Step 2.
* `witness_gap`: the conditional gap `3δ₀/(8W)` of Step 2.
* `pair_cost`: `r (w_a + w_b) ≤ 2 D_a w_a` for `r ≤ D_a` and `w_b ≤ w_a` (Step 3).
* `sum_sqrt_le`: `∑ √x ≤ √(|S| ∑ x)`; used for the tail of `σ*` (Step 4).
* `sqrt_perturb`: `∑ √μ ≤ ∑ √λ + (|S|³ ∑ (μ − λ)²)^{1/4}` (Step 4).
* `sum_three_halves`: `∑ D^{3/2} ≤ (∑ D)^{3/2}`.
* `bucket_sq`: `D² λ ≤ 2 (∑ √μ)²` for `D` eigenvalues in `(λ/2, λ]`.
* `learning_balance`: `d²/(√C ε²) ≤ u²` when `u³ = d²/ε²` and `u ≤ √C`.
-/

open Real Finset

namespace InstClose

variable {ι : Type*}

/-- Skip rule: weight estimates within `δ/16`, within `δ/8` of each other, `ŵ_σ < δ/4` and
`Δ ≤ w_ρ + w_σ` give `Δ < δ`. -/
theorem skip_sound {δ wr ws hr hs Δ : ℝ} (hδ : 0 < δ) (er : |hr - wr| ≤ δ / 16)
    (es : |hs - ws| ≤ δ / 16) (hdiff : |hr - hs| ≤ δ / 8) (hskip : hs < δ / 4)
    (hΔ : Δ ≤ wr + ws) : Δ < δ := by
  rw [abs_le] at er es hdiff
  linarith [er.1, er.2, es.1, es.2, hdiff.1, hdiff.2]

/-- Conditional gap: with `δ₀ ≤ δ`, `|w_ρ − w_σ| ≤ δ₀/4` and `w_ρ ≤ 2W`,
`(δ − |w_ρ − w_σ|)/w_ρ ≥ 3δ₀/(8W)`. -/
theorem witness_gap {δ0 δ wr ws W : ℝ} (h0 : 0 < δ0) (hδ : δ0 ≤ δ) (hw : |wr - ws| ≤ δ0 / 4)
    (hwr : 0 < wr) (hW : wr ≤ 2 * W) : 3 * δ0 / (8 * W) ≤ (δ - |wr - ws|) / wr := by
  have hW0 : 0 < W := by linarith
  rw [div_le_div_iff₀ (by positivity) hwr]
  have h1 : 3 * δ0 / 4 ≤ δ - |wr - ws| := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hW (by linarith : (0 : ℝ) ≤ 3 * δ0),
    mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 8 * W)]

/-- Cost of a pair: `r (w_a + w_b) ≤ 2 D_a w_a` when `r ≤ D_a` and `0 ≤ w_b ≤ w_a`. -/
theorem pair_cost {r Da wa wb : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ Da) (hb0 : 0 ≤ wb) (hab : wb ≤ wa) :
    r * (wa + wb) ≤ 2 * Da * wa := by
  nlinarith [mul_le_mul hr (le_refl (wa + wb)) (by linarith) (by linarith)]

/-- Cauchy-Schwarz for square roots: `∑ √x ≤ √(|S| ∑ x)`. -/
theorem sum_sqrt_le (S : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ S, 0 ≤ x i) :
    ∑ i ∈ S, √(x i) ≤ √((S.card : ℝ) * ∑ i ∈ S, x i) := by
  have h0 : 0 ≤ ∑ i ∈ S, √(x i) := sum_nonneg fun i _ => sqrt_nonneg _
  have hcs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => √(x i))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsq : ∑ i ∈ S, √(x i) ^ 2 = ∑ i ∈ S, x i :=
    sum_congr rfl fun i hi => sq_sqrt (hx i hi)
  rw [hsq] at hcs
  calc ∑ i ∈ S, √(x i) = √((∑ i ∈ S, √(x i)) ^ 2) := (sqrt_sq h0).symm
    _ ≤ √((S.card : ℝ) * ∑ i ∈ S, x i) := sqrt_le_sqrt hcs

/-- Perturbation of square roots of spectra:
`∑ √μ ≤ ∑ √λ + √(√(|S|³ ∑ (μ − λ)²))` for non-negative `λ`. -/
theorem sqrt_perturb (S : Finset ι) (μ lam : ι → ℝ) (hl : ∀ i ∈ S, 0 ≤ lam i) :
    ∑ i ∈ S, √(μ i) ≤ ∑ i ∈ S, √(lam i)
      + √(√((S.card : ℝ) ^ 3 * ∑ i ∈ S, (μ i - lam i) ^ 2)) := by
  set n : ℝ := (S.card : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  -- pointwise: √μ ≤ √λ + √|μ − λ|
  have hpt : ∀ i ∈ S, √(μ i) ≤ √(lam i) + √|μ i - lam i| := by
    intro i hi
    calc √(μ i) ≤ √(lam i + |μ i - lam i|) :=
          sqrt_le_sqrt (by linarith [le_abs_self (μ i - lam i)])
      _ ≤ √(lam i) + √|μ i - lam i| := by
          rw [sqrt_le_left (by positivity)]
          nlinarith [sq_sqrt (hl i hi), sq_sqrt (abs_nonneg (μ i - lam i)),
            mul_nonneg (sqrt_nonneg (lam i)) (sqrt_nonneg |μ i - lam i|)]
  have h1 := sum_le_sum hpt
  rw [sum_add_distrib] at h1
  -- ∑ √|μ − λ| ≤ √(n ∑ |μ − λ|) ≤ √(n √(n q)) = √√(n³ q)
  have h2 := sum_sqrt_le S (fun i => |μ i - lam i|) fun i _ => abs_nonneg _
  have h3 := sum_sqrt_le S (fun i => (μ i - lam i) ^ 2) fun i _ => sq_nonneg _
  have habs : ∑ i ∈ S, |μ i - lam i| = ∑ i ∈ S, √((μ i - lam i) ^ 2) :=
    sum_congr rfl fun i _ => (sqrt_sq_eq_abs _).symm
  have hq : 0 ≤ ∑ i ∈ S, (μ i - lam i) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have h4 : n * ∑ i ∈ S, |μ i - lam i| ≤ √(n ^ 3 * ∑ i ∈ S, (μ i - lam i) ^ 2) := by
    rw [habs]
    calc n * ∑ i ∈ S, √((μ i - lam i) ^ 2)
        ≤ n * √(n * ∑ i ∈ S, (μ i - lam i) ^ 2) := mul_le_mul_of_nonneg_left h3 hn
      _ = √(n ^ 3 * ∑ i ∈ S, (μ i - lam i) ^ 2) := by
          rw [show n ^ 3 * ∑ i ∈ S, (μ i - lam i) ^ 2
              = n ^ 2 * (n * ∑ i ∈ S, (μ i - lam i) ^ 2) by ring,
            sqrt_mul (sq_nonneg n) (n * ∑ i ∈ S, (μ i - lam i) ^ 2), sqrt_sq hn]
  have h5 : ∑ i ∈ S, √|μ i - lam i| ≤ √(√(n ^ 3 * ∑ i ∈ S, (μ i - lam i) ^ 2)) :=
    h2.trans (sqrt_le_sqrt h4)
  linarith

/-- `∑ D √D ≤ (∑ D) √(∑ D)` for non-negative `D`. -/
theorem sum_three_halves (S : Finset ι) (D : ι → ℝ) (hD : ∀ i ∈ S, 0 ≤ D i) :
    ∑ i ∈ S, D i * √(D i) ≤ (∑ i ∈ S, D i) * √(∑ i ∈ S, D i) := by
  rw [sum_mul]
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) (hD i hi)
  exact single_le_sum hD hi

/-- A bucket of level `λ` (eigenvalues in `(λ/2, λ]`) has `|S|² λ ≤ 2 (∑ √μ)²`. -/
theorem bucket_sq (S : Finset ι) (μ : ι → ℝ) (lam : ℝ) (hl : 0 ≤ lam)
    (h : ∀ i ∈ S, lam / 2 < μ i ∧ μ i ≤ lam) :
    (S.card : ℝ) ^ 2 * lam ≤ 2 * (∑ i ∈ S, √(μ i)) ^ 2 := by
  have hpt : ∀ i ∈ S, √(lam / 2) ≤ √(μ i) := fun i hi => sqrt_le_sqrt (h i hi).1.le
  have hs : (S.card : ℝ) * √(lam / 2) ≤ ∑ i ∈ S, √(μ i) := by
    have := sum_le_sum hpt
    simpa [sum_const, nsmul_eq_mul] using this
  have h0 : 0 ≤ (S.card : ℝ) * √(lam / 2) := by positivity
  have hsq := pow_le_pow_left₀ h0 hs 2
  rw [mul_pow, sq_sqrt (by linarith)] at hsq
  linarith

/-- Balancing the learning step: if `u³ = d²/ε²` and `u ≤ √C` then `d²/(√C ε²) ≤ u²`. -/
theorem learning_balance {u C d ε : ℝ} (hu : 0 < u) (h3 : u ^ 3 = d ^ 2 / ε ^ 2)
    (hC : u ≤ √C) : d ^ 2 / (√C * ε ^ 2) ≤ u ^ 2 := by
  have hC0 : 0 < √C := lt_of_lt_of_le hu hC
  rw [div_mul_eq_div_div_swap, div_le_iff₀ hC0]
  rw [show d ^ 2 / ε ^ 2 = u ^ 3 from h3.symm]
  nlinarith [mul_le_mul_of_nonneg_left hC (by positivity : (0 : ℝ) ≤ u ^ 2)]

/-- `(x + y + z)² ≤ 3 (x² + y² + z²)` (Step 4). -/
theorem three_sq (x y z : ℝ) : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]

/-! ## Non-vacuity -/

/-- The hypotheses of `skip_sound` can hold, with `Δ` close to the threshold. -/
theorem skip_sound_sat : ∃ δ wr ws hr hs Δ : ℝ, 0 < δ ∧ |hr - wr| ≤ δ / 16 ∧
    |hs - ws| ≤ δ / 16 ∧ |hr - hs| ≤ δ / 8 ∧ hs < δ / 4 ∧ Δ ≤ wr + ws ∧ δ / 2 ≤ Δ := by
  refine ⟨16, 13 / 2, 9 / 2, 11 / 2, 7 / 2, 11, by norm_num, ?_, ?_, ?_, by norm_num, by norm_num,
    by norm_num⟩ <;> norm_num [abs_le]

/-- The hypotheses of `witness_gap` can hold, with the conclusion an equality. -/
theorem witness_gap_sat : ∃ δ0 δ wr ws W : ℝ, 0 < δ0 ∧ δ0 ≤ δ ∧ |wr - ws| ≤ δ0 / 4 ∧
    0 < wr ∧ wr ≤ 2 * W ∧ 3 * δ0 / (8 * W) = (δ - |wr - ws|) / wr := by
  refine ⟨4, 4, 2, 1, 1, by norm_num, le_refl _, ?_, by norm_num, by norm_num, ?_⟩ <;>
    norm_num [abs_of_pos]

/-- `pair_cost` is tight: its hypotheses hold with equality in the conclusion. -/
theorem pair_cost_tight : ∃ r Da wa wb : ℝ, 0 ≤ r ∧ r ≤ Da ∧ 0 ≤ wb ∧ wb ≤ wa ∧
    r * (wa + wb) = 2 * Da * wa :=
  ⟨1, 1, 1, 1, by norm_num, le_refl _, by norm_num, le_refl _, by norm_num⟩

/-- The perturbation term of `sqrt_perturb` is needed: `√1 ≤ √0` fails. -/
theorem sqrt_perturb_content : ¬ (√(1 : ℝ) ≤ √0) := by simp

end InstClose
