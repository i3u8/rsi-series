import Mathlib

/-!
# Scalar steps of the ground-state Hamiltonian-learning lower bound on chains

* `quad_branch`: `0 ≤ A ≤ D²/2` and `A ≤ s + A²/D²` give `A ≤ 2s` (Lemma 3).
* `abel`: `∑_{x<n} f(x) c_x = f(0) ∑ c + ∑_{y<n} (f(y + 1) - f(y)) ∑_{y<x<n} c_x`, the summation by
  parts of Lemma 4.
* `profile_steps`: for `f(x) = sin(π(x - 1/2)/n)`, `∑_{1≤y<n} (f(y + 1) - f(y))² ≤ π²/n`.
* `profile_gap`: for `n ≥ 3` some site `x ∈ [1, n]` has `f(x) - f(1) ≥ 1/2`.
* `separation`: `ε(f* - f(1))/(1 + εf*) ≥ ε/3` for `f* ≤ 1`, `f* - f(1) ≥ 1/2`, `f(1) ≥ -1`,
  `0 < ε ≤ 1/2`, and `ε/3 > 2ε/7`.
* `helstrom_step`: `(1 - √(1 - G))/2 ≤ 1/3` gives `G ≤ 8/9`.
* `copies`: `F^N ≤ 8/9`, `1/2 ≤ F ≤ 1` and `1 - F ≤ B` give `N ≥ ln(9/8)/(2B)`.
* `final_form`: with `B = 2π²κε²/(nΔ²)`, `ln(9/8)/(2B) = ln(9/8) nΔ²/(4π²κε²)`.
* `gap_cor2`: `(2 - (1 + ε))/2 ≥ 1/4` for `ε ≤ 1/2`.
-/

open Real Finset

namespace GsLower

/-- Lemma 3, quadratic branch: `0 ≤ A ≤ D²/2` and `A ≤ s + A²/D²` give `A ≤ 2s`. -/
theorem quad_branch {A s D : ℝ} (hD : 0 < D) (hA : 0 ≤ A) (hA2 : A ≤ D ^ 2 / 2)
    (h : A ≤ s + A ^ 2 / D ^ 2) : A ≤ 2 * s := by
  have hD2 : 0 < D ^ 2 := by positivity
  have h1 : A ^ 2 / D ^ 2 ≤ A / 2 := by
    rw [div_le_div_iff₀ hD2 (by norm_num)]; nlinarith
  linarith

/-- Summation by parts. -/
theorem abel (n : ℕ) (f c : ℕ → ℝ) :
    ∑ x ∈ range n, f x * c x =
      f 0 * ∑ x ∈ range n, c x + ∑ y ∈ range n, (f (y + 1) - f y) * ∑ x ∈ Ico (y + 1) n, c x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hI : ∑ y ∈ range n, (f (y + 1) - f y) * ∑ x ∈ Ico (y + 1) (n + 1), c x =
        ∑ y ∈ range n, (f (y + 1) - f y) * ∑ x ∈ Ico (y + 1) n, c x +
          (∑ y ∈ range n, (f (y + 1) - f y)) * c n := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun y hy => ?_)
      rw [Finset.sum_Ico_succ_top (by simpa using hy), mul_add]
    rw [Finset.sum_range_succ (fun x => f x * c x), ih, Finset.sum_range_succ c,
      Finset.sum_range_succ (fun y => (f (y + 1) - f y) * ∑ x ∈ Ico (y + 1) (n + 1), c x), hI,
      Finset.sum_range_sub, Finset.Ico_self, Finset.sum_empty]
    ring

/-- The profile `f(x) = sin(π(x - 1/2)/n)`. -/
noncomputable def prof (n : ℕ) (x : ℝ) : ℝ := sin (π * (x - 1 / 2) / n)

/-- `∑_{1≤y<n} (f(y + 1) - f(y))² ≤ π²/n`. -/
theorem profile_steps (n : ℕ) (hn : 1 ≤ n) :
    ∑ y ∈ Ico 1 n, (prof n (y + 1) - prof n y) ^ 2 ≤ π ^ 2 / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have step : ∀ y : ℝ, (prof n (y + 1) - prof n y) ^ 2 ≤ (π / n) ^ 2 := by
    intro y
    have h := abs_sin_sub_sin_le (π * (y + 1 - 1 / 2) / n) (π * (y - 1 / 2) / n)
    have e : π * (y + 1 - 1 / 2) / n - π * (y - 1 / 2) / n = π / n := by field_simp; ring
    rw [e, abs_of_pos (div_pos pi_pos hn0)] at h
    unfold prof
    calc (sin (π * (y + 1 - 1 / 2) / n) - sin (π * (y - 1 / 2) / n)) ^ 2
        = |sin (π * (y + 1 - 1 / 2) / n) - sin (π * (y - 1 / 2) / n)| ^ 2 := (sq_abs _).symm
      _ ≤ (π / n) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  calc ∑ y ∈ Ico 1 n, (prof n (y + 1) - prof n y) ^ 2 ≤ ∑ _y ∈ Ico 1 n, (π / n) ^ 2 :=
        Finset.sum_le_sum (fun y _ => by exact_mod_cast step y)
    _ = (n - 1 : ℕ) * (π / n) ^ 2 := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ n * (π / n) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.sub_le n 1
    _ = π ^ 2 / n := by field_simp

/-- `f(1) = sin(π/(2n))`. -/
theorem prof_one (n : ℕ) : prof n 1 = sin (π / (2 * n)) := by
  unfold prof; congr 1; ring

/-- For `n ≥ 3` some site `x ∈ [1, n]` has `f(x) - f(1) ≥ 1/2`. -/
theorem profile_gap (n : ℕ) (hn : 3 ≤ n) :
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ 1 / 2 ≤ prof n x - prof n 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hπ := pi_pos
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- `n = 2k`, `k ≥ 2`: `f(k) = cos θ`, `f(1) = sin θ`, `θ = π/(4k) ≤ π/8`
    have hk2 : 2 ≤ k := by omega
    refine ⟨k, by omega, by omega, ?_⟩
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hnk : (n : ℝ) = 2 * k := by rw [hk]; push_cast; ring
    set θ := π / (4 * k) with hθ
    have e1 : prof n k = cos θ := by
      unfold prof; rw [hnk, ← sin_pi_div_two_sub]; congr 1; rw [hθ]; field_simp; ring
    have e2 : prof n 1 = sin θ := by rw [prof_one, hnk, hθ]; congr 1; ring
    have hθ0 : 0 ≤ θ := by positivity
    have hθ1 : θ ≤ 0.3927 := by
      rw [hθ, div_le_iff₀ (by positivity)]; nlinarith [pi_lt_d4]
    rw [e1, e2]
    nlinarith [one_sub_sq_div_two_le_cos (x := θ), sin_le hθ0]
  · -- `n = 2k + 1`, `k ≥ 1`: `f(k + 1) = 1`, `f(1) = sin(π/(2n)) ≤ sin(π/6)`
    refine ⟨k + 1, by omega, by omega, ?_⟩
    have hnk : (n : ℝ) = 2 * k + 1 := by rw [hk]; push_cast; ring
    have e1 : prof n ((k + 1 : ℕ) : ℝ) = 1 := by
      unfold prof; rw [hnk]; push_cast
      rw [show π * ((k : ℝ) + 1 - 1 / 2) / (2 * k + 1) = π / 2 by field_simp; ring, sin_pi_div_two]
    have hle : sin (π / (2 * n)) ≤ 1 / 2 := by
      rw [← sin_pi_div_six]
      apply sin_le_sin_of_le_of_le_pi_div_two
      · have : 0 ≤ π / (2 * n) := by positivity
        linarith
      · linarith
      · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
    rw [e1, prof_one]
    linarith

/-- The two normalized weight vectors differ by at least `ε/3` at site 1. -/
theorem separation {ε fs f1 : ℝ} (he : 0 < ε) (he2 : ε ≤ 1 / 2) (hfs : fs ≤ 1)
    (hgap : 1 / 2 ≤ fs - f1) (hf1 : -1 ≤ f1) :
    ε / 3 ≤ ε * (fs - f1) / (1 + ε * fs) ∧ 2 * (ε / 7) < ε / 3 := by
  have hden : 0 < 1 + ε * fs := by nlinarith
  refine ⟨?_, by linarith⟩
  rw [le_div_iff₀ hden]
  have h1 := mul_le_mul_of_nonneg_left hfs he.le
  have h2 := mul_le_mul_of_nonneg_left hgap he.le
  nlinarith

/-- Error probability `(1 - √(1 - G))/2 ≤ 1/3` gives `G ≤ 8/9`. -/
theorem helstrom_step {G : ℝ} (h : (1 - √(1 - G)) / 2 ≤ 1 / 3) : G ≤ 8 / 9 := by
  have hs : 1 / 3 ≤ √(1 - G) := by linarith
  have hpos : 0 < 1 - G := by
    by_contra hc; push Not at hc
    rw [sqrt_eq_zero'.2 hc] at hs; linarith
  have := (le_sqrt (by norm_num) hpos.le).1 hs
  linarith

/-- `F^N ≤ 8/9`, `1/2 ≤ F ≤ 1` and `1 - F ≤ B` give `N ≥ ln(9/8)/(2B)`. -/
theorem copies {F B : ℝ} {N : ℕ} (hF1 : 1 / 2 ≤ F) (hF2 : F ≤ 1) (hB : 0 < B) (h1F : 1 - F ≤ B)
    (hN : F ^ N ≤ 8 / 9) : log (9 / 8) / (2 * B) ≤ N := by
  have hF0 : 0 < F := by linarith
  have hlog : (N : ℝ) * log F ≤ log (8 / 9) := by
    rw [← log_pow]; exact log_le_log (by positivity) hN
  have hl1 : log (1 / F) ≤ 2 * (1 - F) := by
    have := log_le_sub_one_of_pos (show 0 < 1 / F by positivity)
    have e : 1 / F - 1 = (1 - F) / F := by field_simp
    have : (1 - F) / F ≤ 2 * (1 - F) := by
      rw [div_le_iff₀ hF0]; nlinarith
    linarith
  have e98 : log (9 / 8) = -log (8 / 9) := by
    rw [← log_inv]; norm_num
  have eF : log (1 / F) = -log F := by rw [one_div, log_inv]
  rw [div_le_iff₀ (by positivity)]
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

/-- With `B = 2π²κε²/(nΔ²)`: `ln(9/8)/(2B) = ln(9/8) nΔ²/(4π²κε²)`. -/
theorem final_form {κ ε n Δ : ℝ} (hk : κ ≠ 0) (he : ε ≠ 0) (hn : n ≠ 0) (hΔ : Δ ≠ 0) :
    log (9 / 8) / (2 * (2 * π ^ 2 * κ * ε ^ 2 / (n * Δ ^ 2))) =
      log (9 / 8) * n * Δ ^ 2 / (4 * π ^ 2 * κ * ε ^ 2) := by
  have := pi_pos.ne'
  field_simp; ring

/-- Corollary 2: `(2 - (1 + ε))/2 ≥ 1/4` for `ε ≤ 1/2`. -/
theorem gap_cor2 {ε : ℝ} (he : ε ≤ 1 / 2) : 1 / 4 ≤ (2 - (1 + ε)) / 2 := by linarith

/-! ## Non-vacuity -/

/-- `copies` has instances: `F = 1/2`, `B = 1`, `N = 1`. -/
theorem copies_hyps_sat : (1 / 2 : ℝ) ^ (1 : ℕ) ≤ 8 / 9 ∧ 1 - (1 / 2 : ℝ) ≤ 1 := by norm_num

/-- `helstrom_step` is sharp: `G = 8/9` gives error probability exactly `1/3`. -/
theorem helstrom_tight : (1 - √(1 - (8 / 9 : ℝ))) / 2 = 1 / 3 := by
  rw [show (1 : ℝ) - 8 / 9 = (1 / 3) ^ 2 by norm_num, sqrt_sq (by norm_num)]; norm_num

/-- `quad_branch` needs the branch condition: `A = 2`, `s = 0`, `D = 1` satisfies
`A ≤ s + A²/D²` but not `A ≤ 2s`. -/
theorem quad_branch_needed : (2 : ℝ) ≤ 0 + 2 ^ 2 / 1 ^ 2 ∧ ¬ ((2 : ℝ) ≤ 2 * 0) := by norm_num

end GsLower
