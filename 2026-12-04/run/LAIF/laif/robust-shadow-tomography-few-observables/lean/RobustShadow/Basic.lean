import Mathlib

/-!
# Steps of robust shadow tomography with random linear combinations

* `sphere_moment`: `∏_{j<k} (2j + 1)/(M + 2j) ≤ (2k/M)^k`, the bound on `E[a_i^{2k}]` for `a` uniform
  on the unit sphere of `ℝ^M`.
* `moment_scale`, `central_moment`: `M κ √(2h/M) = κ √(2hM)`, and `κ √(2hM) + κ ≤ 2κ √(hM)` for
  `h, M ≥ 2`.
* `gamma_power`: `γ^{-1/h} ≤ e` for `h ≥ ln(1/γ)`.
* `anticomm_square`: if `O_i² = 1` and the `O_i` anticommute pairwise, then `(∑ a_i O_i)² = |a|² · 1`.
* `anticomm_traceless`: two anticommuting matrices with `O₂² = 1` give `tr O₁ = 0`.
* `prop2_kappa`: `δ ≤ κ²/M` gives `γ/(3√(2δ)) ≥ γ√M/(3√2 κ)`.
* `cor3a_const`: `M · (C log(1 + 2M)/M + 4/M + 1/(d + 1)) = C log(1 + 2M) + 4 + M/(d + 1)`.
-/

open Real Finset

namespace RobustShadow

/-- `∏_{j<k} (2j + 1)/(M + 2j) ≤ (2k/M)^k` for `M > 0`. -/
theorem sphere_moment {M : ℝ} (hM : 0 < M) (k : ℕ) :
    ∏ j ∈ range k, ((2 * j + 1 : ℝ) / (M + 2 * j)) ≤ (2 * k / M) ^ k := by
  rw [← Finset.card_range k, ← Finset.prod_const, Finset.card_range]
  apply Finset.prod_le_prod₀
  · intro j _; positivity
  · intro j hj
    have hj' : (j : ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.1 hj
    calc (2 * j + 1 : ℝ) / (M + 2 * j) ≤ (2 * j + 1) / M :=
          div_le_div_of_nonneg_left (by positivity) hM (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
      _ ≤ 2 * k / M := div_le_div_of_nonneg_right (by linarith) hM.le

/-- `M · κ · √(2h/M) = κ · √(2hM)`. -/
theorem moment_scale {M κ h : ℝ} (hM : 0 < M) (hh : 0 ≤ h) :
    M * κ * √(2 * h / M) = κ * √(2 * h * M) := by
  have e : 2 * h * M = M ^ 2 * (2 * h / M) := by field_simp
  rw [e, sqrt_mul (by positivity), sqrt_sq hM.le]
  ring

/-- `κ √(2hM) + κ ≤ 2κ √(hM)` for `h, M ≥ 2` and `κ ≥ 0`: the central moment bound. -/
theorem central_moment {M κ h : ℝ} (hM : 2 ≤ M) (hh : 2 ≤ h) (hκ : 0 ≤ κ) :
    κ * √(2 * h * M) + κ ≤ 2 * κ * √(h * M) := by
  have hs : √(2 * h * M) = √2 * √(h * M) := by rw [mul_assoc, sqrt_mul (by norm_num)]
  have h2 : √2 ≤ 1.4143 := by rw [sqrt_le_left (by norm_num)]; norm_num
  have hhm : 2 ≤ √(h * M) := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt (by nlinarith)
  rw [hs]
  have : √2 * √(h * M) + 1 ≤ 2 * √(h * M) := by nlinarith
  nlinarith

/-- `γ^{-1/h} ≤ e` for `0 < γ ≤ 1` and `h ≥ max(1, ln(1/γ))`. -/
theorem gamma_power {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (hl : log (1 / γ) ≤ h) :
    γ ^ (-1 / h) ≤ exp 1 := by
  rw [rpow_def_of_pos hγ]
  apply exp_le_exp.2
  rw [log_div one_ne_zero hγ.ne', log_one, zero_sub] at hl
  rw [show log γ * (-1 / h) = -log γ / h by ring, div_le_one hh]
  exact hl

/-- If `O_i² = 1` and `O_i O_j = -O_j O_i` for `i ≠ j`, then `(∑ a_i O_i)² = (∑ a_i²) · 1`. -/
theorem anticomm_square {A ι : Type*} [Ring A] [Algebra ℝ A] [Fintype ι] [DecidableEq ι]
    (O : ι → A) (a : ι → ℝ) (hsq : ∀ i, O i * O i = 1)
    (hac : ∀ i j, i ≠ j → O i * O j = -(O j * O i)) :
    (∑ i, a i • O i) * (∑ i, a i • O i) = (∑ i, a i ^ 2) • (1 : A) := by
  have key : ∀ i j, (a i • O i) * (a j • O j) + (a j • O j) * (a i • O i) =
      if i = j then (2 * a i ^ 2) • (1 : A) else 0 := by
    intro i j
    split_ifs with h
    · subst h
      rw [smul_mul_smul_comm, hsq, ← two_smul ℝ, smul_smul]; ring_nf
    · rw [smul_mul_smul_comm, smul_mul_smul_comm, hac i j h, mul_comm (a j), smul_neg,
        neg_add_cancel]
  have S2 : (2 : ℝ) • ((∑ i, a i • O i) * (∑ i, a i • O i)) = (2 : ℝ) • ((∑ i, a i ^ 2) • (1 : A)) := by
    rw [two_smul, Finset.sum_mul_sum]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib, key]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← Finset.sum_smul, ← Finset.mul_sum, smul_smul]
  exact smul_right_injective A (two_ne_zero) S2

/-- Two anticommuting matrices with `O₂² = 1` give `tr O₁ = 0`. -/
theorem anticomm_traceless {d : ℕ} (O₁ O₂ : Matrix (Fin d) (Fin d) ℂ) (h2 : O₂ * O₂ = 1)
    (hac : O₁ * O₂ = -(O₂ * O₁)) : O₁.trace = 0 := by
  have e : O₂ * O₁ * O₂ = -O₁ := by
    rw [mul_assoc, hac, mul_neg, ← mul_assoc, h2, one_mul]
  have t : (O₂ * O₁ * O₂).trace = O₁.trace := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, h2, one_mul]
  rw [e, Matrix.trace_neg] at t
  have : (2 : ℂ) * O₁.trace = 0 := by linear_combination -t
  simpa using this

/-- `δ ≤ κ²/M` gives `γ √M/(3√2 κ) ≤ γ/(3√(2δ))`. -/
theorem prop2_kappa {γ δ κ M : ℝ} (hγ : 0 ≤ γ) (hδ : 0 < δ) (hκ : 0 < κ) (hM : 0 < M)
    (h : δ ≤ κ ^ 2 / M) : γ * √M / (3 * √2 * κ) ≤ γ / (3 * √(2 * δ)) := by
  have hsd : √(2 * δ) ≤ √2 * κ / √M := by
    rw [show √2 * κ / √M = √(2 * κ ^ 2 / M) by
      rw [mul_div_assoc, sqrt_div (by positivity), sqrt_mul (by norm_num), sqrt_sq hκ.le]; ring]
    exact sqrt_le_sqrt (by rw [mul_div_assoc]; linarith)
  have hsM : 0 < √M := sqrt_pos.2 hM
  have h2δ : 0 < √(2 * δ) := sqrt_pos.2 (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : √(2 * δ) * √M ≤ √2 * κ := by rwa [le_div_iff₀ hsM] at hsd
  nlinarith

/-- Corollary 3 (a): `M · (C log(1 + 2M)/M + 4/M + 1/(d + 1)) = C log(1 + 2M) + 4 + M/(d + 1)`. -/
theorem cor3a_const {M d C : ℝ} (hM : 0 < M) (hd : 0 ≤ d) :
    M * (C * log (1 + 2 * M) / M + 4 / M + 1 / (d + 1)) = C * log (1 + 2 * M) + 4 + M / (d + 1) := by
  field_simp

/-! ## Non-vacuity -/

/-- `sphere_moment` is not an equality: for `M = 1`, `k = 2` the product is `1`, strictly below
the bound `16`. -/
theorem sphere_moment_strict :
    ∏ j ∈ range 2, ((2 * j + 1 : ℝ) / (1 + 2 * j)) < (2 * 2 / 1) ^ 2 := by
  simp [Finset.prod_range_succ]; norm_num

/-- `anticomm_square` applies: the Pauli matrices `X = !![0,1;1,0]` and `Z = !![1,0;0,-1]`
square to one and anticommute. -/
theorem pauli_hyps_sat :
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 1; 1, 0] = 1 ∧
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 0; 0, -1] = 1 ∧
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 0; 0, -1] =
      -((!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 1; 1, 0]) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Without anticommutation the conclusion of `anticomm_square` can fail: `O₁ = O₂ = 1`,
`a = (1, 1)` gives `(O₁ + O₂)² = 4 ≠ 2`. -/
theorem anticomm_needed :
    ((1 : ℝ) • (1 : ℝ) + (1 : ℝ) • (1 : ℝ)) * ((1 : ℝ) • 1 + (1 : ℝ) • 1) ≠ ((1 : ℝ) ^ 2 + 1 ^ 2) • (1 : ℝ) := by
  norm_num

end RobustShadow
