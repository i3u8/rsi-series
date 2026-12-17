import Mathlib

/-!
# Constants of the reductions from module lattice problems to Module-LWE

Real arithmetic behind Lemmas 2 and 3, step 5 of the proof of Theorem 1, Corollary 4, Lemma 8 and
Theorem 7. The probabilistic statements (Hoeffding's inequality, Pinsker's inequality, the
divergence between Gaussians) are classical and enter only through the numbers they are applied to.

* Lemma 2: `l_bounds`, `kappa0_ge`, `width_box`, `mean_box`, `width_far`, `mean_far`,
  `hoeffding_exponents`, `hoeffding_lemma2`, `log_ratio`.
* Lemma 3: `angles`, `angles_injective`, `centre_neg`, `centre_trunc`, `floorP_add_int`.
* Step 5: `h_facts`, `decode_5a`, `step5c`, `endpoint`.
* Corollary 4: `kl_coord`, `cor4_sd`.
* Lemma 8: `hoeffding_T`, `union_bound`, `gap_constants`, `telescope`, `select_gap`, `decision`,
  `shell_count`, `smoothing_sum`, `trunc_bound`.
* Theorem 7: `M_bound`, `M_bound_root`, `M_ge`, `lemma8_cond`, `log_ratio_ge_one`, `m1_le`,
  `eps_cond`.
* Non-vacuity: `l_bounds_example`, `decode_5a_example`, `decision_example`, `centre_example`,
  `hyps_satisfiable`.
-/

namespace MlweConstants

open Real

/-! ## Lemma 2 -/

/-- For `0 < α < 1` and `l = ⌈1/(2α)⌉`, `1/2 ≤ lα ≤ 1`. -/
theorem l_bounds {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    1 / 2 ≤ (⌈1 / (2 * α)⌉₊ : ℝ) * α ∧ (⌈1 / (2 * α)⌉₊ : ℝ) * α ≤ 1 := by
  set l := ⌈1 / (2 * α)⌉₊
  have hl : 1 / (2 * α) ≤ l := Nat.le_ceil _
  constructor
  · have := mul_le_mul_of_nonneg_right hl h0.le
    have e : 1 / (2 * α) * α = 1 / 2 := by field_simp
    linarith
  · rcases le_or_gt α (1 / 2) with hα | hα
    · have hl2 : (l : ℝ) < 1 / (2 * α) + 1 := Nat.ceil_lt_add_one (by positivity)
      have := mul_lt_mul_of_pos_right hl2 h0
      have e : (1 / (2 * α) + 1) * α = 1 / 2 + α := by field_simp
      linarith
    · have hl1 : l ≤ 1 := Nat.ceil_le.2 (by
        rw [Nat.cast_one, div_le_one (by positivity)]
        linarith)
      have : (l : ℝ) ≤ 1 := by exact_mod_cast hl1
      nlinarith

/-- `κ₀ = e^{-π l² α²} ≥ e^{-π}` when `lα ≤ 1`. -/
theorem kappa0_ge {l α : ℝ} (h0 : 0 ≤ l * α) (h1 : l * α ≤ 1) :
    exp (-π) ≤ exp (-π * (l * α) ^ 2) := by
  apply exp_le_exp.2
  have : (l * α) ^ 2 ≤ 1 := by nlinarith
  nlinarith [pi_pos]

/-- On the box `B_α`, the coefficient width `w² = (2/N) Σ_j r_j²` (`N = 2M`, `M` slots) is at
most `α²`. -/
theorem width_box {M : ℕ} (hM : 0 < M) {α : ℝ} (r : Fin M → ℝ) (hr : ∀ j, 0 ≤ r j ∧ r j ≤ α) :
    2 / (2 * M) * ∑ j, r j ^ 2 ≤ α ^ 2 := by
  have hs : ∑ j, r j ^ 2 ≤ ∑ _j : Fin M, α ^ 2 :=
    Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (hr j).1 (hr j).2 2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  calc 2 / (2 * M) * ∑ j, r j ^ 2 ≤ 2 / (2 * M) * (M * α ^ 2) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = α ^ 2 := by field_simp

/-- So on `B_α` the mean `E cos 2πl e_c = e^{-π l² w²}` is at least `κ₀`. -/
theorem mean_box {l α w2 : ℝ} (hw : w2 ≤ α ^ 2) :
    exp (-π * (l * α) ^ 2) ≤ exp (-π * l ^ 2 * w2) := by
  apply exp_le_exp.2
  have : l ^ 2 * w2 ≤ l ^ 2 * α ^ 2 := mul_le_mul_of_nonneg_left hw (sq_nonneg l)
  nlinarith [pi_pos]

/-- One slot rate at least `α (2N)^{1/2}` (`N = 2M`) gives `w² ≥ 4α²`. -/
theorem width_far {M : ℕ} (hM : 0 < M) {α : ℝ} (hα : 0 ≤ α) (r : Fin M → ℝ) (j0 : Fin M)
    (hr : α * Real.sqrt (2 * (2 * M)) ≤ r j0) :
    4 * α ^ 2 ≤ 2 / (2 * M) * ∑ j, r j ^ 2 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : r j0 ^ 2 ≤ ∑ j, r j ^ 2 :=
    Finset.single_le_sum (f := fun j => r j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j0)
  have h2 : (α * Real.sqrt (2 * (2 * M))) ^ 2 = 4 * M * α ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have h3 : 4 * M * α ^ 2 ≤ r j0 ^ 2 := by
    rw [← h2]; exact pow_le_pow_left₀ (by positivity) hr 2
  calc 4 * α ^ 2 = 2 / (2 * M) * (4 * M * α ^ 2) := by field_simp
    _ ≤ 2 / (2 * M) * ∑ j, r j ^ 2 := mul_le_mul_of_nonneg_left (h3.trans h1) (by positivity)

/-- With `lα ≥ 1/2` and `w² ≥ 4α²`, the mean `e^{-π l² w²}` is below `κ₀/4`. -/
theorem mean_far {l α w2 : ℝ} (hl : 1 / 2 ≤ l * α) (hw : 4 * α ^ 2 ≤ w2) :
    exp (-π * l ^ 2 * w2) < exp (-π * (l * α) ^ 2) / 4 := by
  have h1 : 4 * (l * α) ^ 2 ≤ l ^ 2 * w2 := by nlinarith [sq_nonneg l]
  have h2 : 1 / 4 ≤ (l * α) ^ 2 := by nlinarith
  have h4 : 4 < exp (3 * π / 4) := by
    have e2 : exp 2 ≤ exp (3 * π / 4) := exp_le_exp.2 (by linarith [pi_gt_three])
    have e3 : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    nlinarith [exp_one_gt_d9]
  have hexp : exp (-(3 * π / 4)) < 1 / 4 := by
    rw [exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) h4
  have hstep : -π * l ^ 2 * w2 ≤ -π * (l * α) ^ 2 + -(3 * π / 4) := by
    have : (l * α) ^ 2 + 3 / 4 ≤ l ^ 2 * w2 := by linarith
    nlinarith [pi_pos]
  calc exp (-π * l ^ 2 * w2) ≤ exp (-π * (l * α) ^ 2 + -(3 * π / 4)) := exp_le_exp.2 hstep
    _ = exp (-π * (l * α) ^ 2) * exp (-(3 * π / 4)) := exp_add _ _
    _ < exp (-π * (l * α) ^ 2) * (1 / 4) := mul_lt_mul_of_pos_left hexp (exp_pos _)
    _ = exp (-π * (l * α) ^ 2) / 4 := by ring

/-- Hoeffding's bound `exp(-2 m'' t²/(b - a)²)` for averages of `m''` values in `[-1, 1]` at the
deviations `t = κ₀/2` (part (a)) and `t = κ₀/4` (part (b)). -/
theorem hoeffding_exponents (m κ : ℝ) :
    2 * m * (κ / 2) ^ 2 / 2 ^ 2 = m * κ ^ 2 / 8 ∧ 2 * m * (κ / 4) ^ 2 / 2 ^ 2 = m * κ ^ 2 / 32 := by
  constructor <;> ring

/-- With `m'' = ⌈32 e^{2π} ln(10/δ)⌉` and `κ₀ ≥ e^{-π}`, both Hoeffding bounds of Lemma 2 are at
most `δ/10`. -/
theorem hoeffding_lemma2 {δ κ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hκ : exp (-π) ≤ κ) :
    exp (-(⌈32 * exp (2 * π) * log (10 / δ)⌉₊ * κ ^ 2 / 8)) ≤ δ / 10 ∧
      exp (-(⌈32 * exp (2 * π) * log (10 / δ)⌉₊ * κ ^ 2 / 32)) ≤ δ / 10 := by
  set L := log (10 / δ)
  have hL : 0 ≤ L := log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  set m := (⌈32 * exp (2 * π) * L⌉₊ : ℝ)
  have hm : 32 * exp (2 * π) * L ≤ m := Nat.le_ceil _
  have hκ2 : exp (-(2 * π)) ≤ κ ^ 2 := by
    have := pow_le_pow_left₀ (exp_pos _).le hκ 2
    rwa [← exp_nat_mul, show ((2 : ℕ) : ℝ) * -π = -(2 * π) by push_cast; ring] at this
  have hmκ : 32 * L ≤ m * κ ^ 2 := by
    have e : exp (2 * π) * exp (-(2 * π)) = 1 := by rw [← exp_add]; simp
    have h0 : 0 ≤ m := le_trans (by positivity) hm
    have e' : 32 * exp (2 * π) * L * exp (-(2 * π)) = 32 * L * (exp (2 * π) * exp (-(2 * π))) := by
      ring
    rw [e, mul_one] at e'
    rw [← e']
    exact mul_le_mul hm hκ2 (exp_pos _).le h0
  have hval : exp (-L) = δ / 10 := by
    rw [exp_neg, exp_log (by positivity)]; field_simp
  constructor
  · rw [← hval]; apply exp_le_exp.2; linarith
  · rw [← hval]; apply exp_le_exp.2; linarith

/-- `ln((1 + aδ)/(1 + 0.1δ)) ≥ 3δ/8` for `0 < δ ≤ 1` and `0.89 ≤ a ≤ 1` (used with `a = 0.9` in
Lemma 2 and `a = 0.89` in Corollary 4). -/
theorem log_ratio {δ a : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (ha0 : 0.89 ≤ a) (ha1 : a ≤ 1) :
    3 * δ / 8 ≤ log ((1 + a * δ) / (1 + 0.1 * δ)) := by
  have hpos : 0 < (1 + a * δ) / (1 + 0.1 * δ) := by positivity
  have h := one_sub_inv_le_log_of_pos hpos
  rw [inv_div] at h
  have : (1 + 0.1 * δ) / (1 + a * δ) ≤ 1 - 3 * δ / 8 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hδ0.le (show 0 ≤ 5 / 8 * a - 0.475 by linarith),
      mul_nonneg (mul_nonneg hδ0.le (by linarith : (0 : ℝ) ≤ a)) (by linarith : (0 : ℝ) ≤ 1 - δ)]
  linarith

/-! ## Lemma 3 -/

/-- The rotation angles `π(2j + 1)/N` of the slots lie strictly between `0` and `π`. -/
theorem angles {N j : ℕ} (h : 2 * j + 1 < N) :
    0 < π * (2 * j + 1) / N ∧ π * (2 * j + 1) / N < π := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlt : (2 * j + 1 : ℝ) < N := by exact_mod_cast h
  constructor
  · positivity
  · rw [div_lt_iff₀ hN]
    nlinarith [pi_pos]

/-- Distinct slots have distinct angles. -/
theorem angles_injective {N j j' : ℕ} (hN : 0 < N)
    (h : π * (2 * j + 1) / N = π * (2 * j' + 1) / N) : j = j' := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [div_left_inj' hN'] at h
  have := mul_left_cancel₀ pi_ne_zero h
  exact_mod_cast (by linarith : (j : ℝ) = j')

/-- Truncation to `p` binary digits. -/
noncomputable def floorP (p : ℕ) (b : ℝ) : ℝ := ⌊2 ^ p * b⌋ / 2 ^ p

/-- For `b` off the grid `2^{-p} ℤ`, the centre of the cell of `-b` is minus the centre of the
cell of `b`. -/
theorem centre_neg (p : ℕ) (b : ℝ) (hb : ∀ z : ℤ, 2 ^ p * b ≠ z) :
    floorP p (-b) + 1 / 2 ^ (p + 1) = -(floorP p b + 1 / 2 ^ (p + 1)) := by
  set x := 2 ^ p * b
  have hfl : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (fun e => hb _ e.symm)
  have hceil : ⌈x⌉ = ⌊x⌋ + 1 := by
    rw [Int.ceil_eq_iff]
    push_cast
    exact ⟨by linarith, (Int.lt_floor_add_one x).le⟩
  have hneg : ⌊2 ^ p * -b⌋ = -⌊x⌋ - 1 := by
    rw [mul_neg, Int.floor_neg, hceil]; ring
  unfold floorP
  rw [hneg]
  push_cast
  field_simp
  ring

/-- Truncating minus the centre of the cell of `b` gives the truncation of `-b`. -/
theorem centre_trunc (p : ℕ) (b : ℝ) (hb : ∀ z : ℤ, 2 ^ p * b ≠ z) :
    floorP p (-(floorP p b + 1 / 2 ^ (p + 1))) = floorP p (-b) := by
  rw [← centre_neg p b hb]
  unfold floorP
  congr 1
  have h2 : (2 : ℝ) ^ p ≠ 0 := by positivity
  have e : (2 : ℝ) ^ p * (⌊2 ^ p * -b⌋ / 2 ^ p + 1 / 2 ^ (p + 1)) =
      (⌊2 ^ p * -b⌋ : ℝ) + 1 / 2 := by
    field_simp
    ring
  rw [e, Int.floor_intCast_add]
  have : ⌊(1 / 2 : ℝ)⌋ = 0 := by norm_num [Int.floor_eq_zero_iff]
  rw [this, add_zero]

/-- Truncation commutes with integer shifts, so it is well defined on `ℝ/ℤ`. -/
theorem floorP_add_int (p : ℕ) (b : ℝ) (z : ℤ) : floorP p (b + z) = floorP p b + z := by
  unfold floorP
  have e : (2 : ℝ) ^ p * (b + z) = 2 ^ p * b + ((2 ^ p * z : ℤ) : ℝ) := by push_cast; ring
  rw [e, Int.floor_add_intCast]
  push_cast
  field_simp

/-- The centre identity has content: for `p = 0` and `b = 1/2`, both sides equal `0`, and the
direct truncation `-⌊b⌋_p = 0` differs from `⌊-b⌋_p = -1`. -/
theorem centre_example : floorP 0 (-(1 / 2)) = -1 ∧ -floorP 0 (1 / 2) = 0 := by
  unfold floorP
  norm_num [Int.floor_eq_iff]

/-! ## Step 5 of the proof of Theorem 1 -/

/-- `h = ln(2(2N)^{1/2})` satisfies `h ≥ 1`, `e^h ≤ 3 N^{1/2}`, `e^{2h} = 8N`, and
`χ₀ e^h = β = 2αN^{1/2} ≥ α(2N)^{1/2}` for `χ₀ = α/√2`. -/
theorem h_facts {N α : ℝ} (hN : 1 ≤ N) (hα : 0 ≤ α) :
    1 ≤ log (2 * Real.sqrt (2 * N)) ∧ exp (log (2 * Real.sqrt (2 * N))) ≤ 3 * Real.sqrt N ∧
      exp (log (2 * Real.sqrt (2 * N))) ^ 2 = 8 * N ∧
      α / Real.sqrt 2 * exp (log (2 * Real.sqrt (2 * N))) = 2 * α * Real.sqrt N ∧
      α * Real.sqrt (2 * N) ≤ 2 * α * Real.sqrt N := by
  have hs2 : Real.sqrt (2 * N) = Real.sqrt 2 * Real.sqrt N := Real.sqrt_mul (by norm_num) N
  have hsN : 1 ≤ Real.sqrt N := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hr2 : (1.414 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hr2' : Real.sqrt 2 ≤ 1.5 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hpos : 0 < 2 * Real.sqrt (2 * N) := by positivity
  rw [exp_log hpos]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Real.le_log_iff_exp_le hpos, hs2]
    have := exp_one_lt_d9
    nlinarith
  · rw [hs2]; nlinarith
  · rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
  · rw [hs2]
    have : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
  · rw [hs2]
    have := Real.sqrt_nonneg N
    nlinarith [mul_nonneg (mul_nonneg hα this) (show (0 : ℝ) ≤ 2 - Real.sqrt 2 by linarith)]

/-- Step 5(a). If the slot segment is decodable (`Θ ≥ 0.4θ₀` and `|(2/Θ)A - u| ≤ 1/8` with
`|u| ≤ 1`) and `Θ'`, `A'` are within `θ₀/400` of `Θ` and `A`, then `Θ' > 0`, `|A| ≤ (9/16)Θ` and
`|(2/Θ')A' - u| < 1/4`. -/
theorem decode_5a {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {θ0 Θ Θ' : ℝ} {A A' u : E}
    (hθ0 : 0 < θ0) (hΘ : 0.4 * θ0 ≤ Θ) (hΘ' : |Θ' - Θ| ≤ θ0 / 400) (hA' : ‖A' - A‖ ≤ θ0 / 400)
    (hdec : ‖(2 / Θ) • A - u‖ ≤ 1 / 8) (hu : ‖u‖ ≤ 1) :
    0 < Θ' ∧ ‖A‖ ≤ 9 / 16 * Θ ∧ ‖(2 / Θ') • A' - u‖ < 1 / 4 := by
  have hΘpos : 0 < Θ := by linarith
  have hlo : 0.3975 * θ0 ≤ Θ' := by have := (abs_le.1 hΘ').1; linarith
  have hΘ'pos : 0 < Θ' := by linarith
  -- the norm of `A`
  have hnA : ‖A‖ ≤ 9 / 16 * Θ := by
    have h1 : ‖(2 / Θ) • A‖ ≤ 9 / 8 := by
      have := norm_le_norm_add_norm_sub' ((2 / Θ) • A) u
      have h' : ‖(2 / Θ) • A - u‖ = ‖u - (2 / Θ) • A‖ := norm_sub_rev _ _
      linarith
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ hΘpos] at h1
    linarith
  refine ⟨hΘ'pos, hnA, ?_⟩
  have e : (2 / Θ') • A' - u = (2 / Θ') • (A' - A) + (2 / Θ' - 2 / Θ) • A + ((2 / Θ) • A - u) := by
    simp only [smul_sub, sub_smul]; abel
  have hdiff : |2 / Θ' - 2 / Θ| = 2 * |Θ' - Θ| / (Θ * Θ') := by
    rw [show 2 / Θ' - 2 / Θ = 2 * (Θ - Θ') / (Θ * Θ') by field_simp,
      abs_div, abs_mul, abs_of_pos (mul_pos hΘpos hΘ'pos), abs_sub_comm]
    norm_num
  have key : ‖(2 / Θ') • A' - u‖ ≤ 2 / Θ' * ‖A' - A‖ + |2 / Θ' - 2 / Θ| * ‖A‖ + 1 / 8 := by
    rw [e]
    refine (norm_add₃_le).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have t1 : 2 / Θ' * ‖A' - A‖ ≤ 2 * (θ0 / 400) / Θ' := by
    rw [div_mul_eq_mul_div]; gcongr
  have t2 : |2 / Θ' - 2 / Θ| * ‖A‖ ≤ 2 * (θ0 / 400) * (9 / 16) / Θ' := by
    rw [hdiff]
    calc 2 * |Θ' - Θ| / (Θ * Θ') * ‖A‖ ≤ 2 * (θ0 / 400) / (Θ * Θ') * (9 / 16 * Θ) := by gcongr
      _ = 2 * (θ0 / 400) * (9 / 16) / Θ' := by field_simp
  have t3 : 2 * (θ0 / 400) / Θ' + 2 * (θ0 / 400) * (9 / 16) / Θ' < 1 / 8 := by
    rw [← add_div, div_lt_iff₀ hΘ'pos]
    nlinarith
  linarith

/-- Step 5(c): `Θ < θ₀ = (ϖ/(2h))²` gives `h Θ^{1/2} < ϖ/2`. -/
theorem step5c {h ϖ Θ : ℝ} (hh : 0 < h) (hϖ : 0 < ϖ) (hΘ : Θ < (ϖ / (2 * h)) ^ 2) :
    h * Real.sqrt Θ < ϖ / 2 := by
  have : Real.sqrt Θ < ϖ / (2 * h) := (Real.sqrt_lt' (by positivity)).2 hΘ
  calc h * Real.sqrt Θ < h * (ϖ / (2 * h)) := mul_lt_mul_of_pos_left this hh
    _ = ϖ / 2 := by field_simp

/-- Step 5(c): if `ln F` moves by less than `ϖ/2` along the segment while `ln F₀` moves by at least
`ϖ`, then they differ by at least `ϖ/4` at one end. -/
theorem endpoint {a0 a1 b0 b1 ϖ : ℝ} (ha : |a1 - a0| < ϖ / 2) (hb : ϖ ≤ |b1 - b0|) :
    ϖ / 4 ≤ |a0 - b0| ∨ ϖ / 4 ≤ |a1 - b1| := by
  by_contra h
  push_neg at h
  have h1 := abs_sub_le b1 a1 b0
  have h2 := abs_sub_le a1 a0 b0
  rw [abs_sub_comm b1 a1] at h1
  linarith [h.1, h.2]

/-! ## Corollary 4 -/

/-- The divergence of one Gaussian coordinate, `(y - 1 - ln y)/2` for a variance ratio
`y ∈ [1/(1 + ρ), 1]`, is at most `ρ²/2`. -/
theorem kl_coord {ρ y : ℝ} (hρ : 0 < ρ) (hy1 : 1 / (1 + ρ) ≤ y) (hy2 : y ≤ 1) :
    (y - 1 - log y) / 2 ≤ ρ ^ 2 / 2 := by
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy1
  have hlog := one_sub_inv_le_log_of_pos hy0
  have hyρ : 1 ≤ y * (1 + ρ) := by rwa [div_le_iff₀ (by positivity)] at hy1
  have h1 : (1 - y) ^ 2 ≤ ρ ^ 2 * y := by nlinarith
  have h2 : y - 1 - log y ≤ (1 - y) ^ 2 / y := by
    have : (1 - y) ^ 2 / y = y - 2 + y⁻¹ := by field_simp; ring
    rw [this]; linarith
  have h3 : (1 - y) ^ 2 / y ≤ ρ ^ 2 := by
    rw [div_le_iff₀ hy0]; nlinarith
  linarith

/-- With `ρ = δ/(50(m'N)^{1/2})` and divergence at most `m'N ρ²/2`, Pinsker's bound
`(KL/2)^{1/2}` on the statistical distance equals `δ/100`. -/
theorem cor4_sd {X δ : ℝ} (hX : 0 < X) (hδ : 0 ≤ δ) :
    Real.sqrt (X * (δ / (50 * Real.sqrt X)) ^ 2 / 2 / 2) = δ / 100 := by
  have hs : Real.sqrt X ^ 2 = X := Real.sq_sqrt hX.le
  have hs0 : Real.sqrt X ≠ 0 := (Real.sqrt_pos.2 hX).ne'
  have e : X * (δ / (50 * Real.sqrt X)) ^ 2 / 2 / 2 = (δ / 100) ^ 2 := by
    rw [div_pow, mul_pow, hs]; field_simp; ring
  rw [e, Real.sqrt_sq (by positivity)]

/-! ## Lemma 8 -/

/-- With `T = ⌈128 N² δ^{-2} ln(16Nkq)⌉` and `η = δ/(16N)`, Hoeffding's bound `2e^{-2Tη²}` is at
most `1/(8Nkq)`. -/
theorem hoeffding_T {N k q δ : ℝ} (hN : 1 ≤ N) (hk : 1 ≤ k) (hq : 1 ≤ q) (hδ : 0 < δ) :
    2 * exp (-(2 * ⌈128 * N ^ 2 / δ ^ 2 * log (16 * N * k * q)⌉₊ * (δ / (16 * N)) ^ 2)) ≤
      1 / (8 * N * k * q) := by
  set L := log (16 * N * k * q)
  have hpos : 0 < 16 * N * k * q := by positivity
  have hL : 0 ≤ L := log_nonneg (by
    have : 1 ≤ N * k := by nlinarith
    have : 1 ≤ N * k * q := by nlinarith
    linarith)
  set T := (⌈128 * N ^ 2 / δ ^ 2 * L⌉₊ : ℝ)
  have hT : 128 * N ^ 2 / δ ^ 2 * L ≤ T := Nat.le_ceil _
  have hN0 : 0 < N := by linarith
  have hexp : L ≤ 2 * T * (δ / (16 * N)) ^ 2 := by
    have e : 2 * (128 * N ^ 2 / δ ^ 2 * L) * (δ / (16 * N)) ^ 2 = L := by field_simp; ring
    have : 2 * (128 * N ^ 2 / δ ^ 2 * L) * (δ / (16 * N)) ^ 2 ≤ 2 * T * (δ / (16 * N)) ^ 2 := by
      gcongr
    linarith
  have hval : exp (-L) = 1 / (16 * N * k * q) := by
    rw [exp_neg, exp_log hpos, one_div]
  calc 2 * exp (-(2 * T * (δ / (16 * N)) ^ 2)) ≤ 2 * exp (-L) := by
        gcongr
    _ = 1 / (8 * N * k * q) := by rw [hval]; field_simp; ring

/-- The union bound over the `N + 1 + Nkq` estimates: `(N + 1 + Nkq)/(8Nkq) ≤ 1/4` for `q ≥ 2`. -/
theorem union_bound {N k q : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) (hq : 2 ≤ q) :
    ((N + 1 + N * k * q : ℕ) : ℝ) / (8 * N * k * q) ≤ 1 / 4 := by
  have h1 : N + 1 ≤ N * k * q := by
    have : N * 2 ≤ N * k * q := by
      calc N * 2 ≤ N * (k * q) := Nat.mul_le_mul_left _ (by nlinarith)
        _ = N * k * q := by ring
    omega
  have h2 : ((N + 1 + N * k * q : ℕ) : ℝ) ≤ 2 * (N * k * q) := by exact_mod_cast (by omega)
  have hpos : (0 : ℝ) < 8 * N * k * q := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    positivity
  rw [div_le_iff₀ hpos]
  linarith

/-- The constants of the choice of the hybrid, with `η₁ = δ/(16N) + δ/(100N)`:
`0.975δ/N - 4η₁ = 0.685δ/N`, `2η₁ = 0.145δ/N` and `0.685δ/N - 2η₁ = 0.54δ/N`. -/
theorem gap_constants {δ N : ℝ} (hN : N ≠ 0) :
    0.975 * δ / N - 4 * (δ / (16 * N) + δ / (100 * N)) = 0.685 * δ / N ∧
      2 * (δ / (16 * N) + δ / (100 * N)) = 0.145 * δ / N ∧
      0.685 * δ / N - 2 * (δ / (16 * N) + δ / (100 * N)) = 0.54 * δ / N := by
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Some consecutive pair of hybrids differs by at least the average `c/N`. -/
theorem telescope (v : ℕ → ℝ) {N : ℕ} (hN : 0 < N) {c : ℝ} (h : c ≤ |v 0 - v N|) :
    ∃ i < N, c / N ≤ |v i - v (i + 1)| := by
  by_contra hno
  push_neg at hno
  have hsum : |v 0 - v N| ≤ ∑ i ∈ Finset.range N, |v i - v (i + 1)| := by
    rw [← Finset.sum_range_sub']
    exact Finset.abs_sum_le_sum_abs _ _
  have hlt : ∑ i ∈ Finset.range N, |v i - v (i + 1)| < ∑ _i ∈ Finset.range N, c / N :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 hN.ne')
      fun i hi => hno i (Finset.mem_range.1 hi)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [mul_div_cancel₀ _ hN'] at hlt
  linarith

/-- The index chosen by the estimates loses at most twice the estimation error. -/
theorem select_gap (g gh : ℕ → ℝ) {N i0 istar : ℕ} {e c : ℝ}
    (hest : ∀ i < N, |gh i - g i| ≤ e) (hi0 : i0 < N) (hstar : istar < N)
    (hmax : ∀ i < N, gh i ≤ gh i0) (hc : c ≤ g istar) : c - 2 * e ≤ g i0 := by
  have h1 := abs_le.1 (hest i0 hi0)
  have h2 := abs_le.1 (hest istar hstar)
  have h3 := hmax istar hstar
  linarith [h1.1, h1.2, h2.1, h2.2]

/-- The decision for one class: if all estimates are within `η₁` and the hybrids differ by more
than `4η₁`, the estimate of the class is closer to the hybrid it equals. -/
theorem decision {vS vSj vSh vSjh pv ph η γ : ℝ} (hγ : γ ≤ |vS - vSj|) (h4 : 4 * η < γ)
    (h1 : |vSh - vS| ≤ η) (h2 : |vSjh - vSj| ≤ η) (h3 : |ph - pv| ≤ η) :
    (pv = vS → |ph - vSh| < |ph - vSjh|) ∧ (pv = vSj → |ph - vSjh| < |ph - vSh|) := by
  have b := abs_sub_le vS ph vSj
  rw [abs_sub_comm vS ph] at b
  constructor <;> intro hp <;> rw [hp] at h3
  · have a := abs_sub_le ph vS vSh
    have c := abs_sub_le ph vSjh vSj
    rw [abs_sub_comm vS vSh] at a
    linarith
  · have a := abs_sub_le ph vSj vSjh
    have c := abs_sub_le ph vSh vS
    rw [abs_sub_comm vSj vSjh] at a
    linarith

/-- With `γ ≥ 0.685δ/N` and `η₁ = δ/(16N) + δ/(100N)`, the hypothesis `4η₁ < γ` of `decision`
holds. -/
theorem decision_example {δ N : ℝ} (hδ : 0 < δ) (hN : 0 < N) :
    4 * (δ / (16 * N) + δ / (100 * N)) < 0.685 * δ / N := by
  rw [show 4 * (δ / (16 * N) + δ / (100 * N)) = 0.29 * δ / N by field_simp; ring]
  exact div_lt_div_of_pos_right (by linarith) hN

/-- A ball of radius `2^{j+1}` holds at most `(2·2^{j+1} + 1)^N ≤ (5·2^j)^N` points of a lattice
whose nonzero points have norm at least `1`. -/
theorem shell_count (j : ℕ) : 2 * 2 ^ (j + 1) + 1 ≤ 5 * 2 ^ j := by
  have := Nat.one_le_two_pow (n := j)
  rw [pow_succ]
  omega

/-- The smoothing sum `Σ_j (5·2^j)^N e^{-P 4^j}` is at most `e^{-L}` when
`P ≥ 2(N ln 5 + L + 1)`, for every number of shells. -/
theorem smoothing_sum (N : ℕ) {P L : ℝ} (hL : 0 ≤ L) (hP : 2 * (N * log 5 + L + 1) ≤ P)
    (J : ℕ) : ∑ j ∈ Finset.range J, ((5 : ℝ) * 2 ^ j) ^ N * exp (-(P * 4 ^ j)) ≤ exp (-L) := by
  have hl5 : 0 ≤ log 5 := log_nonneg (by norm_num)
  have hl2 : log 2 ≤ log 5 := log_le_log (by norm_num) (by norm_num)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hN5 : 0 ≤ (N : ℝ) * log 5 := mul_nonneg hN0 hl5
  set r := exp (-1)
  have term : ∀ j : ℕ, ((5 : ℝ) * 2 ^ j) ^ N * exp (-(P * 4 ^ j)) ≤ exp (-L - 2) * r ^ j := by
    intro j
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h4 : (1 : ℝ) + j ≤ 4 ^ j := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 3 by norm_num) j
      norm_num at this
      linarith
    have hP0 : 0 ≤ P := by linarith
    have hpow : ((5 : ℝ) * 2 ^ j) ^ N = exp (N * (log 5 + j * log 2)) := by
      rw [← exp_log (by positivity : (0 : ℝ) < (5 * 2 ^ j) ^ N), log_pow, log_mul (by norm_num)
        (by positivity), log_pow]
    have hr : exp (-L - 2) * r ^ j = exp (-L - 2 - j) := by
      rw [← exp_nat_mul, ← exp_add]; ring_nf
    rw [hpow, hr, ← exp_add]
    apply exp_le_exp.2
    have hPj : P * (1 + j) ≤ P * 4 ^ j := mul_le_mul_of_nonneg_left h4 hP0
    have hj2 : j * (N * log 2) ≤ j * (N * log 5) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hl2 hN0) hj
    have hj3 : j * (2 * (N * log 5 + L + 1)) ≤ j * P := mul_le_mul_of_nonneg_left hP hj
    nlinarith
  have hr0 : 0 ≤ r := (exp_pos _).le
  have hr1 : r < 1 := by
    calc r < exp 0 := exp_lt_exp.2 (by norm_num)
      _ = 1 := exp_zero
  have hgeom : ∑ j ∈ Finset.range J, r ^ j ≤ 1 / (1 - r) := by
    rw [le_div_iff₀ (by linarith), geom_sum_mul_neg]
    have := pow_nonneg hr0 J
    linarith
  have he1 : r ≤ 0.37 := by
    have := exp_one_gt_d9
    show exp (-1) ≤ 0.37
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    norm_num
    linarith
  have he2 : exp (-L - 2) = exp (-L) * (r * r) := by
    rw [← exp_add, ← exp_add]; ring_nf
  calc ∑ j ∈ Finset.range J, ((5 : ℝ) * 2 ^ j) ^ N * exp (-(P * 4 ^ j))
      ≤ ∑ j ∈ Finset.range J, exp (-L - 2) * r ^ j := Finset.sum_le_sum fun j _ => term j
    _ = exp (-L - 2) * ∑ j ∈ Finset.range J, r ^ j := by rw [Finset.mul_sum]
    _ ≤ exp (-L - 2) * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hgeom (exp_pos _).le
    _ ≤ exp (-L) := by
      rw [he2, mul_assoc]
      have hpos := exp_pos (-L)
      have : r * r * (1 / (1 - r)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by linarith)]
        nlinarith
      nlinarith

/-- Truncation to `p' = p + ⌈log₂(200 m N² A/(αδ))⌉` digits: the bound
`mN · 2^{p+1} · A 2^{-p'-1} · (2/α)` on the probability of a different truncation is at most
`δ/(100N)`. -/
theorem trunc_bound {m N A α δ : ℝ} (hm : 0 < m) (hN : 0 < N) (hA : 0 < A) (hα : 0 < α)
    (hδ : 0 < δ) (p : ℕ) :
    m * N * 2 ^ (p + 1) * A / 2 ^ (p + ⌈logb 2 (200 * m * N ^ 2 * A / (α * δ))⌉₊ + 1) * (2 / α) ≤
      δ / (100 * N) := by
  set X := 200 * m * N ^ 2 * A / (α * δ)
  have hX : 0 < X := by positivity
  set c := ⌈logb 2 X⌉₊
  have hc : X ≤ (2 : ℝ) ^ c := by
    have h1 : X = (2 : ℝ) ^ (logb 2 X) := (rpow_logb (by norm_num) (by norm_num) hX).symm
    have h2 : (2 : ℝ) ^ (logb 2 X) ≤ (2 : ℝ) ^ (c : ℝ) :=
      rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    rw [rpow_natCast] at h2
    linarith
  have e : m * N * 2 ^ (p + 1) * A / 2 ^ (p + c + 1) * (2 / α) = 2 * m * N * A / (α * 2 ^ c) := by
    field_simp
    ring
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have : 2 * m * N * A * (100 * N) = δ * α * X := by
    simp only [X]; field_simp; ring
  rw [this]
  have := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ δ * α)
  nlinarith

/-! ## Theorem 7 -/

/-- `(M + 1)N ≤ 256 N⁴ (mkqL)/δ²` for `M = mNkqT`, `T ≤ 128N²δ^{-2}L + 1`, `L = ln(16Nkq) ≥ 1`. -/
theorem M_bound {m N k q δ L T : ℝ} (hm : 1 ≤ m) (hN : 1 ≤ N) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hL : 1 ≤ L) (hT0 : 0 ≤ T) (hT : T ≤ 128 * N ^ 2 / δ ^ 2 * L + 1) :
    (m * N * k * q * T + 1) * N ≤ 256 * N ^ 4 * (m * k * q * L) / δ ^ 2 := by
  set Z := m * k * q
  have hZ : 1 ≤ Z := by
    have : 1 ≤ m * k := by nlinarith
    simp only [Z]; nlinarith
  set D := 1 / δ ^ 2
  have hD : 1 ≤ D := by
    simp only [D]; rw [le_div_iff₀ (by positivity)]; nlinarith
  have e1 : 256 * N ^ 4 * (Z * L) / δ ^ 2 = 256 * N ^ 4 * Z * L * D := by
    simp only [D]; field_simp
  have e2 : 128 * N ^ 2 / δ ^ 2 * L = 128 * N ^ 2 * L * D := by simp only [D]; field_simp
  rw [e1]
  rw [e2] at hT
  have hmN : m * N * k * q = Z * N := by simp only [Z]; ring
  rw [hmN]
  have hN2 : 1 ≤ N ^ 2 := by nlinarith
  have hLD : 1 ≤ L * D := by nlinarith
  have h1 : Z * N * T * N ≤ Z * N ^ 2 * (128 * N ^ 2 * L * D + 1) := by
    have : Z * N * T * N = Z * N ^ 2 * T := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hT (by positivity)
  have h2 : Z * N ^ 2 + N ≤ 128 * N ^ 4 * Z * L * D := by
    have a : Z * N ^ 2 * 1 ≤ Z * N ^ 2 * (N ^ 2 * (L * D)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have b : N ≤ Z * N ^ 2 := by nlinarith
    nlinarith
  nlinarith

/-- The fourth root: `((M + 1)N)^{1/4} ≤ 4N (mkqL)^{1/4} δ^{-1/2}`. -/
theorem M_bound_root {m N k q δ L T : ℝ} (hm : 1 ≤ m) (hN : 1 ≤ N) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hL : 1 ≤ L) (hT0 : 0 ≤ T) (hT : T ≤ 128 * N ^ 2 / δ ^ 2 * L + 1) :
    ((m * N * k * q * T + 1) * N) ^ ((1 : ℝ) / 4) ≤
      4 * N * (m * k * q * L) ^ ((1 : ℝ) / 4) / Real.sqrt δ := by
  have hb := M_bound hm hN hk hq hδ0 hδ1 hL hT0 hT
  have hZ : 0 ≤ m * k * q * L := by positivity
  set R := 4 * N * (m * k * q * L) ^ ((1 : ℝ) / 4) / Real.sqrt δ
  have hR : 0 ≤ R := by positivity
  have hR4 : R ^ 4 = 256 * N ^ 4 * (m * k * q * L) / δ ^ 2 := by
    have e1 : ((m * k * q * L) ^ ((1 : ℝ) / 4)) ^ 4 = m * k * q * L := by
      rw [← rpow_natCast, ← rpow_mul hZ]; norm_num
    have e2 : Real.sqrt δ ^ 4 = δ ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hδ0.le]
    simp only [R]
    rw [div_pow, mul_pow, mul_pow, e1, e2]
    ring
  have hroot : (R ^ 4) ^ ((1 : ℝ) / 4) = R := by
    rw [← rpow_natCast, ← rpow_mul hR]; norm_num
  calc ((m * N * k * q * T + 1) * N) ^ ((1 : ℝ) / 4) ≤ (R ^ 4) ^ ((1 : ℝ) / 4) :=
        rpow_le_rpow (by positivity) (hR4 ▸ hb) (by norm_num)
    _ = R := hroot

/-- `M = mNkqT ≥ 20m/δ` when `T ≥ 128N²δ^{-2}L` with `L ≥ 1`. -/
theorem M_ge {m N k q δ L T : ℝ} (hm : 1 ≤ m) (hN : 1 ≤ N) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hL : 1 ≤ L) (hT : 128 * N ^ 2 / δ ^ 2 * L ≤ T) :
    20 * m / δ ≤ m * N * k * q * T := by
  have hD : 1 / δ ≤ 1 / δ ^ 2 := by
    apply one_div_le_one_div_of_le (by positivity); nlinarith
  have h1 : 128 / δ ^ 2 ≤ T := by
    have : 128 / δ ^ 2 ≤ 128 * N ^ 2 / δ ^ 2 * L := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
    linarith
  have h2 : 20 / δ ≤ 128 / δ ^ 2 := by
    rw [div_le_div_iff₀ hδ0 (by positivity)]; nlinarith
  have hT0 : 0 ≤ T := le_trans (by positivity) h1
  have h3 : T ≤ N * k * q * T := by
    have : 1 ≤ N * k * q := by
      have : 1 ≤ N * k := by nlinarith
      nlinarith
    nlinarith
  calc 20 * m / δ = m * (20 / δ) := by ring
    _ ≤ m * T := mul_le_mul_of_nonneg_left (h2.trans h1) (by linarith)
    _ ≤ m * (N * k * q * T) := mul_le_mul_of_nonneg_left h3 (by linarith)
    _ = m * N * k * q * T := by ring

/-- `ln(20m/δ) ≥ 1` for `m ≥ 1` and `0 < δ ≤ 1`. -/
theorem log_ratio_ge_one {m δ : ℝ} (hm : 1 ≤ m) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 ≤ log (20 * m / δ) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have : 20 ≤ 20 * m / δ := by rw [le_div_iff₀ hδ0]; nlinarith
  have := exp_one_lt_d9
  linarith

/-- The hypothesis of Lemma 8 follows from `α²q² ≥ 4N ln(20m/δ)`:
`(2/π)(N ln 5 + L' + 1) ≤ 4NL'` for `N ≥ 1` and `L' ≥ 1`. -/
theorem lemma8_cond {N L' : ℝ} (hN : 1 ≤ N) (hL : 1 ≤ L') :
    2 / π * (N * log 5 + L' + 1) ≤ 4 * N * L' := by
  have h5 : log 5 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have e : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    have := exp_one_gt_d9
    nlinarith
  have hpi : 2 / π ≤ 1 := by rw [div_le_one pi_pos]; linarith [pi_gt_three]
  have hpos : 0 ≤ N * log 5 + L' + 1 := by
    have := log_nonneg (show (1 : ℝ) ≤ 5 by norm_num); nlinarith
  calc 2 / π * (N * log 5 + L' + 1) ≤ 1 * (N * log 5 + L' + 1) :=
        mul_le_mul_of_nonneg_right hpi hpos
    _ ≤ 4 * N * L' := by nlinarith

/-- `m₁ = M + ln(8/3) ≤ M + 1`. -/
theorem m1_le (M : ℝ) : M + log (8 / 3) ≤ M + 1 := by
  have : log (8 / 3) ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := exp_one_gt_d9
    linarith
  linarith

/-- `nM ln(2/α) ≥ 4/3` for `n ≥ 2`, `M ≥ 1` and `0 < α < 1`. -/
theorem eps_cond {n M α : ℝ} (hn : 2 ≤ n) (hM : 1 ≤ M) (hα0 : 0 < α) (hα1 : α < 1) :
    4 / 3 ≤ n * M * log (2 / α) := by
  have h2 : log 2 ≤ log (2 / α) := log_le_log (by norm_num) (by rw [le_div_iff₀ hα0]; linarith)
  have := log_two_gt_d9
  have h3 : 2 * 1 * log 2 ≤ n * M * log (2 / α) := by
    have : 0 ≤ log 2 := by linarith
    have hnM : 2 * 1 ≤ n * M := by nlinarith
    nlinarith
  linarith

/-- The hypotheses of `l_bounds` are satisfiable, and both bounds are attained. -/
theorem l_bounds_example :
    (⌈1 / (2 * (1 / 4 : ℝ))⌉₊ : ℝ) * (1 / 4) = 1 / 2 ∧ (⌈1 / (2 * (3 / 4 : ℝ))⌉₊ : ℝ) * (3 / 4) = 3 / 4 := by
  constructor
  · rw [show (1 : ℝ) / (2 * (1 / 4)) = (2 : ℕ) by norm_num, Nat.ceil_natCast]; norm_num
  · have : ⌈1 / (2 * (3 / 4 : ℝ))⌉₊ = 1 := by
      rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
    rw [this]; norm_num

/-- The hypotheses of `decode_5a` are satisfiable: `θ₀ = 1`, `Θ = Θ' = 1`, `A = A' = u/2`, `u = 1`
in `ℝ`. -/
theorem decode_5a_example :
    (0 : ℝ) < 1 ∧ 0.4 * (1 : ℝ) ≤ 1 ∧ |(1 : ℝ) - 1| ≤ 1 / 400 ∧ ‖(1 / 2 : ℝ) - 1 / 2‖ ≤ 1 / 400 ∧
      ‖(2 / (1 : ℝ)) • (1 / 2 : ℝ) - 1‖ ≤ 1 / 8 ∧ ‖(1 : ℝ)‖ ≤ 1 := by
  norm_num

/-- The hypotheses of `hoeffding_lemma2` (`δ = 1`, `κ = e^{-π}`), `kl_coord` (`ρ = 1`, `y = 1`),
`M_bound` (all parameters `1`, `T = 0`), `smoothing_sum` (`N = 0`, `L = 0`, `P = 2`) and
`telescope` (`v j = j`, `N = 1`, `c = 1`) are satisfiable. -/
theorem hyps_satisfiable :
    ((0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧ exp (-π) ≤ exp (-π)) ∧
      ((0 : ℝ) < 1 ∧ 1 / (1 + 1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1) ∧
      ((0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 128 * 1 ^ 2 / 1 ^ 2 * 1 + 1) ∧
      ((0 : ℝ) ≤ 0 ∧ 2 * (((0 : ℕ) : ℝ) * log 5 + 0 + 1) ≤ 2) ∧
      ((1 : ℝ) ≤ |((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)|) := by
  norm_num

end MlweConstants
