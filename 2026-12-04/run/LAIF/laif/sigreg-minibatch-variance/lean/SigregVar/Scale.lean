import LejepaDyn.Batch

/-!
# Minibatch SIGReg: the expected statistic in the scale direction

For a slice of `N` independent samples with law `N(0, s)`, the expected value of `N` times the statistic is
`h_N(s) = N D(s) + B(s)` (`LejepaDyn.expected_stat_gaussian`), with derivative `h_N' = N D' + B'`
(`LejepaDyn.hasDerivAt_hN`). This file locates the minimizer of `h_N`:

* `epD'_one_eq`, `epB'_one_eq`: `D'(1) = 0` and `B'(1) = 2 D''(1)`, so `h_N'(1) = B'(1) > 0` for every `N`.
* `hN'_pos`: `h_N' > 0` on `[1, ∞)` for `N ≥ 0`.
* `hN'_neg`: `h_N' < 0` on `[1/2, 1 - 4/N]` for `N > 0`.
* `hN_strictMonoOn`, `hN_strictAntiOn`: `h_N` increases strictly on `[1, ∞)` and decreases strictly on
  `[1/2, 1 - 4/N]`.
* `argmin_mem`: for `N ≥ 8`, every minimizer of `h_N` on `[1/2, ∞)` lies in `[1 - 4/N, 1]`.
-/

open Real Set

namespace SigregVar

open SigregDim LejepaDyn

/-- For `0 < a ≤ b`: `a^{-3/2} - b^{-3/2} ≥ (3/2) b^{-5/2} (b - a)`. -/
lemma rpow_gap {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    3 / 2 * b ^ (-(5 / 2 : ℝ)) * (b - a) ≤ a ^ (-(3 / 2 : ℝ)) - b ^ (-(3 / 2 : ℝ)) := by
  set c := 3 / 2 * b ^ (-(5 / 2 : ℝ))
  set g : ℝ → ℝ := fun x => x ^ (-(3 / 2 : ℝ)) - b ^ (-(3 / 2 : ℝ)) - c * (b - x) with hg
  have hd : ∀ x, 0 < x → HasDerivAt g (-(3 / 2) * x ^ (-(5 / 2 : ℝ)) + c) x := by
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) (-(3 / 2) * x ^ (-(3 / 2 : ℝ) - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    have h2 : HasDerivAt (fun x : ℝ => c * (b - x)) (c * (-1)) x :=
      ((hasDerivAt_id x).const_sub b).const_mul c
    have e : (-(3 / 2 : ℝ) - 1) = -(5 / 2) := by norm_num
    rw [e] at h1
    convert (h1.sub_const (b ^ (-(3 / 2 : ℝ)))).sub h2 using 1
    ring
  have hanti : AntitoneOn g (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · intro x hx
      exact (hd x (ha.trans_le hx.1)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hd x (ha.trans hx.1)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := ha.trans hx.1
      rw [(hd x hx0).deriv]
      have : b ^ (-(5 / 2 : ℝ)) ≤ x ^ (-(5 / 2 : ℝ)) := rpow_le_rpow_of_nonpos hx0 hx.2.le (by norm_num)
      simp only [c]
      linarith
  have key := hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  simp only [hg, sub_self, mul_zero, sub_zero] at key
  linarith

/-- `D'(1) = 0`. -/
lemma epD'_one_eq : epD' 1 = 0 := by
  unfold epD'
  rw [show (1 : ℝ) + 2 = 3 by norm_num, show 2 * (1 : ℝ) + 1 = 3 by norm_num]
  ring

/-- `D''(1) = √(2π) (3/2) 3^{-5/2}`. -/
lemma epD''_one : epD'' 1 = √(2 * π) * (3 / 2 * (3 : ℝ) ^ (-(5 / 2 : ℝ))) := by
  unfold epD''
  rw [show (1 : ℝ) + 2 = 3 by norm_num, show 2 * (1 : ℝ) + 1 = 3 by norm_num]
  ring

lemma epD''_one_pos : 0 < epD'' 1 := by
  rw [epD''_one]
  exact mul_pos (Real.sqrt_pos.2 (by positivity)) (by positivity)

/-- **The bias identity.** `B'(1) = 2 D''(1)`. -/
theorem epB'_one_eq : epB' 1 = 2 * epD'' 1 := by
  rw [epD''_one]
  unfold epB'
  rw [show 2 * (1 : ℝ) + 1 = 3 by norm_num]
  have h : (3 : ℝ) ^ (-(3 / 2 : ℝ)) = 3 * (3 : ℝ) ^ (-(5 / 2 : ℝ)) := by
    rw [show (-(3 / 2 : ℝ)) = 1 + (-(5 / 2 : ℝ)) by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
  rw [h]
  ring

/-- `D'(s) ≤ -D''(1) (1 - s)` on `[0, 1]`. -/
lemma epD'_le_lin {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : epD' s ≤ -(epD'' 1 * (1 - s)) := by
  have h := rpow_gap (by linarith : (0 : ℝ) < 2 * s + 1) (by linarith : 2 * s + 1 ≤ s + 2)
  have hb : (3 : ℝ) ^ (-(5 / 2 : ℝ)) ≤ (s + 2) ^ (-(5 / 2 : ℝ)) :=
    rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
  have h1s : 0 ≤ 1 - s := by linarith
  rw [show s + 2 - (2 * s + 1) = 1 - s by ring] at h
  have h' : 3 / 2 * (3 : ℝ) ^ (-(5 / 2 : ℝ)) * (1 - s) ≤ (2 * s + 1) ^ (-(3 / 2 : ℝ)) - (s + 2) ^ (-(3 / 2 : ℝ)) := by
    nlinarith [mul_le_mul_of_nonneg_right hb h1s]
  rw [epD''_one]
  unfold epD'
  nlinarith [mul_le_mul_of_nonneg_left h' sqrt_two_pi_nonneg]

/-- `B'(s) ≤ B'(1/2)` for `s ≥ 1/2`. -/
lemma epB'_le_half {s : ℝ} (hs : 1 / 2 ≤ s) : epB' s ≤ epB' (1 / 2) := by
  unfold epB'
  have : (2 * s + 1) ^ (-(3 / 2 : ℝ)) ≤ (2 * (1 / 2 : ℝ) + 1) ^ (-(3 / 2 : ℝ)) :=
    rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by norm_num)
  exact mul_le_mul_of_nonneg_left this sqrt_two_pi_nonneg

/-- `B'(1/2) < 4 D''(1)`, from `2^{-3/2} < 6 · 3^{-5/2}`. -/
lemma epB'_half_lt : epB' (1 / 2) < 4 * epD'' 1 := by
  rw [epD''_one]
  unfold epB'
  rw [show 2 * (1 / 2 : ℝ) + 1 = 2 by norm_num]
  set u := (2 : ℝ) ^ (-(3 / 2 : ℝ))
  set v := (3 : ℝ) ^ (-(5 / 2 : ℝ))
  have hu : u ^ 2 = 1 / 8 := by
    simp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (-(3 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  have hv : v ^ 2 = 1 / 243 := by
    simp only [v]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (-(5 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  have hu0 : 0 < u := by positivity
  have hv0 : 0 < v := by positivity
  have huv : u < 6 * v := by nlinarith
  have hs : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  nlinarith [mul_lt_mul_of_pos_left huv hs]

/-- `h_N' > 0` on `[1, ∞)` for `N ≥ 0`. -/
theorem hN'_pos {N : ℝ} (hN0 : 0 ≤ N) {s : ℝ} (hs : 1 ≤ s) : 0 < hN' N s := by
  unfold hN'
  have hD : 0 ≤ epD' s := by
    unfold epD'
    have : (2 * s + 1) ^ (-(3 / 2 : ℝ)) ≤ (s + 2) ^ (-(3 / 2 : ℝ)) :=
      rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    exact mul_nonneg sqrt_two_pi_nonneg (by linarith)
  have hB : 0 < epB' s := by
    unfold epB'
    exact mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.rpow_pos_of_pos (by linarith) _)
  nlinarith [mul_nonneg hN0 hD]

/-- `h_N' < 0` on `[1/2, 1 - 4/N]` for `N > 0`. -/
theorem hN'_neg {N : ℝ} (hN0 : 0 < N) {s : ℝ} (hs : 1 / 2 ≤ s) (hsN : s ≤ 1 - 4 / N) : hN' N s < 0 := by
  unfold hN'
  have h4N : 0 < 4 / N := by positivity
  have hs1 : s ≤ 1 := by linarith
  have h1 := epD'_le_lin (by linarith) hs1
  have h2 := epB'_le_half hs
  have h3 := epB'_half_lt
  have hD2 := epD''_one_pos
  have h4 : 4 ≤ (1 - s) * N := by
    have : 4 / N ≤ 1 - s := by linarith
    rwa [div_le_iff₀ hN0] at this
  nlinarith [mul_le_mul_of_nonneg_left h1 hN0.le, mul_le_mul_of_nonneg_left h4 hD2.le]

/-- `h_N` increases strictly on `[1, ∞)` for `N ≥ 0`. -/
theorem hN_strictMonoOn {N : ℝ} (hN0 : 0 ≤ N) : StrictMonoOn (hN N) (Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 1)
  · intro x hx
    exact (hasDerivAt_hN N (by linarith [mem_Ici.1 hx] : (0 : ℝ) ≤ x)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(hasDerivAt_hN N (by linarith [mem_Ioi.1 hx] : (0 : ℝ) ≤ x)).deriv]
    exact hN'_pos hN0 (le_of_lt hx)

/-- `h_N` decreases strictly on `[1/2, 1 - 4/N]` for `N > 0`. -/
theorem hN_strictAntiOn {N : ℝ} (hN0 : 0 < N) : StrictAntiOn (hN N) (Icc (1 / 2) (1 - 4 / N)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · intro x hx
    exact (hasDerivAt_hN N (by linarith [hx.1] : (0 : ℝ) ≤ x)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_hN N (by linarith [hx.1] : (0 : ℝ) ≤ x)).deriv]
    exact hN'_neg hN0 hx.1.le hx.2.le

/-- **Location of the minimizer.** For `N ≥ 8`, every minimizer of the expected statistic `h_N = N D + B` over
`[1/2, ∞)` lies in `[1 - 4/N, 1]`. -/
theorem argmin_mem {N : ℝ} (hN8 : 8 ≤ N) {s : ℝ} (hs : 1 / 2 ≤ s)
    (hmin : ∀ x, 1 / 2 ≤ x → hN N s ≤ hN N x) : 1 - 4 / N ≤ s ∧ s ≤ 1 := by
  have hN0 : 0 < N := by linarith
  have hq : 1 / 2 ≤ 1 - 4 / N := by
    have : 4 / N ≤ 1 / 2 := by rw [div_le_iff₀ hN0]; linarith
    linarith
  constructor
  · by_contra h
    push_neg at h
    have := hN_strictAntiOn hN0 ⟨hs, h.le⟩ ⟨hq, le_rfl⟩ h
    linarith [hmin _ hq]
  · by_contra h
    push_neg at h
    have := hN_strictMonoOn hN0.le self_mem_Ici (mem_Ici.2 h.le) h
    linarith [hmin 1 (by norm_num)]

/-! ### Non-vacuity -/

/-- The hypothesis of `argmin_mem` can hold: for `N ≥ 0`, `h_N` attains its minimum over `[1/2, ∞)`. -/
theorem argmin_exists {N : ℝ} (hN0 : 0 ≤ N) :
    ∃ s, 1 / 2 ≤ s ∧ ∀ x, 1 / 2 ≤ x → hN N s ≤ hN N x := by
  have hc : ContinuousOn (hN N) (Icc (1 / 2) 1) := fun x hx =>
    (hasDerivAt_hN N (by linarith [hx.1] : (0 : ℝ) ≤ x)).continuousAt.continuousWithinAt
  obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by norm_num)) hc
  refine ⟨s, hs.1, fun x hx => ?_⟩
  rcases le_or_gt x 1 with h | h
  · exact isMinOn_iff.1 hmin x ⟨hx, h⟩
  · have h1 : hN N s ≤ hN N 1 := isMinOn_iff.1 hmin 1 ⟨by norm_num, le_rfl⟩
    have h2 := hN_strictMonoOn hN0 self_mem_Ici (mem_Ici.2 h.le) h
    linarith

/-- The conclusion of `argmin_mem` has content: for `N > 8`, `h_N(1 - 4/N) < h_N(1/2)`, so the point `1/2` of the
domain is not a minimizer. -/
theorem half_not_min {N : ℝ} (hN8 : 8 < N) : hN N (1 - 4 / N) < hN N (1 / 2) := by
  have hN0 : 0 < N := by linarith
  have hq : 1 / 2 < 1 - 4 / N := by
    have : 4 / N < 1 / 2 := by rw [div_lt_iff₀ hN0]; linarith
    linarith
  exact hN_strictAntiOn hN0 ⟨le_rfl, hq.le⟩ ⟨hq.le, le_rfl⟩ hq

end SigregVar
