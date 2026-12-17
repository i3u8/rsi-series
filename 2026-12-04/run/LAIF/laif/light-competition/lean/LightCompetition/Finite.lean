import Mathlib

/-!
# Light competition with intraspecific growth variation: finitely many coexisting species

In the annual light-competition model with a random individual growth factor, the per-capita growth of a species
with trait `u` (the logarithm of its height coefficient) is `F * K u * J u`: `K u` is its crown coefficient and
`J u` is the crown-weighted light factor, a convolution of a bounded function with the density of the growth
factor. Species present at an equilibrium have `F * K u * J u = 1`. When `K` and `J` are real-analytic and the
crown coefficient vanishes at the tall end of the trade-off, only finitely many traits in any compact range satisfy
this equation, so every equilibrium holds finitely many species.

Also included: the stability factor of the strict hierarchy, `x / ((1 + x) log (1 + x)) ∈ (0, 1)`, and the
arithmetic step of the uniform species bound.
-/

namespace LightCompetition

open Set Filter Topology

/-- Isolated zeros: a function analytic on an open interval and nonzero at one of its points has finitely many
zeros in every compact subinterval. -/
theorem finite_zeros_of_analytic {a b c d x₀ : ℝ} {h : ℝ → ℝ} (hh : AnalyticOnNhd ℝ h (Ioo a b))
    (hc : a < c) (hd : d < b) (hx₀ : x₀ ∈ Ioo a b) (hne : h x₀ ≠ 0) :
    {u ∈ Icc c d | h u = 0}.Finite := by
  by_contra hinf
  obtain ⟨x, hxK, hacc⟩ :=
    Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc (fun u hu => hu.1)
  have hxU : x ∈ Ioo a b := ⟨lt_of_lt_of_le hc hxK.1, lt_of_le_of_lt hxK.2 hd⟩
  have hfreq : ∃ᶠ z in 𝓝[≠] x, h z = 0 := by
    rw [accPt_iff_frequently] at hacc
    rw [frequently_nhdsWithin_iff]
    exact hacc.mono fun z hz => ⟨hz.2.2, hz.1⟩
  exact hne (hh.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_Ioo hxU hfreq hx₀)

/-- Finite diversity: if the crown coefficient `K ≥ 0` and the light factor `J ≤ Jmax` are analytic on `(a, b)`
and `K → 0` at the tall end `b`, then the traits in `[c, d] ⊂ (a, b)` with per-capita growth `F K J = 1` form a
finite set. -/
theorem finite_coexisting {a b c d F Jmax : ℝ} {K J : ℝ → ℝ} (hK : AnalyticOnNhd ℝ K (Ioo a b))
    (hJ : AnalyticOnNhd ℝ J (Ioo a b)) (hK0 : ∀ u ∈ Ioo a b, 0 ≤ K u)
    (hJm : ∀ u ∈ Ioo a b, J u ≤ Jmax) (hF : 0 ≤ F) (hlim : Tendsto K (𝓝[<] b) (𝓝 0))
    (hab : a < b) (hc : a < c) (hd : d < b) :
    {u ∈ Icc c d | F * K u * J u = 1}.Finite := by
  have hM : 0 < F * |Jmax| + 1 := by positivity
  have hsmall : ∀ᶠ u in 𝓝[<] b, K u < 1 / (F * |Jmax| + 1) :=
    hlim (Iio_mem_nhds (by positivity))
  obtain ⟨x₀, hx₀K, hx₀U⟩ := (hsmall.and (Ioo_mem_nhdsLT hab)).exists
  have hlt : F * K x₀ * J x₀ < 1 := by
    have h1 : F * K x₀ * J x₀ ≤ F * K x₀ * |Jmax| :=
      mul_le_mul_of_nonneg_left ((hJm x₀ hx₀U).trans (le_abs_self _))
        (mul_nonneg hF (hK0 x₀ hx₀U))
    have h2 : K x₀ * (F * |Jmax| + 1) < 1 := by rwa [lt_div_iff₀ hM] at hx₀K
    nlinarith [hK0 x₀ hx₀U, abs_nonneg Jmax, mul_nonneg hF (abs_nonneg Jmax)]
  have han : AnalyticOnNhd ℝ (fun u => F * K u * J u - 1) (Ioo a b) := fun u hu =>
    (((analyticAt_const.mul (hK u hu)).mul (hJ u hu)).sub analyticAt_const)
  have := finite_zeros_of_analytic han hc hd hx₀U (by show F * K x₀ * J x₀ - 1 ≠ 0; linarith)
  simpa [sub_eq_zero] using this

/-- Finite diversity on a half-line: the same conclusion when the trade-off is analytic on `(a, ∞)` and the crown
coefficient tends to `0` as the height coefficient grows without bound (for example `k = c r^(-1/a)`). -/
theorem finite_coexisting_atTop {a c d F Jmax : ℝ} {K J : ℝ → ℝ} (hK : AnalyticOnNhd ℝ K (Ioi a))
    (hJ : AnalyticOnNhd ℝ J (Ioi a)) (hK0 : ∀ u ∈ Ioi a, 0 ≤ K u)
    (hJm : ∀ u ∈ Ioi a, J u ≤ Jmax) (hF : 0 ≤ F) (hlim : Tendsto K atTop (𝓝 0)) (hc : a < c) :
    {u ∈ Icc c d | F * K u * J u = 1}.Finite := by
  have hM : 0 < F * |Jmax| + 1 := by positivity
  have hsmall : ∀ᶠ u in atTop, K u < 1 / (F * |Jmax| + 1) :=
    hlim.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨x₀, hx₀K, hx₀U⟩ := (hsmall.and (eventually_gt_atTop (max a d))).exists
  have hx₀a : x₀ ∈ Ioi a := lt_of_le_of_lt (le_max_left a d) hx₀U
  have hsub : AnalyticOnNhd ℝ (fun u => F * K u * J u - 1) (Ioo a (x₀ + 1)) := fun u hu =>
    (((analyticAt_const.mul (hK u hu.1)).mul (hJ u hu.1)).sub analyticAt_const)
  have hlt : F * K x₀ * J x₀ < 1 := by
    have h1 : F * K x₀ * J x₀ ≤ F * K x₀ * |Jmax| :=
      mul_le_mul_of_nonneg_left ((hJm x₀ hx₀a).trans (le_abs_self _)) (mul_nonneg hF (hK0 x₀ hx₀a))
    have h2 : K x₀ * (F * |Jmax| + 1) < 1 := by rwa [lt_div_iff₀ hM] at hx₀K
    nlinarith [hK0 x₀ hx₀a, abs_nonneg Jmax, mul_nonneg hF (abs_nonneg Jmax)]
  have hd' : d < x₀ + 1 := by have := le_max_right a d; linarith
  have := finite_zeros_of_analytic hsub hc hd' ⟨hx₀a, by linarith⟩ (by show F * K x₀ * J x₀ - 1 ≠ 0; linarith)
  simpa [sub_eq_zero] using this

/-- Content: without the vanishing of the crown coefficient the conclusion fails, since a constant per-capita
growth of one makes every trait in `[c, d]` a solution. -/
theorem not_finite_of_constant {c d : ℝ} (hcd : c < d) :
    ¬ {u ∈ Icc c d | (1 : ℝ) * 1 * 1 = 1}.Finite := by
  have h : {u ∈ Icc c d | (1 : ℝ) * 1 * 1 = 1} = Icc c d := by ext u; simp
  rw [h]; exact Set.Icc_infinite hcd

/-- Non-vacuity: the hypotheses of `finite_coexisting` hold for `K u = 1 - u` and `J = 1/2` on `(0, 1)` with
`F = 4`, and the trait `1/2` solves `F K J = 1`. -/
theorem finite_coexisting_nonvacuous :
    AnalyticOnNhd ℝ (fun u : ℝ => 1 - u) (Ioo 0 1) ∧ (∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ 1 - u) ∧
    Tendsto (fun u : ℝ => 1 - u) (𝓝[<] 1) (𝓝 0) ∧
    (1/2 : ℝ) ∈ {u ∈ Icc (1/4 : ℝ) (3/4) | 4 * (1 - u) * (1/2) = 1} := by
  refine ⟨fun u _ => analyticAt_const.sub analyticAt_id, fun u hu => by linarith [hu.2], ?_, ?_⟩
  · have : Tendsto (fun u : ℝ => 1 - u) (𝓝 1) (𝓝 (1 - 1)) := tendsto_const_nhds.sub tendsto_id
    simpa using this.mono_left nhdsWithin_le_nhds
  · refine ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- Stability of the strict hierarchy: the diagonal Jacobian entry `x / ((1 + x) log (1 + x))` lies in `(0, 1)`
for every `x > 0`. -/
theorem hierarchy_factor {x : ℝ} (hx : 0 < x) :
    0 < x / ((1 + x) * Real.log (1 + x)) ∧ x / ((1 + x) * Real.log (1 + x)) < 1 := by
  have hy : 0 < 1 + x := by linarith
  have hlog0 : 0 < Real.log (1 + x) := Real.log_pos (by linarith)
  have hkey : x / (1 + x) < Real.log (1 + x) := by
    have hne : -Real.log (1 + x) ≠ 0 := by linarith
    have h := Real.add_one_lt_exp hne
    rw [Real.exp_neg, Real.exp_log hy] at h
    have : x / (1 + x) = 1 - (1 + x)⁻¹ := by field_simp; ring
    linarith
  have hden : 0 < (1 + x) * Real.log (1 + x) := mul_pos hy hlog0
  refine ⟨div_pos hx hden, (div_lt_one hden).2 ?_⟩
  rw [div_lt_iff₀ hy] at hkey
  linarith

/-- Arithmetic step of the uniform species bound: `log (e^A + 2 e^B) ≤ A + B + log 3` for `A, B ≥ 0`. -/
theorem log_sum_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Real.log (Real.exp A + 2 * Real.exp B) ≤ A + B + Real.log 3 := by
  have eA : 1 ≤ Real.exp A := Real.one_le_exp hA
  have eB : 1 ≤ Real.exp B := Real.one_le_exp hB
  have hle : Real.exp A + 2 * Real.exp B ≤ 3 * (Real.exp A * Real.exp B) := by nlinarith
  calc Real.log (Real.exp A + 2 * Real.exp B) ≤ Real.log (3 * (Real.exp A * Real.exp B)) :=
        Real.log_le_log (by positivity) hle
    _ = A + B + Real.log 3 := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_exp, Real.log_exp]; ring

end LightCompetition
