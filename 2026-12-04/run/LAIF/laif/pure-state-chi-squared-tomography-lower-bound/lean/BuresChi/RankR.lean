import Mathlib

/-!
# Deterministic steps of the rank-r lower bound for tomography in Bures chi-squared divergence

In the eigenbasis of the estimate `σ = diag s`, `S` holds the top `r` eigenvectors and `C` the rest,
`δ = ∑_C sᵢ`, `μ = ∑_C ρᵢᵢ` and `Q_CC(ρ) = ∑_{i,j ∈ C} 2|ρᵢⱼ|²/(sᵢ + sⱼ)`.

* `cauchy_psd`, `cauchy_psd_complex`: the Cauchy matrix `1/(sᵢ + sⱼ)` with `sᵢ > 0` is positive
  semidefinite.
* `cross_terms`: for `ρ = ∑ₖ aₖ aₖ*`, every cross term between `aₖ` and `aₗ` in `∑ᵢⱼ |ρᵢⱼ|²/(sᵢ + sⱼ)` is
  nonnegative, so the form is at least `∑ₖ ∑ᵢⱼ |aₖᵢ conj aₖⱼ|²/(sᵢ + sⱼ)`.
* `titu_C`, `diag_S`: `∑_C (ρᵢᵢ - sᵢ)²/sᵢ ≥ (μ - δ)²/δ` and `∑_S ρᵢᵢ²/sᵢ ≥ 1 - 2μ + δ`.
* `success_forces`: if the divergence `D ≤ ε` satisfies `D ≥ δ`, `D ≥ (μ - δ)²/δ` and
  `D ≥ Q_CC - 2μ + δ`, then `δ ≤ ε`, `μ ≤ 2ε` and `Q_CC ≤ 5ε`.
* `good_count`: if `n` copies are split as `∑ₖ nₖ = n` over `r` indices, at least `(1 - 1/β) r` of
  them have `nₖ ≤ β n/r`.
* `per_index`, `sum_good`: the bound `(∑_C E)³/(T² ∑_C Eᵢ sᵢ)` under the three tail events, and the sum
  over the good indices.
* `final_bound`: the constants `β = 1.5`, `θ = 0.85`, `a = 0.53`, `b = 2.35`, `c = 9.67` give
  `n > √r (d - r)^{3/2}/(285 ε) - r d`.
-/

open Finset MeasureTheory Real Set

namespace BuresChi

/-! ## Cauchy matrix and cross terms -/

/-- The Cauchy matrix `1/(sᵢ + sⱼ)` is positive semidefinite. -/
theorem cauchy_psd {ι : Type*} [Fintype ι] (s u : ι → ℝ) (hs : ∀ i, 0 < s i) :
    0 ≤ ∑ i, ∑ j, u i * u j / (s i + s j) := by
  have hneg : ∀ i j, -(s i + s j) < 0 := fun i j => by linarith [hs i, hs j]
  have hint : ∀ i j, Integrable (fun t : ℝ => u i * u j * rexp (-(s i + s j) * t))
      (volume.restrict (Ioi 0)) := fun i j =>
    (integrableOn_exp_mul_Ioi (hneg i j) 0).const_mul _
  have key : ∀ i j, u i * u j / (s i + s j) =
      ∫ t in Ioi (0:ℝ), u i * u j * rexp (-(s i + s j) * t) := by
    intro i j
    rw [integral_const_mul, integral_exp_mul_Ioi (hneg i j) 0]
    have : s i + s j ≠ 0 := by linarith [hs i, hs j]
    field_simp
    simp
  simp_rw [key]
  have hswap : ∑ i, ∑ j, ∫ t in Ioi (0:ℝ), u i * u j * rexp (-(s i + s j) * t) =
      ∫ t in Ioi (0:ℝ), ∑ i, ∑ j, u i * u j * rexp (-(s i + s j) * t) := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_finsetSum _ (fun j _ => hint i j)]
  rw [hswap]
  refine integral_nonneg (fun t => ?_)
  have hsq : ∑ i, ∑ j, u i * u j * rexp (-(s i + s j) * t) =
      (∑ i, u i * rexp (-s i * t)) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [show -(s i + s j) * t = -s i * t + -s j * t by ring, exp_add]; ring
  simp only
  rw [hsq]; exact sq_nonneg _

/-- Complex form: `Re ∑ᵢⱼ conj(xᵢ) xⱼ/(sᵢ + sⱼ) ≥ 0`. -/
theorem cauchy_psd_complex {ι : Type*} [Fintype ι] (s : ι → ℝ) (x : ι → ℂ) (hs : ∀ i, 0 < s i) :
    0 ≤ ∑ i, ∑ j, (starRingEnd ℂ (x i) * x j).re / (s i + s j) := by
  have e : ∀ i j, (starRingEnd ℂ (x i) * x j).re / (s i + s j) =
      (x i).re * (x j).re / (s i + s j) + (x i).im * (x j).im / (s i + s j) := by
    intro i j; simp [Complex.mul_re]; ring
  simp_rw [e, Finset.sum_add_distrib]
  exact add_nonneg (cauchy_psd s _ hs) (cauchy_psd s _ hs)

lemma norm_sq_re (w : ℂ) : ‖w‖ ^ 2 = (w * starRingEnd ℂ w).re := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

/-- Cross terms: `∑ᵢⱼ |∑ₖ aₖᵢ conj aₖⱼ|²/(sᵢ + sⱼ) ≥ ∑ₖ ∑ᵢⱼ |aₖᵢ conj aₖⱼ|²/(sᵢ + sⱼ)`. -/
theorem cross_terms {ι κ : Type*} [Fintype ι] [Fintype κ] (s : ι → ℝ) (hs : ∀ i, 0 < s i)
    (a : κ → ι → ℂ) :
    ∑ k, ∑ i, ∑ j, ‖a k i * starRingEnd ℂ (a k j)‖ ^ 2 / (s i + s j) ≤
      ∑ i, ∑ j, ‖∑ k, a k i * starRingEnd ℂ (a k j)‖ ^ 2 / (s i + s j) := by
  set z : κ → ι → ι → ℂ := fun k i j => a k i * starRingEnd ℂ (a k j) with hz
  set F : κ → κ → ℝ := fun k l =>
    ∑ i, ∑ j, (z k i j * starRingEnd ℂ (z l i j)).re / (s i + s j) with hF
  have swap4 : ∀ f : ι → ι → κ → κ → ℝ,
      ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
    intro f
    calc ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ i, ∑ k, ∑ j, ∑ l, f i j k l :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ i, ∑ k, ∑ l, ∑ j, f i j k l :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => Finset.sum_comm))
      _ = ∑ k, ∑ i, ∑ l, ∑ j, f i j k l := Finset.sum_comm
      _ = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
  have hR : ∑ i, ∑ j, ‖∑ k, z k i j‖ ^ 2 / (s i + s j) = ∑ k, ∑ l, F k l := by
    have : ∀ i j, ‖∑ k, z k i j‖ ^ 2 / (s i + s j) =
        ∑ k, ∑ l, (z k i j * starRingEnd ℂ (z l i j)).re / (s i + s j) := by
      intro i j
      rw [norm_sq_re, map_sum, Finset.sum_mul_sum, Complex.re_sum, Finset.sum_div]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Complex.re_sum, Finset.sum_div]
    simp_rw [this, hF]
    exact swap4 _
  have hdiag : ∀ k, ∑ i, ∑ j, ‖z k i j‖ ^ 2 / (s i + s j) = F k k := by
    intro k; simp_rw [hF, norm_sq_re]
  have hF0 : ∀ k l, 0 ≤ F k l := by
    intro k l
    have := cauchy_psd_complex s (fun i => starRingEnd ℂ (a k i) * a l i) hs
    convert this using 4 with i _ j _
    simp only [hz, map_mul, Complex.conj_conj]
    ring_nf
  change ∑ k, ∑ i, ∑ j, ‖z k i j‖ ^ 2 / (s i + s j) ≤ ∑ i, ∑ j, ‖∑ k, z k i j‖ ^ 2 / (s i + s j)
  rw [hR]
  refine Finset.sum_le_sum (fun k _ => ?_)
  rw [hdiag]
  exact Finset.single_le_sum (fun l _ => hF0 k l) (Finset.mem_univ k)

/-! ## Pointwise bounds -/

/-- `∑_C (ρᵢᵢ - sᵢ)²/sᵢ ≥ (μ - δ)²/δ`. -/
theorem titu_C {ι : Type*} (C : Finset ι) (x s : ι → ℝ) (hs : ∀ i ∈ C, 0 < s i) :
    ((∑ i ∈ C, x i) - ∑ i ∈ C, s i) ^ 2 / ∑ i ∈ C, s i ≤ ∑ i ∈ C, (x i - s i) ^ 2 / s i := by
  rw [← Finset.sum_sub_distrib]; exact sq_sum_div_le_sum_sq_div C _ hs

/-- `∑_S ρᵢᵢ²/sᵢ ≥ 1 - 2μ + δ` when `∑_S ρᵢᵢ = 1 - μ` and `∑_S sᵢ = 1 - δ`. -/
theorem diag_S {ι : Type*} (S : Finset ι) (x s : ι → ℝ) (hs : ∀ i ∈ S, 0 < s i) {μ δ : ℝ}
    (hx : ∑ i ∈ S, x i = 1 - μ) (hsS : ∑ i ∈ S, s i = 1 - δ) (hδ : δ < 1) :
    1 - 2 * μ + δ ≤ ∑ i ∈ S, x i ^ 2 / s i := by
  have h := sq_sum_div_le_sum_sq_div S x hs
  rw [hx, hsS] at h
  have : 1 - 2 * μ + δ ≤ (1 - μ) ^ 2 / (1 - δ) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg (μ - δ)]
  linarith

/-- Success forces `δ ≤ ε`, `μ ≤ 2ε` and `Q_CC ≤ 5ε`. -/
theorem success_forces {D ε δ μ QCC : ℝ} (hδ : 0 < δ) (hD : D ≤ ε) (h1 : δ ≤ D)
    (h2 : (μ - δ) ^ 2 / δ ≤ D) (h3 : QCC - 2 * μ + δ ≤ D) :
    δ ≤ ε ∧ μ ≤ 2 * ε ∧ QCC ≤ 5 * ε := by
  have hδε : δ ≤ ε := h1.trans hD
  have hsq : (μ - δ) ^ 2 ≤ ε * δ := by
    rw [div_le_iff₀ hδ] at h2; nlinarith
  have hμ : μ ≤ 2 * ε := by
    by_contra h
    have : ε < μ - δ := by linarith
    nlinarith
  exact ⟨hδε, hμ, by linarith⟩

/-! ## Counting and the final bound -/

/-- At least `(1 - 1/β) r` indices have `nₖ ≤ β n/r`. -/
theorem good_count {κ : Type*} [Fintype κ] [DecidableEq κ] (nk : κ → ℝ) (hnk : ∀ k, 0 ≤ nk k)
    {n β : ℝ} (hn : 0 < n) (hβ : 0 < β) (hsum : ∑ k, nk k = n) (hr : 0 < Fintype.card κ) :
    (1 - 1 / β) * Fintype.card κ ≤
      ((univ.filter fun k => nk k ≤ β * n / Fintype.card κ).card : ℝ) := by
  set r : ℝ := (Fintype.card κ : ℝ) with hrdef
  have hr' : (0 : ℝ) < r := by rw [hrdef]; exact_mod_cast hr
  set G := univ.filter fun k => nk k ≤ β * n / r
  set B := univ.filter fun k => ¬ nk k ≤ β * n / r
  have hGB : (G.card : ℝ) + B.card = r := by
    rw [hrdef]; exact_mod_cast Finset.card_filter_add_card_filter_not _
  have hB : (B.card : ℝ) * (β * n / r) ≤ n := by
    calc (B.card : ℝ) * (β * n / r) = ∑ k ∈ B, β * n / r := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ B, nk k := Finset.sum_le_sum (fun k hk => by
          have := (Finset.mem_filter.1 hk).2; linarith)
      _ ≤ ∑ k, nk k := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun k _ _ => hnk k)
      _ = n := hsum
  have hB' : (B.card : ℝ) * β ≤ r := by
    have : (B.card : ℝ) * (β * n / r) = B.card * β * n / r := by ring
    rw [this, div_le_iff₀ hr'] at hB
    nlinarith
  have : (B.card : ℝ) ≤ r / β := by rw [le_div_iff₀ hβ]; linarith
  have e : (1 - 1 / β) * r = r - r / β := by ring
  linarith

/-- Under the three tail events, `(∑_C E)³/(T² ∑_C Eᵢ sᵢ) ≥ a³ (d - r)³ r²/(b² c (β n + r d)² δ)`. -/
theorem per_index {SE T SEs a b c d r n nk β δ : ℝ} (ha : 0 ≤ a) (hdr : 0 ≤ d - r) (hr : 0 < r)
    (hb : 0 < b) (hc : 0 < c) (hδ : 0 < δ) (hT : 0 < T) (hSEs : 0 < SEs)
    (hβn : 0 ≤ β * n)
    (hA1 : a * (d - r) ≤ SE) (hA2 : T ≤ b * (nk + d)) (hA3 : SEs ≤ c * δ) (hk : nk ≤ β * n / r) :
    a ^ 3 * (d - r) ^ 3 * r ^ 2 / (b ^ 2 * c * (β * n + r * d) ^ 2 * δ) ≤ SE ^ 3 / (T ^ 2 * SEs) := by
  have hM : 0 < β * n + r * d := by
    have : 0 < r * d := by
      rcases hdr.lt_or_eq with h | h
      · exact mul_pos hr (by linarith)
      · nlinarith
    linarith
  have hT2 : T ≤ b * (β * n + r * d) / r := by
    have : nk + d ≤ (β * n + r * d) / r := by
      rw [le_div_iff₀ hr]; have := (le_div_iff₀ hr).1 hk; nlinarith
    calc T ≤ b * (nk + d) := hA2
      _ ≤ b * ((β * n + r * d) / r) := by gcongr
      _ = b * (β * n + r * d) / r := by ring
  have e : a ^ 3 * (d - r) ^ 3 * r ^ 2 / (b ^ 2 * c * (β * n + r * d) ^ 2 * δ) =
      (a * (d - r)) ^ 3 / ((b * (β * n + r * d) / r) ^ 2 * (c * δ)) := by
    field_simp
  rw [e]
  have h0 : 0 ≤ a * (d - r) := mul_nonneg ha hdr
  calc (a * (d - r)) ^ 3 / ((b * (β * n + r * d) / r) ^ 2 * (c * δ))
      ≤ SE ^ 3 / ((b * (β * n + r * d) / r) ^ 2 * (c * δ)) := by gcongr
    _ ≤ SE ^ 3 / (T ^ 2 * SEs) := by
        have hSE : 0 ≤ SE := h0.trans hA1
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul (pow_le_pow_left₀ hT.le hT2 2) hA3 hSEs.le (by positivity)

/-- Summing over the good indices: if `Qₖ ≥ 0` for all `k` and `Qₖ ≥ q` on a set of at least `m`
indices, then `∑ₖ Qₖ ≥ m q`. -/
theorem sum_good {κ : Type*} [Fintype κ] (Q : κ → ℝ) (hQ : ∀ k, 0 ≤ Q k) (Good : Finset κ)
    {q m : ℝ} (hq : 0 ≤ q) (hgood : ∀ k ∈ Good, q ≤ Q k) (hm : m ≤ Good.card) :
    m * q ≤ ∑ k, Q k := by
  calc m * q ≤ Good.card * q := mul_le_mul_of_nonneg_right hm hq
    _ = ∑ k ∈ Good, q := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Good, Q k := Finset.sum_le_sum hgood
    _ ≤ ∑ k, Q k := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hQ k)

/-- The constant `K = (1 - θ)(1 - 1/β) a³/(b² c)` of the final bound. -/
noncomputable def Kr : ℝ := (1 - 0.85) * (1 - 1 / 1.5) * 0.53 ^ 3 / (2.35 ^ 2 * 9.67)

/-- Final bound: if `A ≤ 5ε`, `δ ≤ ε` and `A ≥ K r (d - r)³/((1.5 n + r d)² δ)`, then
`n > √r (d - r)^{3/2}/(285 ε) - r d`. -/
theorem final_bound {A ε δ n r d : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδε : δ ≤ ε) (hn : 0 ≤ n)
    (hr : 0 < r) (hdr : 0 < d - r) (hA5 : A ≤ 5 * ε)
    (hA : Kr * r * (d - r) ^ 3 / ((1.5 * n + r * d) ^ 2 * δ) ≤ A) :
    √r * ((d - r) * √(d - r)) / (285 * ε) - r * d < n := by
  set X := √r * ((d - r) * √(d - r)) with hX
  have hX2 : X ^ 2 = r * (d - r) ^ 3 := by
    rw [hX, mul_pow, mul_pow, sq_sqrt hr.le, sq_sqrt hdr.le]; ring
  have hX0 : 0 ≤ X := by positivity
  have hrd : 0 < r * d := mul_pos hr (by linarith)
  have hM : 0 < 1.5 * n + r * d := by linarith
  have hKX : Kr * X ^ 2 ≤ 5 * ε ^ 2 * (1.5 * n + r * d) ^ 2 := by
    have h := hA.trans hA5
    rw [div_le_iff₀ (by positivity)] at h
    rw [hX2]
    have : 5 * ε * ((1.5 * n + r * d) ^ 2 * δ) ≤ 5 * ε ^ 2 * (1.5 * n + r * d) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hδε (show 0 ≤ 5 * ε * (1.5 * n + r * d) ^ 2 by positivity)
      nlinarith
    nlinarith
  have hK : (5 * 1.5 ^ 2 / 285 ^ 2 : ℝ) < Kr := by unfold Kr; norm_num
  by_contra hcon
  push Not at hcon
  have hle : 1.5 * n + r * d < 1.5 * X / (285 * ε) := by
    have : 1.5 * n ≤ 1.5 * (X / (285 * ε) - r * d) := by linarith
    have e : 1.5 * (X / (285 * ε)) = 1.5 * X / (285 * ε) := by ring
    nlinarith
  have hsq : (1.5 * n + r * d) ^ 2 < (1.5 * X / (285 * ε)) ^ 2 := by
    exact pow_lt_pow_left₀ hle hM.le (by norm_num)
  have hXpos : 0 < X := by
    have : 0 < X ^ 2 := by rw [hX2]; positivity
    exact lt_of_le_of_ne hX0 (fun h => by rw [← h] at this; simp at this)
  have : 5 * ε ^ 2 * (1.5 * n + r * d) ^ 2 < 5 * 1.5 ^ 2 / 285 ^ 2 * X ^ 2 := by
    have e : (1.5 * X / (285 * ε)) ^ 2 = 1.5 ^ 2 * X ^ 2 / (285 ^ 2 * ε ^ 2) := by
      field_simp
    rw [e] at hsq
    have hε2 : 0 < ε ^ 2 := by positivity
    have := mul_lt_mul_of_pos_left hsq (show 0 < 5 * ε ^ 2 by positivity)
    calc 5 * ε ^ 2 * (1.5 * n + r * d) ^ 2 < 5 * ε ^ 2 * (1.5 ^ 2 * X ^ 2 / (285 ^ 2 * ε ^ 2)) := this
      _ = 5 * 1.5 ^ 2 / 285 ^ 2 * X ^ 2 := by field_simp
  have hX2pos : 0 < X ^ 2 := by positivity
  nlinarith [mul_lt_mul_of_pos_right hK hX2pos]

/-! ## Non-vacuity -/

/-- The hypotheses of `final_bound` hold, for `r = 1`, `d = 2`, `n = 1`, `ε = δ = 1`, `A = 5`. -/
theorem final_bound_hyps_sat : ∃ A ε δ n r d : ℝ, 0 < ε ∧ 0 < δ ∧ δ ≤ ε ∧ 0 ≤ n ∧ 0 < r ∧
    0 < d - r ∧ A ≤ 5 * ε ∧ Kr * r * (d - r) ^ 3 / ((1.5 * n + r * d) ^ 2 * δ) ≤ A :=
  ⟨5, 1, 1, 1, 1, 2, by norm_num, by norm_num, le_refl _, by norm_num, by norm_num, by norm_num,
    by norm_num, by unfold Kr; norm_num⟩

/-- The conclusion of `final_bound` has content: it fails for `n = 0`, `r = 1`, `d = 2`,
`ε = 10⁻⁴`. -/
theorem final_bound_can_fail :
    ¬ (√1 * (((2:ℝ) - 1) * √(2 - 1)) / (285 * 1e-4) - 1 * 2 < 0) := by
  norm_num

/-- The hypotheses of `success_forces` hold with `δ > 0`. -/
theorem success_forces_hyps_sat : ∃ D ε δ μ QCC : ℝ, 0 < δ ∧ D ≤ ε ∧ δ ≤ D ∧
    (μ - δ) ^ 2 / δ ≤ D ∧ QCC - 2 * μ + δ ≤ D :=
  ⟨1, 1, 1, 1, 1, by norm_num, le_refl _, le_refl _, by norm_num, by norm_num⟩

end BuresChi
