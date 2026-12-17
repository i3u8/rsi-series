import Mathlib

/-!
# Ridge whitening: the first-order constant and uniform dominance over exact whitening

With signal strengths `aᵢ`, noise variance `s`, nuisance rank `q`, `m = d - r - q` further noise directions, nuisance
variance `ν` and ridge `l`, the first-order constant of ridge-whitened latent prediction is
`c(l, ν) = (∑ᵢ fᵢ(l)) g(l, ν)` with
`fᵢ(l) = aᵢ² / (aᵢ² + s)² ((aᵢ² + s) / aᵢ⁴ (aᵢ² + s + l)² - 2 (aᵢ² + s + l) + (aᵢ² + s))` (`rf`) and
`g(l, ν) = q (ν + s)² / (ν + s + l)² + m s² / (s + l)²` (`rg`).

* `ridgeC_zero`: at `l = 0` (exact whitening) the constant is `(q + m) ∑ᵢ s (2aᵢ² + s) / (aᵢ² (aᵢ² + s))` for every `ν`.
* `ridgeC_le`: for `l ≥ 0` the constant is at most its limit `(∑ᵢ fᵢ(l)) (q + m s² / (s + l)²)` as `ν → ∞`.
* `ridge_dominates`: if `(q + m) ∑ᵢ 2 f₀ᵢ / (aᵢ² + s) < (2m / s) ∑ᵢ f₀ᵢ` with `f₀ᵢ = s (2aᵢ² + s) / (aᵢ² (aᵢ² + s))`,
  some `l > 0` gives a smaller constant than `l = 0` for every `ν ≥ 0` at once. For equal `aᵢ = a` the condition reads
  `q / (q + m) < a² / (a² + s)`.
-/

set_option linter.unusedSectionVars false

open Filter Topology

namespace MaskThr

/-- The factor `fᵢ(l)` of signal component `i`. -/
noncomputable def rf (a s l : ℝ) : ℝ :=
  a ^ 2 / (a ^ 2 + s) ^ 2 * ((a ^ 2 + s) / a ^ 4 * (a ^ 2 + s + l) ^ 2 - 2 * (a ^ 2 + s + l) + (a ^ 2 + s))

/-- The noise factor `g(l, ν)`. -/
noncomputable def rg (q m s nu l : ℝ) : ℝ := q * (nu + s) ^ 2 / (nu + s + l) ^ 2 + m * s ^ 2 / (s + l) ^ 2

/-- Its limit as `ν → ∞`. -/
noncomputable def rgInf (q m s l : ℝ) : ℝ := q + m * s ^ 2 / (s + l) ^ 2

/-- The first-order constant `c(l, ν)`. -/
noncomputable def ridgeC {k : ℕ} (a : Fin k → ℝ) (q m s nu l : ℝ) : ℝ := (∑ i, rf (a i) s l) * rg q m s nu l

/-- `f₀ = s (2a² + s) / (a² (a² + s))`, the per-component constant of exact whitening. -/
noncomputable def f0 (a s : ℝ) : ℝ := s * (2 * a ^ 2 + s) / (a ^ 2 * (a ^ 2 + s))

theorem rf_zero {a s : ℝ} (ha : a ≠ 0) (hs : 0 < s) : rf a s 0 = f0 a s := by
  have h1 : a ^ 2 + s ≠ 0 := by positivity
  unfold rf f0; field_simp; ring

/-- Each factor is nonnegative. -/
theorem rf_nonneg {a s l : ℝ} (ha : a ≠ 0) (hs : 0 < s) : 0 ≤ rf a s l := by
  have ha2 : 0 < a ^ 2 := by positivity
  have ha4 : 0 < a ^ 4 := by positivity
  set A := a ^ 2 + s with hA
  have hApos : 0 < A := by positivity
  set t := A + l
  have hb : (A / a ^ 4 * t ^ 2 - 2 * t + A) = (A * t ^ 2 - 2 * a ^ 4 * t + A * a ^ 4) / a ^ 4 := by
    field_simp
  have hn : 0 ≤ A * t ^ 2 - 2 * a ^ 4 * t + A * a ^ 4 := by
    have hAa : 0 ≤ A ^ 2 - a ^ 4 := by
      have e : A ^ 2 - a ^ 4 = s * (2 * a ^ 2 + s) := by rw [hA]; ring
      rw [e]; positivity
    have e2 : A * (A * t ^ 2 - 2 * a ^ 4 * t + A * a ^ 4) = (A * t - a ^ 4) ^ 2 + a ^ 4 * (A ^ 2 - a ^ 4) := by ring
    have h2 : A * 0 ≤ A * (A * t ^ 2 - 2 * a ^ 4 * t + A * a ^ 4) := by
      rw [e2, mul_zero]; have := mul_nonneg ha4.le hAa; positivity
    exact le_of_mul_le_mul_left h2 hApos
  unfold rf
  rw [← hA, hb]
  positivity

theorem rg_zero (q m : ℝ) {s nu : ℝ} (hs : 0 < s) (hnu : 0 ≤ nu) : rg q m s nu 0 = q + m := by
  have h1 : (nu + s) ^ 2 ≠ 0 := by positivity
  have h2 : s ^ 2 ≠ 0 := by positivity
  unfold rg
  rw [add_zero, add_zero, mul_div_assoc, mul_div_assoc, div_self h1, div_self h2, mul_one, mul_one]

theorem rgInf_zero (q m : ℝ) {s : ℝ} (hs : 0 < s) : rgInf q m s 0 = q + m := by
  have h2 : s ^ 2 ≠ 0 := by positivity
  unfold rgInf
  rw [add_zero, mul_div_assoc, div_self h2, mul_one]

theorem sum_rf_zero {k : ℕ} (a : Fin k → ℝ) {s : ℝ} (ha : ∀ i, a i ≠ 0) (hs : 0 < s) :
    ∑ i, rf (a i) s 0 = ∑ i, f0 (a i) s :=
  Finset.sum_congr rfl fun i _ => rf_zero (ha i) hs

/-- **Exact whitening.** At `l = 0` the constant does not depend on `ν`. -/
theorem ridgeC_zero {k : ℕ} (a : Fin k → ℝ) {q m s nu : ℝ} (ha : ∀ i, a i ≠ 0) (hs : 0 < s) (hnu : 0 ≤ nu) :
    ridgeC a q m s nu 0 = (q + m) * ∑ i, f0 (a i) s := by
  unfold ridgeC
  rw [rg_zero q m hs hnu, sum_rf_zero a ha hs]
  ring

theorem rg_le {q m s nu l : ℝ} (hq : 0 ≤ q) (hs : 0 < s) (hnu : 0 ≤ nu) (hl : 0 ≤ l) :
    rg q m s nu l ≤ rgInf q m s l := by
  unfold rg rgInf
  have h0 : 0 < nu + s := by linarith
  have : (nu + s) ^ 2 / (nu + s + l) ^ 2 ≤ 1 :=
    (div_le_one (by positivity)).2 (pow_le_pow_left₀ h0.le (by linarith) 2)
  have := mul_le_mul_of_nonneg_left this hq
  rw [mul_div_assoc]; linarith

/-- **The constant increases at most to its limit as `ν → ∞`.** -/
theorem ridgeC_le {k : ℕ} (a : Fin k → ℝ) {q m s nu l : ℝ} (ha : ∀ i, a i ≠ 0) (hq : 0 ≤ q) (hs : 0 < s)
    (hnu : 0 ≤ nu) (hl : 0 ≤ l) : ridgeC a q m s nu l ≤ (∑ i, rf (a i) s l) * rgInf q m s l :=
  mul_le_mul_of_nonneg_left (rg_le hq hs hnu hl) (Finset.sum_nonneg fun i _ => rf_nonneg (ha i) hs)

theorem rf_hasDerivAt (a s : ℝ) (ha : a ≠ 0) (hs : 0 < s) : HasDerivAt (fun l => rf a s l) (2 * f0 a s / (a ^ 2 + s)) 0 := by
  have h1 : HasDerivAt (fun l : ℝ => a ^ 2 + s + l) 1 0 := (hasDerivAt_id 0).const_add _
  have h2 := ((((h1.pow 2).const_mul ((a ^ 2 + s) / a ^ 4)).sub (h1.const_mul 2)).add_const (a ^ 2 + s)).const_mul
    (a ^ 2 / (a ^ 2 + s) ^ 2)
  have hA : a ^ 2 + s ≠ 0 := by positivity
  convert h2 using 1
  · funext y; simp only [Pi.pow_apply, Pi.sub_apply]; unfold rf; ring
  · unfold f0; field_simp; ring

theorem rgInf_hasDerivAt (q m : ℝ) {s : ℝ} (hs : 0 < s) : HasDerivAt (fun l => rgInf q m s l) (-(2 * m / s)) 0 := by
  have h1 : HasDerivAt (fun l : ℝ => (s + l) ^ 2) (2 * s) 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).const_add s).pow 2 using 1
    · funext y; simp
    · simp
  have h2 := ((hasDerivAt_const (0 : ℝ) (m * s ^ 2)).div h1 (by simp; exact hs.ne')).const_add q
  convert h2 using 1
  · funext y; unfold rgInf; simp only [Pi.div_apply]
  · field_simp; ring

/-- **Uniform dominance.** Under the condition, some ridge `l > 0` has a smaller first-order constant than exact
whitening for every nuisance variance `ν ≥ 0`. -/
theorem ridge_dominates {k : ℕ} (a : Fin k → ℝ) {q m s : ℝ} (ha : ∀ i, a i ≠ 0) (hs : 0 < s) (hq : 0 ≤ q)
    (hcond : (q + m) * ∑ i, 2 * f0 (a i) s / (a i ^ 2 + s) < 2 * m / s * ∑ i, f0 (a i) s) :
    ∃ l > 0, ∀ nu, 0 ≤ nu → ridgeC a q m s nu l < ridgeC a q m s nu 0 := by
  set F : ℝ → ℝ := fun l => (∑ i, rf (a i) s l) * rgInf q m s l with hF
  have hF0 : F 0 = (q + m) * ∑ i, f0 (a i) s := by
    simp only [hF]; rw [rgInf_zero q m hs, sum_rf_zero a ha hs]; ring
  have hd : HasDerivAt F ((∑ i, 2 * f0 (a i) s / (a i ^ 2 + s)) * rgInf q m s 0 +
      (∑ i, rf (a i) s 0) * (-(2 * m / s))) 0 :=
    (HasDerivAt.fun_sum fun i _ => rf_hasDerivAt (a i) s (ha i) hs).mul (rgInf_hasDerivAt q m hs)
  have hneg : (∑ i, 2 * f0 (a i) s / (a i ^ 2 + s)) * rgInf q m s 0 + (∑ i, rf (a i) s 0) * (-(2 * m / s)) < 0 := by
    rw [rgInf_zero q m hs, sum_rf_zero a ha hs]
    linarith
  have hev := (hd.hasDerivWithinAt (s := Set.Ioi 0)).limsup_slope_le' (lt_irrefl 0) hneg
  obtain ⟨l, hl, hl0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hl0' : (0 : ℝ) < l := hl0
  have hlt : F l < F 0 := by
    rw [slope_def_field, sub_zero] at hl
    have := (div_lt_iff₀ hl0').1 hl
    linarith
  refine ⟨l, hl0', fun nu hnu => ?_⟩
  calc ridgeC a q m s nu l ≤ F l := ridgeC_le a ha hq hs hnu hl0'.le
    _ < F 0 := hlt
    _ = ridgeC a q m s nu 0 := by rw [hF0, ridgeC_zero a ha hs hnu]

/-! ### Non-vacuity -/

/-- **Content.** One signal of strength `a = 1`, noise variance `s = 1/4`, nuisance rank `q = 3` and `m = 7` further
directions (`d = 12`, `r = 2` per component in the numerical check) meet the condition of `ridge_dominates`, while
`q = 3`, `m = 0` do not. -/
theorem ridge_dominates_content :
    ((3 : ℝ) + 7) * ∑ _i : Fin 1, 2 * f0 1 (1 / 4) / (1 ^ 2 + 1 / 4) < 2 * 7 / (1 / 4) * ∑ _i : Fin 1, f0 1 (1 / 4) ∧
      ¬ (((3 : ℝ) + 0) * ∑ _i : Fin 1, 2 * f0 1 (1 / 4) / (1 ^ 2 + 1 / 4) < 2 * 0 / (1 / 4) * ∑ _i : Fin 1, f0 1 (1 / 4)) := by
  simp only [f0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
  constructor <;> norm_num

/-- With `l = 1` the factor of a component exceeds its value at `l = 0`, so the ridge changes the constant. -/
theorem rf_content : rf 1 (1 / 4) 0 < rf 1 (1 / 4) 1 := by
  unfold rf; norm_num

end MaskThr
