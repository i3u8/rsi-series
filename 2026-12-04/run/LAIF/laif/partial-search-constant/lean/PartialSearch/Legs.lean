import PartialSearch.Bellman

/-!
# Partial search: closed-form leg costs

The a-leg at fixed `u` from `w₁` to `w₂` costs `Ca(u; w₁, w₂) = |C(u, w₂) - C(u, w₁)|` and the l-leg at
fixed `w` from `u₁` to `u₂` costs `Cl(w; u₁, u₂) = Ca(w; u₁, u₂)`, with
`C(x, y) = arcsin ((y - c x) / √((1 - c²)(1 - x²)))` (`Cleg`).

* `Cleg_mono_snd`: `C(x, ·)` is nondecreasing for `c² < 1`, `x² < 1`, so the leg costs are additive
  along a leg (`Ca_add`), with no condition on `V`.
* `Ca_eq_integral`, `Cl_eq_integral`: where `V > 0` on the leg, the leg cost is `∫ f`.
* `Ca_le_length`: a leg on which `V ≥ v₀ > 0` costs at most its length divided by `v₀`.
* `Cl_zero_eq_Lcost`, `Cl_zero_mono` (M0, fact (i)): `w ↦ Cl(w; 0, u)` is nondecreasing on `[u, ∞)`
  while `V > 0` on the leg.
-/

open Real Set

namespace PartialSearch

/-- a-leg cost at fixed `u`: `|C(u, w₂) - C(u, w₁)|`. -/
noncomputable def Ca (c u w1 w2 : ℝ) : ℝ := |Cleg c u w2 - Cleg c u w1|

/-- l-leg cost at fixed `w`: `Cl(w; u₁, u₂) = Ca(w; u₁, u₂)`, by the symmetry of `V`. -/
noncomputable def Cl (c w u1 u2 : ℝ) : ℝ := Ca c w u1 u2

lemma Ca_comm (c u w1 w2 : ℝ) : Ca c u w1 w2 = Ca c u w2 w1 := abs_sub_comm _ _

lemma Ca_nonneg (c u w1 w2 : ℝ) : 0 ≤ Ca c u w1 w2 := abs_nonneg _

lemma Ca_self (c u w : ℝ) : Ca c u w w = 0 := by simp [Ca]

/-- `C(x, ·)` is nondecreasing. -/
theorem Cleg_mono_snd {c x : ℝ} (hc : c ^ 2 < 1) (hx : x ^ 2 < 1) : Monotone (fun y => Cleg c x y) := by
  intro y y' h
  unfold Cleg
  apply arcsin_le_arcsin
  have hD : 0 < √((1 - c ^ 2) * (1 - x ^ 2)) := sqrt_pos.2 (mul_pos (by linarith) (by linarith))
  exact div_le_div_of_nonneg_right (by linarith) hD.le

/-- Additivity along a leg: `Ca(u; w₁, w₃) = Ca(u; w₁, w₂) + Ca(u; w₂, w₃)` for `w₁ ≤ w₂ ≤ w₃`. -/
theorem Ca_add {c u w1 w2 w3 : ℝ} (hc : c ^ 2 < 1) (hu : u ^ 2 < 1) (h12 : w1 ≤ w2)
    (h23 : w2 ≤ w3) : Ca c u w1 w3 = Ca c u w1 w2 + Ca c u w2 w3 := by
  have hm := Cleg_mono_snd hc hu
  have a := hm h12
  have b := hm h23
  simp only at a b
  unfold Ca
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  ring

/-- Where `V > 0` on the leg, the a-leg cost is `∫_{w₁}^{w₂} f(u, y) dy`. -/
theorem Ca_eq_integral {c u w1 w2 : ℝ} (h12 : w1 ≤ w2) (hV : ∀ y ∈ Icc w1 w2, 0 < Vsq c u y) :
    Ca c u w1 w2 = ∫ y in w1..w2, fV c u y := by
  have hV' : ∀ y ∈ uIcc w1 w2, 0 < Vsq c u y := fun y hy => hV y (by rwa [uIcc_of_le h12] at hy)
  rw [Ca, ← integral_fV_snd hV']
  exact abs_of_nonneg (intervalIntegral.integral_nonneg h12 fun y _ => fV_nonneg _ _ _)

/-- Where `V > 0` on the leg, the l-leg cost is `∫_{u₁}^{u₂} f(x, w) dx`. -/
theorem Cl_eq_integral {c w u1 u2 : ℝ} (h12 : u1 ≤ u2) (hV : ∀ x ∈ Icc u1 u2, 0 < Vsq c x w) :
    Cl c w u1 u2 = ∫ x in u1..u2, fV c x w := by
  have hV' : ∀ x ∈ uIcc u1 u2, 0 < Vsq c x w := fun x hx => hV x (by rwa [uIcc_of_le h12] at hx)
  rw [Cl, Ca, ← integral_fV_fst hV']
  exact abs_of_nonneg (intervalIntegral.integral_nonneg h12 fun x _ => fV_nonneg _ _ _)

/-- A leg on which `V ≥ v₀ > 0` costs at most `(w₂ - w₁) / v₀`. -/
theorem Ca_le_length {c u w1 w2 v0 : ℝ} (h12 : w1 ≤ w2) (hv0 : 0 < v0)
    (hV : ∀ y ∈ Icc w1 w2, v0 ^ 2 ≤ Vsq c u y) : Ca c u w1 w2 ≤ (w2 - w1) / v0 := by
  have hpos : ∀ y ∈ Icc w1 w2, 0 < Vsq c u y := fun y hy => (pow_pos hv0 2).trans_le (hV y hy)
  rw [Ca_eq_integral h12 hpos]
  have hint := intervalIntegrable_fV_snd fun y hy => hpos y (by rwa [uIcc_of_le h12] at hy)
  calc ∫ y in w1..w2, fV c u y ≤ ∫ _ in w1..w2, v0⁻¹ :=
        intervalIntegral.integral_mono_on h12 hint intervalIntegrable_const fun y hy => by
          have : v0 ≤ √(Vsq c u y) :=
            calc v0 = √(v0 ^ 2) := (sqrt_sq hv0.le).symm
              _ ≤ √(Vsq c u y) := sqrt_le_sqrt (hV y hy)
          exact inv_anti₀ hv0 this
    _ = (w2 - w1) / v0 := by rw [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv]

/-- The l-leg version of `Ca_le_length`. -/
theorem Cl_le_length {c w u1 u2 v0 : ℝ} (h12 : u1 ≤ u2) (hv0 : 0 < v0)
    (hV : ∀ x ∈ Icc u1 u2, v0 ^ 2 ≤ Vsq c x w) : Cl c w u1 u2 ≤ (u2 - u1) / v0 :=
  Ca_le_length h12 hv0 fun x hx => by rw [Vsq_comm]; exact hV x hx

/-- `Cl(w; 0, u) = L(u, w)` where `V > 0` on the leg. -/
theorem Cl_zero_eq_Lcost {c w u : ℝ} (hu : 0 ≤ u) (hV : ∀ x ∈ Icc 0 u, 0 < Vsq c x w) :
    Cl c w 0 u = Lcost c u w := by
  rw [Cl_eq_integral hu hV, Lcost]

/-- M0 (fact (i)): for `0 ≤ u ≤ w ≤ w'` with `V(x, w') > 0` on `[0, u]`, `Cl(w; 0, u) ≤ Cl(w'; 0, u)`. -/
theorem Cl_zero_mono {c u w w' : ℝ} (hc1 : c ≤ 1) (hu : 0 ≤ u) (huw : u ≤ w) (hww : w ≤ w')
    (hpos : ∀ x ∈ Icc 0 u, 0 < Vsq c x w') : Cl c w 0 u ≤ Cl c w' 0 u := by
  have hpos' : ∀ x ∈ Icc 0 u, 0 < Vsq c x w := fun x hx =>
    (hpos x hx).trans_le (Vsq_anti_snd hc1 hx.1 (hx.2.trans huw) hww)
  rw [Cl_zero_eq_Lcost hu hpos', Cl_zero_eq_Lcost hu hpos]
  exact Lcost_mono hc1 hu huw hww hpos

/-- Non-vacuity: at `c = 1 / 2` the leg `u = 1/10`, `w ∈ [1/5, 3/10]` has `V² ≥ 1/2`, so `Ca_le_length`
applies with `v₀ = 1/2`, and the cost is positive (`C(u, ·)` is strictly increasing there). -/
theorem Ca_le_length_instance :
    ∀ y ∈ Icc (1 / 5 : ℝ) (3 / 10), (1 / 2 : ℝ) ^ 2 ≤ Vsq (1 / 2) (1 / 10) y := by
  intro y hy
  unfold Vsq
  nlinarith [hy.1, hy.2]

/-- Content of `Ca`: a leg of positive length has positive cost (`f ≥ 1` where `V² ≤ 1`). -/
theorem Ca_pos_instance : 0 < Ca (1 / 2) (1 / 10) (1 / 5) (3 / 10) := by
  have hpos : ∀ y ∈ Icc (1 / 5 : ℝ) (3 / 10), 0 < Vsq (1 / 2) (1 / 10) y := fun y hy =>
    lt_of_lt_of_le (by norm_num) (Ca_le_length_instance y hy)
  rw [Ca_eq_integral (by norm_num) hpos]
  have hint := intervalIntegrable_fV_snd (c := 1 / 2) (u := 1 / 10) (a := 1 / 5) (b := 3 / 10)
    fun y hy => hpos y (by rwa [uIcc_of_le (by norm_num)] at hy)
  calc (0 : ℝ) < ∫ _ in (1 / 5 : ℝ)..(3 / 10), (1 : ℝ) := by simp; norm_num
    _ ≤ ∫ y in (1 / 5 : ℝ)..(3 / 10), fV (1 / 2) (1 / 10) y :=
        intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hint fun y hy =>
          fV_ge_one (hpos y hy) (by unfold Vsq; nlinarith [hy.1, hy.2])

end PartialSearch
