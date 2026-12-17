import PartialSearch.Legs
import PartialSearch.WallValue

/-!
# Partial search: the two strategy families and the function `W`

With `c = (K - 2) / K`, `m = √(1 - c²)` (`mK`) and the wall slide `Cd(t, t₀) = √K (arcsin (t₀ / u₀) -
arcsin (t / u₀))` (`CdK`), the closed-form costs of the strategies `G(w₁)` and `H(t)` from `(u, w)` are
`F(u, w, w₁) = Ca(u; w₁, w) + Cl(w₁; 0, u)` (`famF`) and `E(u, w, t) = Ca(u; u, w) + Cd(t, u) + Cl(t; 0, t)`
(`famE`). `W(u, w)` is the infimum of `F` over `u ≤ w₁ ≤ w`, `w₁ < m`, and of `E` over `0 ≤ t ≤ u`, `t < m`
(`famSet`, `Wv`), and `W = 0` for `u ≤ 0`.

* `famF_eq_Fcost`, `famE_eq_Ecost`: where `V(u, w) > 0` the closed forms are the integral costs `Fcost`,
  `Ecost`; `two_integral_diag`: `2 ∫_t^u f(y, y) dy = Cd(t, u)`.
* `famF_step` (M1), `famE_step` (M2): `|F(u₂) - F(u₁)|, |E(u₂) - E(u₁)| ≤ Cl(w; u₁, u₂)`.
* `Wv_le_famF`, `Wv_le_famE`, `le_Wv`, `Wv_nonneg`: `W` is the greatest lower bound of the family costs.
* `Wv_start`, `Wv_start_tau`: at the start `u = w = u₀`, `W = Φ(t*)` and `W / (2 √K) = π / 4 - c* / √K`.
-/

open Real Set

namespace PartialSearch

/-- `m = √(1 - c²)`. -/
noncomputable def mK (K : ℝ) : ℝ := √(1 - cK K ^ 2)

/-- The wall slide from `(t₀, t₀)` down to `(t, t)`: `Cd(t, t₀) = √K (arcsin (t₀ / u₀) - arcsin (t / u₀))`. -/
noncomputable def CdK (K t t0 : ℝ) : ℝ := √K * (arcsin (t0 / u0K K) - arcsin (t / u0K K))

/-- Cost of `G(w₁)`: `F(u, w, w₁) = Ca(u; w₁, w) + Cl(w₁; 0, u)`. -/
noncomputable def famF (K u w w1 : ℝ) : ℝ := Ca (cK K) u w1 w + Cl (cK K) w1 0 u

/-- Cost of `H(t)`: `E(u, w, t) = Ca(u; u, w) + Cd(t, u) + Cl(t; 0, t)`. -/
noncomputable def famE (K u w t : ℝ) : ℝ := Ca (cK K) u u w + CdK K t u + Cl (cK K) t 0 t

/-- All family costs at `(u, w)`. -/
def famSet (K u w : ℝ) : Set ℝ :=
  {x | (∃ w1, u ≤ w1 ∧ w1 ≤ w ∧ w1 < mK K ∧ x = famF K u w w1) ∨
    (∃ t, 0 ≤ t ∧ t ≤ u ∧ t < mK K ∧ x = famE K u w t)}

/-- `W(u, w)`: the least family cost, and `0` for `u ≤ 0`. -/
noncomputable def Wv (K u w : ℝ) : ℝ := if u ≤ 0 then 0 else sInf (famSet K u w)

lemma cK_le_one {K : ℝ} (hK : 0 < K) : cK K ≤ 1 := by
  rw [cK, div_le_one hK]; linarith

lemma cK_nonneg {K : ℝ} (hK : 2 ≤ K) : 0 ≤ cK K := div_nonneg (by linarith) (by linarith)

lemma mK_sq {K : ℝ} (hK : 1 < K) : mK K ^ 2 = 1 - cK K ^ 2 :=
  sq_sqrt (by linarith [cK_sq_lt hK])

lemma mK_pos {K : ℝ} (hK : 1 < K) : 0 < mK K := sqrt_pos.2 (by linarith [cK_sq_lt hK])

lemma mK_lt_one {K : ℝ} (hK : 2 < K) : mK K < 1 := by
  have h := mK_sq (show 1 < K by linarith)
  have h0 := mK_pos (show 1 < K by linarith)
  have : 0 < cK K ^ 2 := pow_pos (div_pos (by linarith) (by linarith)) 2
  nlinarith

/-- `V(0, w) > 0` for `0 ≤ w < m`. -/
lemma Vsq_zero_pos {K w : ℝ} (hK : 1 < K) (hw : 0 ≤ w) (hwm : w < mK K) : 0 < Vsq (cK K) 0 w := by
  rw [Vsq_comm, Vsq_wall_zero, ← mK_sq hK]
  nlinarith

/-- `V(u, w) > 0` with `0 ≤ u ≤ w` forces `u < u₀`. -/
lemma lt_u0_of_Vsq_pos {K u w : ℝ} (hK : 1 < K) (hu : 0 ≤ u) (huw : u ≤ w)
    (hV : 0 < Vsq (cK K) u w) : u < u0K K := by
  have hK0 : 0 < K := by linarith
  have h1 : 0 < Vsq (cK K) u u :=
    hV.trans_le (Vsq_anti_snd (cK_le_one hK0) hu le_rfl huw)
  rw [Vsq_wall_diag hK0, ← u0K_sq hK] at h1
  have h2 : 0 < u0K K ^ 2 - u ^ 2 := by
    by_contra h; push_neg at h
    have : 4 / K * (u0K K ^ 2 - u ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by norm_num) hK0.le) h
    linarith
  nlinarith [u0K_pos hK]

/-- The diagonal leg: `2 ∫_t^u f(y, y) dy = Cd(t, u)` for `0 ≤ t ≤ u < u₀`. -/
theorem two_integral_diag {K t u : ℝ} (hK : 1 < K) (ht : 0 ≤ t) (htu : t ≤ u) (hu : u < u0K K) :
    2 * ∫ y in t..u, fV (cK K) y y = CdK K t u := by
  have hu0 := u0K_pos hK
  have hmem : ∀ y ∈ uIcc t u, -u0K K < y ∧ y < u0K K := fun y hy => by
    rw [uIcc_of_le htu] at hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y hy => hasDerivAt_wall_prim hK (hmem y hy).1 (hmem y hy).2)
    (ContinuousOn.intervalIntegrable fun y hy =>
      (continuousAt_fV_diag (Vsq_wall_diag_pos hK (hmem y hy).1 (hmem y hy).2)).continuousWithinAt),
    CdK]
  ring

/-- `F` is the integral cost `Fcost` where `V(u, w) > 0`. -/
theorem famF_eq_Fcost {K u w w1 : ℝ} (hK : 1 < K) (hu : 0 ≤ u) (huw1 : u ≤ w1) (hw1w : w1 ≤ w)
    (hw1m : w1 < mK K) (hV : 0 < Vsq (cK K) u w) : famF K u w w1 = Fcost (cK K) w w1 u := by
  have hc1 := cK_le_one (show 0 < K by linarith)
  have ha : ∀ y ∈ Icc w1 w, 0 < Vsq (cK K) u y := fun y hy =>
    hV.trans_le (Vsq_anti_snd hc1 hu (huw1.trans hy.1) hy.2)
  have hl : ∀ x ∈ Icc 0 u, 0 < Vsq (cK K) x w1 := fun x hx =>
    Vsq_pos_between hx.1 hx.2 (Vsq_zero_pos hK (hu.trans huw1) hw1m)
      (hV.trans_le (Vsq_anti_snd hc1 hu huw1 hw1w))
  rw [famF, Fcost, Ca_eq_integral hw1w ha, Cl_zero_eq_Lcost hu hl]

/-- `E` is the integral cost `Ecost` where `V(u, w) > 0`. -/
theorem famE_eq_Ecost {K u w t : ℝ} (hK : 1 < K) (ht : 0 ≤ t) (htu : t ≤ u) (htm : t < mK K)
    (huw : u ≤ w) (hV : 0 < Vsq (cK K) u w) : famE K u w t = Ecost (cK K) w t u := by
  have hc1 := cK_le_one (show 0 < K by linarith)
  have hu := ht.trans htu
  have hu0 := lt_u0_of_Vsq_pos hK hu huw hV
  have ha : ∀ y ∈ Icc u w, 0 < Vsq (cK K) u y := fun y hy =>
    hV.trans_le (Vsq_anti_snd hc1 hu hy.1 hy.2)
  have hl : ∀ x ∈ Icc 0 t, 0 < Vsq (cK K) x t := fun x hx =>
    Vsq_pos_between hx.1 hx.2 (Vsq_zero_pos hK ht htm)
      (Vsq_wall_diag_pos hK (by linarith [u0K_pos hK]) (by linarith))
  rw [famE, Ecost, Ca_eq_integral huw ha, Cl_zero_eq_Lcost ht hl, ← two_integral_diag hK ht htu hu0]

/-- M1 (fact (ii)): for `0 ≤ u₁ ≤ u₂ ≤ w₁ ≤ w`, `w₁ < m`, `V(u₁, w), V(u₂, w) > 0`:
`|F(u₂, w, w₁) - F(u₁, w, w₁)| ≤ Cl(w; u₁, u₂)`. -/
theorem famF_step {K u1 u2 w w1 : ℝ} (hK : 2 ≤ K) (hu1 : 0 ≤ u1) (h12 : u1 ≤ u2) (hu2 : u2 ≤ w1)
    (hw1w : w1 ≤ w) (hw1m : w1 < mK K) (hV1 : 0 < Vsq (cK K) u1 w) (hV2 : 0 < Vsq (cK K) u2 w) :
    |famF K u2 w w1 - famF K u1 w w1| ≤ Cl (cK K) w u1 u2 := by
  have hK1 : 1 < K := by linarith
  have hc1 : cK K < 1 := by rw [cK, div_lt_one (by linarith)]; linarith
  rw [famF_eq_Fcost hK1 (hu1.trans h12) hu2 hw1w hw1m hV2, famF_eq_Fcost hK1 hu1 (h12.trans hu2)
    hw1w hw1m hV1, Cl_eq_integral h12 fun x hx => Vsq_pos_between hx.1 hx.2 hV1 hV2]
  exact Fcost_step (cK_nonneg hK) hc1 hu1 h12 hu2 hw1w
    (Vsq_zero_pos hK1 (hu1.trans (h12.trans hu2)) hw1m) hV1 hV2

/-- M2 (fact (iii)): for `0 ≤ t ≤ u₁ ≤ u₂ ≤ w`, `t < m`, `V(u₁, w), V(u₂, w) > 0`:
`|E(u₂, w, t) - E(u₁, w, t)| ≤ Cl(w; u₁, u₂)`. -/
theorem famE_step {K u1 u2 w t : ℝ} (hK : 2 ≤ K) (ht : 0 ≤ t) (htu : t ≤ u1) (h12 : u1 ≤ u2)
    (hu2 : u2 ≤ w) (htm : t < mK K) (hV1 : 0 < Vsq (cK K) u1 w) (hV2 : 0 < Vsq (cK K) u2 w) :
    |famE K u2 w t - famE K u1 w t| ≤ Cl (cK K) w u1 u2 := by
  have hK1 : 1 < K := by linarith
  have hc1 : cK K < 1 := by rw [cK, div_lt_one (by linarith)]; linarith
  rw [famE_eq_Ecost hK1 ht (htu.trans h12) htm hu2 hV2, famE_eq_Ecost hK1 ht htu htm
    (h12.trans hu2) hV1, Cl_eq_integral h12 fun x hx => Vsq_pos_between hx.1 hx.2 hV1 hV2]
  exact Ecost_step (cK_nonneg hK) hc1 ht htu h12 hu2 hV1 hV2

lemma CdK_nonneg {K t t0 : ℝ} (htt : t ≤ t0) : 0 ≤ CdK K t t0 := by
  unfold CdK
  have : arcsin (t / u0K K) ≤ arcsin (t0 / u0K K) := by
    exact arcsin_le_arcsin (div_le_div_of_nonneg_right htt (sqrt_nonneg _))
  exact mul_nonneg (sqrt_nonneg _) (by linarith)

lemma famF_nonneg (K u w w1 : ℝ) : 0 ≤ famF K u w w1 :=
  add_nonneg (Ca_nonneg _ _ _ _) (Ca_nonneg _ _ _ _)

lemma famE_nonneg {K u w t : ℝ} (htu : t ≤ u) : 0 ≤ famE K u w t :=
  add_nonneg (add_nonneg (Ca_nonneg _ _ _ _) (CdK_nonneg htu)) (Ca_nonneg _ _ _ _)

lemma famSet_nonneg {K u w x : ℝ} (hx : x ∈ famSet K u w) : 0 ≤ x := by
  rcases hx with ⟨w1, -, -, -, rfl⟩ | ⟨t, -, htu, -, rfl⟩
  · exact famF_nonneg _ _ _ _
  · exact famE_nonneg htu

lemma famSet_nonempty {K u w : ℝ} (hK : 1 < K) (hu : 0 ≤ u) : (famSet K u w).Nonempty :=
  ⟨_, Or.inr ⟨0, le_rfl, hu, mK_pos hK, rfl⟩⟩

lemma famSet_bdd (K u w : ℝ) : BddBelow (famSet K u w) := ⟨0, fun _ hx => famSet_nonneg hx⟩

/-- `W ≤ F(u, w, w₁)` for every admissible `w₁`. -/
theorem Wv_le_famF {K u w w1 : ℝ} (hu : 0 < u) (huw1 : u ≤ w1) (hw1w : w1 ≤ w) (hw1m : w1 < mK K) :
    Wv K u w ≤ famF K u w w1 := by
  rw [Wv, if_neg (not_le.2 hu)]
  exact csInf_le (famSet_bdd K u w) (Or.inl ⟨w1, huw1, hw1w, hw1m, rfl⟩)

/-- `W ≤ E(u, w, t)` for every admissible `t`. -/
theorem Wv_le_famE {K u w t : ℝ} (hu : 0 < u) (ht : 0 ≤ t) (htu : t ≤ u) (htm : t < mK K) :
    Wv K u w ≤ famE K u w t := by
  rw [Wv, if_neg (not_le.2 hu)]
  exact csInf_le (famSet_bdd K u w) (Or.inr ⟨t, ht, htu, htm, rfl⟩)

/-- `W` is the greatest lower bound: a bound below every family cost is below `W`. -/
theorem le_Wv {K u w a : ℝ} (hK : 1 < K) (hu : 0 < u)
    (hF : ∀ w1, u ≤ w1 → w1 ≤ w → w1 < mK K → a ≤ famF K u w w1)
    (hE : ∀ t, 0 ≤ t → t ≤ u → t < mK K → a ≤ famE K u w t) : a ≤ Wv K u w := by
  rw [Wv, if_neg (not_le.2 hu)]
  refine le_csInf (famSet_nonempty hK hu.le) fun x hx => ?_
  rcases hx with ⟨w1, h1, h2, h3, rfl⟩ | ⟨t, h1, h2, h3, rfl⟩
  · exact hF w1 h1 h2 h3
  · exact hE t h1 h2 h3

theorem Wv_nonneg {K u w : ℝ} (hK : 1 < K) : 0 ≤ Wv K u w := by
  unfold Wv
  split_ifs with h
  · exact le_rfl
  · exact le_csInf (famSet_nonempty hK (le_of_lt (not_le.1 h))) fun _ hx => famSet_nonneg hx

theorem Wv_of_nonpos {K u w : ℝ} (hu : u ≤ 0) : Wv K u w = 0 := by rw [Wv, if_pos hu]

lemma tStar_lt_mK {K : ℝ} (hK : 2 < K) : tStar K < mK K := by
  have h := tStar_V0 hK
  rw [Vsq_wall_zero] at h
  have h1 : tStar K ^ 2 < mK K ^ 2 := by
    rw [mK_sq (by linarith)]
    have : 0 < 1 / K := div_pos one_pos (by linarith)
    linarith
  nlinarith [tStar_pos hK, mK_pos (show 1 < K by linarith)]

/-- On the wall start, `E(u₀, u₀, t) = Φ(t)`. -/
lemma famE_start {K t : ℝ} (hK : 1 < K) (ht : 0 ≤ t) (ht1 : t < 1) :
    famE K (u0K K) (u0K K) t = wallCl K t := by
  have hc := cK_sq_lt hK
  have hmono := Cleg_mono_snd hc (show t ^ 2 < 1 by nlinarith)
  have := hmono ht
  simp only at this
  rw [famE, Ca_self, zero_add, CdK, div_self (u0K_pos hK).ne', arcsin_one, Cl, Ca,
    abs_of_nonneg (by linarith), wallCl]

/-- The value at the start: `W(u₀, u₀) = Φ(t*)` (`K > 2`). -/
theorem Wv_start {K : ℝ} (hK : 2 < K) : Wv K (u0K K) (u0K K) = wallCl K (tStar K) := by
  have hK1 : 1 < K := by linarith
  have hu0 := u0K_pos hK1
  have hu1 := u0K_lt_one hK1
  refine le_antisymm ?_ (le_Wv hK1 hu0 (fun w1 h1 h2 h3 => ?_) (fun t h1 h2 h3 => ?_))
  · rw [← famE_start hK1 (tStar_pos hK).le (by linarith [tStar_lt_u0 hK])]
    exact Wv_le_famE hu0 (tStar_pos hK).le (tStar_lt_u0 hK).le (tStar_lt_mK hK)
  · have hw : w1 = u0K K := le_antisymm h2 h1
    subst hw
    have hm := mK_pos hK1
    have hmono := Cleg_mono_snd (cK_sq_lt hK1) (show u0K K ^ 2 < 1 by nlinarith)
    have := hmono hu0.le
    simp only at this
    have hF : famF K (u0K K) (u0K K) (u0K K) = wallCl K (u0K K) := by
      rw [famF, Ca_self, zero_add, Cl, Ca, abs_of_nonneg (by linarith), wallCl,
        div_self hu0.ne', arcsin_one]
      ring
    rw [hF]
    exact wall_min hK hu0.le le_rfl (by rw [← mK_sq hK1]; nlinarith)
  · rw [famE_start hK1 h1 (by linarith)]
    have hm := mK_pos hK1
    exact wall_min hK h1 h2 (by rw [← mK_sq hK1]; nlinarith)

/-- `W(u₀, u₀) / (2 √K) = τ* = π / 4 - c* / √K`. -/
theorem Wv_start_tau {K : ℝ} (hK : 2 < K) :
    Wv K (u0K K) (u0K K) / (2 * √K) = π / 4 - cStar K / √K := by
  rw [Wv_start hK, wall_value_tau hK]

/-- Non-vacuity of M1 and M2: `K = 4` (`c = 1/2`, `m = √3 / 2`), `u₁ = 1/10`, `u₂ = 1/5`, `w₁ = t = 1/5`,
`w = 3/10` satisfies all hypotheses of `famF_step` and `famE_step`. -/
theorem fam_step_instance :
    (1 / 5 : ℝ) < mK 4 ∧ 0 < Vsq (cK 4) (1 / 10) (3 / 10) ∧ 0 < Vsq (cK 4) (1 / 5) (3 / 10) := by
  refine ⟨?_, by unfold Vsq cK; norm_num, by unfold Vsq cK; norm_num⟩
  rw [mK, cK, lt_sqrt (by norm_num)]
  norm_num

end PartialSearch
