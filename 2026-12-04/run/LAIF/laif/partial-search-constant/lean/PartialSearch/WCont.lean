import PartialSearch.Segments

/-!
# Partial search: continuity of `W` on the closed domain

Both families are one family in a single parameter `s ∈ [0, w]`, `s < m`:
`U(u, w, s) = Ca(u; max(s, u), w) + Cd(min(s, u), u) + Cl(s; 0, min(s, u))`,
which is `F(u, w, s)` for `s ≥ u` and `E(u, w, s)` for `s ≤ u`. For `K > 2` it is jointly continuous on
the compact box `[0, u₀] × [0, 1] × [0, m]` (all arcsin denominators stay positive since `u ≤ u₀ < 1` and
`s ≤ m < 1`), hence uniformly continuous there. Moving `s` to `min(s, w)` changes it by at most `|w - w'|`,
so `W` is uniformly continuous on `Ω = {0 ≤ u ≤ w, V² ≥ 0}` (`Wv_cont`), including the boundary `V = 0`
and the line `u = 0`.
-/

open Real Set Filter Topology

namespace PartialSearch

/-- The two families in one parameter. -/
noncomputable def famU (K u w s : ℝ) : ℝ :=
  Ca (cK K) u (max s u) w + CdK K (min s u) u + Cl (cK K) s 0 (min s u)

lemma famU_of_le {K u w s : ℝ} (h : u ≤ s) : famU K u w s = famF K u w s := by
  simp only [famU, famF, max_eq_left h, min_eq_right h, CdK_self, add_zero]

lemma famU_of_ge {K u w s : ℝ} (h : s ≤ u) : famU K u w s = famE K u w s := by
  simp only [famU, famE, max_eq_right h, min_eq_left h]

lemma famU_zero {K w : ℝ} (hw : 0 ≤ w) : famU K 0 w w = 0 := by
  simp only [famU, max_eq_left hw, min_eq_right hw, CdK_self, Ca_self, Cl, add_zero]

theorem Wv_le_famU {K u w s : ℝ} (hu : 0 < u) (hs : 0 ≤ s) (hsw : s ≤ w) (hsm : s < mK K) :
    Wv K u w ≤ famU K u w s := by
  rcases le_total u s with h | h
  · rw [famU_of_le h]; exact Wv_le_famF hu h hsw hsm
  · rw [famU_of_ge h]; exact Wv_le_famE hu hs h hsm

theorem le_Wv_U {K u w a : ℝ} (hK : 1 < K) (hu : 0 < u) (huw : u ≤ w)
    (h : ∀ s, 0 ≤ s → s ≤ w → s < mK K → a ≤ famU K u w s) : a ≤ Wv K u w :=
  le_Wv hK hu (fun w1 h1 h2 h3 => by
      have := h w1 (hu.le.trans h1) h2 h3; rwa [famU_of_le h1] at this)
    (fun t h1 h2 h3 => by
      have := h t h1 (h2.trans huw) h3; rwa [famU_of_ge h2] at this)

/-- Continuity of a leg primitive away from `x² = 1`. -/
lemma continuousAt_Cleg {X : Type*} [TopologicalSpace X] {c : ℝ} {f g : X → ℝ} {p : X}
    (hc : c ^ 2 < 1) (hf : ContinuousAt f p) (hg : ContinuousAt g p) (hx : f p ^ 2 < 1) :
    ContinuousAt (fun q => Cleg c (f q) (g q)) p := by
  have hd : √((1 - c ^ 2) * (1 - f p ^ 2)) ≠ 0 :=
    (sqrt_pos.2 (mul_pos (by linarith) (by linarith))).ne'
  have h1 : ContinuousAt (fun q => √((1 - c ^ 2) * (1 - f q ^ 2))) p :=
    (continuousAt_const.mul (continuousAt_const.sub (hf.pow 2))).sqrt
  exact ((hg.sub (continuousAt_const.mul hf)).div h1 hd).arcsin

lemma continuousAt_Ca {X : Type*} [TopologicalSpace X] {c : ℝ} {f g h : X → ℝ} {p : X}
    (hc : c ^ 2 < 1) (hf : ContinuousAt f p) (hg : ContinuousAt g p) (hh : ContinuousAt h p)
    (hx : f p ^ 2 < 1) : ContinuousAt (fun q => Ca c (f q) (g q) (h q)) p :=
  ((continuousAt_Cleg hc hf hh hx).sub (continuousAt_Cleg hc hf hg hx)).abs

lemma continuous_CdK (K : ℝ) : Continuous (fun p : ℝ × ℝ => CdK K p.1 p.2) := by
  unfold CdK
  fun_prop

/-- `U` is jointly continuous where `u² < 1` and `s² < 1`. -/
theorem continuousAt_famU {K : ℝ} (hK : 1 < K) {p : ℝ × ℝ × ℝ} (hu : p.1 ^ 2 < 1)
    (hs : p.2.2 ^ 2 < 1) : ContinuousAt (fun q : ℝ × ℝ × ℝ => famU K q.1 q.2.1 q.2.2) p := by
  have hc := cK_sq_lt hK
  have c1 : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.1) p := continuous_fst.continuousAt
  have c2 : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.2.1) p := (continuous_fst.comp continuous_snd).continuousAt
  have c3 : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.2.2) p := (continuous_snd.comp continuous_snd).continuousAt
  have cmax : ContinuousAt (fun q : ℝ × ℝ × ℝ => max q.2.2 q.1) p := Filter.Tendsto.max c3 c1
  have cmin : ContinuousAt (fun q : ℝ × ℝ × ℝ => min q.2.2 q.1) p := Filter.Tendsto.min c3 c1
  have cd : ContinuousAt (fun q : ℝ × ℝ × ℝ => CdK K (min q.2.2 q.1) q.1) p :=
    (continuous_CdK K).continuousAt.comp (f := fun q : ℝ × ℝ × ℝ => (min q.2.2 q.1, q.1))
      (cmin.prodMk c1)
  exact ((continuousAt_Ca hc c1 cmax c2 hu).add cd).add
    (continuousAt_Ca hc c3 continuousAt_const cmin hs)

/-- `W ≤ U(u, w, s)` also at the closed end `s = m` (for `K > 2`). -/
theorem Wv_le_famU_closed {K u w s : ℝ} (hK : 2 < K) (hu : 0 < u) (hu1 : u ^ 2 < 1) (hs : 0 ≤ s)
    (hsw : s ≤ w) (hsm : s ≤ mK K) : Wv K u w ≤ famU K u w s := by
  rcases hsm.lt_or_eq with h | h
  · exact Wv_le_famU hu hs hsw h
  subst h
  have hK1 : 1 < K := by linarith
  have hm0 := mK_pos hK1
  have hm1 := mK_lt_one hK
  have hcont : ContinuousAt (fun s => famU K u w s) (mK K) := by
    have := continuousAt_famU (p := (u, w, mK K)) hK1 hu1 (by nlinarith)
    exact this.comp (f := fun s => (u, w, s)) (continuousAt_const.prodMk
      (continuousAt_const.prodMk continuousAt_id))
  refine ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (mK K)))) ?_
  filter_upwards [Ioo_mem_nhdsLT hm0] with s hs'
  exact Wv_le_famU hu hs'.1.le (hs'.2.le.trans hsw) hs'.2

/-- Facts on `Ω`: `V(u, w) ≥ 0` with `0 ≤ u ≤ w` gives `u ≤ u₀`, `w ≤ 1`, and `w ≤ m` if `u = 0`. -/
lemma dom_facts {K u w : ℝ} (hK1 : 1 < K) (hu : 0 ≤ u) (huw : u ≤ w) (hV : 0 ≤ Vsq (cK K) u w) :
    u ≤ u0K K ∧ w ≤ 1 ∧ (u = 0 → w ≤ mK K) := by
  have hc := cK_sq_lt hK1
  have hc1 := cK_le_one (show 0 < K by linarith)
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 0 ≤ Vsq (cK K) u u := hV.trans (Vsq_anti_snd hc1 hu le_rfl huw)
    rw [Vsq_wall_diag (by linarith)] at h1
    have h2 := u0K_sq hK1
    have h3 := u0K_pos hK1
    have : u ^ 2 ≤ (K - 1) / K := by
      have hK0 : 0 < 4 / K := by positivity
      nlinarith
    nlinarith
  · rw [Vsq_comm, Vsq_eq] at hV
    have h1 : 0 ≤ (1 - cK K ^ 2) * (1 - w ^ 2) := by nlinarith [sq_nonneg (u - cK K * w)]
    have h2 := (mul_nonneg_iff_of_pos_left (by linarith : (0 : ℝ) < 1 - cK K ^ 2)).1 h1
    nlinarith
  · rintro rfl
    rw [Vsq_comm, Vsq_wall_zero] at hV
    have := mK_sq hK1
    have := mK_pos hK1
    nlinarith

lemma dist3_lt {a b c a' b' c' δ : ℝ} (h1 : |a - a'| < δ) (h2 : |b - b'| < δ) (h3 : |c - c'| < δ) :
    dist ((a, b, c) : ℝ × ℝ × ℝ) (a', b', c') < δ := by
  simp only [Prod.dist_eq, Real.dist_eq]
  exact max_lt h1 (max_lt h2 h3)

/-- `W` is uniformly continuous on `Ω` for `K > 2`. -/
theorem Wv_cont {K ε : ℝ} (hK : 2 < K) (hε : 0 < ε) :
    ∃ δ > 0, ∀ u w u' w', 0 ≤ u → u ≤ w → 0 ≤ Vsq (cK K) u w →
      0 ≤ u' → u' ≤ w' → 0 ≤ Vsq (cK K) u' w' → |u - u'| < δ → |w - w'| < δ →
      Wv K u w ≤ Wv K u' w' + ε := by
  have hK1 : 1 < K := by linarith
  have hm1 := mK_lt_one hK
  have hu01 := u0K_lt_one hK1
  set D : Set (ℝ × ℝ × ℝ) := Icc 0 (u0K K) ×ˢ Icc 0 1 ×ˢ Icc 0 (mK K) with hD
  have hDc : IsCompact D := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hcont : ContinuousOn (fun q : ℝ × ℝ × ℝ => famU K q.1 q.2.1 q.2.2) D := fun q hq =>
    (continuousAt_famU hK1 (by nlinarith [hq.1.1, hq.1.2]) (by nlinarith [hq.2.2.1, hq.2.2.2])).continuousWithinAt
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff.1 (hDc.uniformContinuousOn_of_continuous hcont) ε hε
  refine ⟨δ, hδ, fun u w u' w' hu huw hV hu' hu'w hV' hdu hdw => ?_⟩
  obtain ⟨a1, a2, a3⟩ := dom_facts hK1 hu huw hV
  obtain ⟨b1, b2, b3⟩ := dom_facts hK1 hu' hu'w hV'
  have hW' := Wv_nonneg (K := K) (u := u') (w := w') hK1
  rcases hu.eq_or_lt with h0 | h0
  · rw [← h0, Wv_of_nonpos le_rfl]; linarith
  have bound : ∀ s s', s ∈ Icc 0 (mK K) → s' ∈ Icc 0 (mK K) → |s - s'| < δ →
      famU K u w s < famU K u' w' s' + ε := fun s s' hs hs' hss => by
    have := hU (u, w, s) ⟨⟨hu, a1⟩, ⟨hu.trans huw, a2⟩, hs⟩ (u', w', s') ⟨⟨hu', b1⟩, ⟨hu'.trans hu'w, b2⟩, hs'⟩
      (dist3_lt hdu hdw hss)
    rw [Real.dist_eq] at this
    linarith [(abs_lt.1 this).2]
  have hu1 : u ^ 2 < 1 := by nlinarith
  rcases hu'.eq_or_lt with h0' | h0'
  · -- `u' = 0`: `W(u', w') = 0`, use `s = min(w, w')` against `U(0, w', w') = 0`.
    subst h0'
    have hwm := b3 rfl
    rw [Wv_of_nonpos le_rfl]
    have hs : min w w' ∈ Icc 0 (mK K) :=
      ⟨le_min (hu.trans huw) hu'w, (min_le_right _ _).trans hwm⟩
    have hss : |min w w' - w'| < δ := by
      rcases le_total w w' with h | h
      · rw [min_eq_left h]; exact hdw
      · rw [min_eq_right h, sub_self, abs_zero]; exact hδ
    have := bound _ _ hs ⟨hu'w, hwm⟩ hss
    rw [famU_zero hu'w] at this
    have := Wv_le_famU_closed hK h0 hu1 hs.1 (min_le_left _ _) hs.2
    linarith
  · have key := le_Wv_U (a := Wv K u w - ε) hK1 h0' hu'w fun s' hs0 hsw hsm => by
      have hs : min s' w ∈ Icc 0 (mK K) :=
        ⟨le_min hs0 (hu.trans huw), (min_le_left _ _).trans hsm.le⟩
      have hss : |min s' w - s'| < δ := by
        rcases le_total s' w with h | h
        · rw [min_eq_left h, sub_self, abs_zero]; exact hδ
        · rw [min_eq_right h, abs_lt]; constructor <;> linarith [(abs_lt.1 hdw).1, (abs_lt.1 hdw).2]
      have := bound _ _ hs ⟨hs0, hsm.le⟩ hss
      have := Wv_le_famU h0 hs.1 (min_le_right _ _) (lt_of_le_of_lt (min_le_left _ _) hsm)
      linarith
    linarith

/-- Non-vacuity: `U` is not identically zero; at `K = 4`, `U(1/5, 3/10, 0) = E(1/5, 3/10, 0) > 0` since its wall
slide `Cd(0, 1/5) = 2 arcsin(1/(5 u₀))` is positive. -/
theorem famU_pos_instance : 0 < famU 4 (1 / 5) (3 / 10) 0 := by
  rw [famU_of_ge (by norm_num)]
  have h1 : 0 < CdK 4 0 (1 / 5) := by
    unfold CdK
    have hu := u0K_pos (show (1 : ℝ) < 4 by norm_num)
    rw [zero_div, arcsin_zero, sub_zero]
    exact mul_pos (sqrt_pos.2 (by norm_num)) (arcsin_pos.2 (div_pos (by norm_num) hu))
  exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (Ca_nonneg _ _ _ _) h1) (Ca_nonneg _ _ _ _)

end PartialSearch
