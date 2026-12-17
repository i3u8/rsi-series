import PartialSearch.WCont
import PartialSearch.BoundedError

/-!
# Partial search: the case `K = 2`

For `K = 2` we have `c = 0`, `m = 1`, `V² = 1 - u² - w²` and `C(x, y) = arcsin (y / √(1 - x²))`.
The l-leg denominator `√(1 - s²)` vanishes at `s = m = 1`, so the compactness argument of `Wv_cont` only
works away from the corner `(0, 1)` of `Ω`.

* `Wv_small_two`: `W(u, w) ≤ π √t + π √(u / (2 √t))` (path `G(min(w, 1 - t))` and
  `|arcsin a - arcsin b| ≤ π √(|a - b| / 2)`), so `W ≤ ε` on `Ω` near `u = 0`.
* `Wv_cont_two`: `W` is uniformly continuous on `Ω`; near `u = 0` by `Wv_small_two`, and on
  `u ≥ u₁ > 0` (where `s ≤ w ≤ √(1 - u₁²) < 1`) by uniform continuity of `U` on a compact box.
* `Wv_cont_ge`: uniform continuity of `W` on `Ω` for every `K ≥ 2`.
* `Wv_start_two`: `W(u₀, u₀) = π / 2` (the wall cost decreases on `[0, u₀]`, `t* = u₀`).
-/

open Real Set Filter Topology

namespace PartialSearch

lemma cK_two : cK 2 = 0 := by norm_num [cK]

lemma mK_two : mK 2 = 1 := by rw [mK, cK_two]; norm_num

lemma Vsq_two (u w : ℝ) : Vsq (cK 2) u w = 1 - u ^ 2 - w ^ 2 := by
  rw [cK_two]; unfold Vsq; ring

lemma Cleg_two (x y : ℝ) : Cleg (cK 2) x y = arcsin (y / √(1 - x ^ 2)) := by
  unfold Cleg; rw [cK_two]; norm_num

lemma div_sqrt_le_one {x y : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ y) : x / √y ≤ 1 := by
  rcases (sqrt_nonneg y).eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; exact zero_le_one
  · rw [div_le_one h0]; exact (le_abs_self x).trans (abs_le_sqrt h)

/-- Near `u = 0`, `W ≤ ε` on `Ω` (`K = 2`). -/
theorem Wv_small_two {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u w, u < δ → u ≤ w → 0 ≤ Vsq (cK 2) u w → Wv 2 u w ≤ ε := by
  set e := ε / (2 * π) with he
  have he0 : 0 < e := by positivity
  have hpe : π * e = ε / 2 := by rw [he]; field_simp
  set t := min (1 / 2) (e ^ 2) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 2 := min_le_left _ _
  have hst : √t ≤ e := by rw [← sqrt_sq he0.le]; exact sqrt_le_sqrt (min_le_right _ _)
  have hst0 : 0 < √t := sqrt_pos.2 ht0
  refine ⟨min (1 / 2) (2 * √t * e ^ 2), by positivity, fun u w hu huw hV => ?_⟩
  rcases le_or_gt u 0 with h | h
  · rw [Wv_of_nonpos h]; exact hε.le
  have hu2 : u ≤ 1 / 2 := hu.le.trans (min_le_left _ _)
  have hu3 : u ≤ 2 * √t * e ^ 2 := hu.le.trans (min_le_right _ _)
  rw [Vsq_two] at hV
  set w1 := min w (1 - t) with hw1def
  have hw1u : u ≤ w1 := le_min huw (by linarith)
  have hw1w : w1 ≤ w := min_le_left _ _
  have hw1t : w1 ≤ 1 - t := min_le_right _ _
  have hw10 : 0 ≤ w1 := by linarith
  have hW := Wv_le_famF h hw1u hw1w (by rw [mK_two]; linarith)
  unfold famF Cl Ca at hW
  simp only [Cleg_two] at hW
  have hA : t ≤ 1 - w1 ^ 2 := by nlinarith
  have hA0 : 0 < 1 - w1 ^ 2 := by linarith
  have hsA : √t ≤ √(1 - w1 ^ 2) := sqrt_le_sqrt hA
  have hcl : |arcsin (u / √(1 - w1 ^ 2)) - arcsin (0 / √(1 - w1 ^ 2))| ≤ ε / 2 := by
    rw [zero_div]
    have hx0 : 0 ≤ u / √(1 - w1 ^ 2) := div_nonneg h.le (sqrt_nonneg _)
    have hx1 : u / √(1 - w1 ^ 2) ≤ 1 := div_sqrt_le_one h.le (by nlinarith)
    have key := arcsin_sub_le (b := 0) (by linarith) hx1 (by norm_num) (by norm_num)
    rw [sub_zero, abs_of_nonneg hx0] at key
    have hxt : u / √(1 - w1 ^ 2) ≤ 2 * e ^ 2 := by
      rw [div_le_iff₀ (sqrt_pos.2 hA0)]
      nlinarith [sq_nonneg e]
    have : √(u / √(1 - w1 ^ 2) / 2) ≤ e := by
      rw [← sqrt_sq he0.le]; apply sqrt_le_sqrt; linarith
    calc _ ≤ π * √(u / √(1 - w1 ^ 2) / 2) := key
      _ ≤ π * e := mul_le_mul_of_nonneg_left this pi_pos.le
      _ = ε / 2 := hpe
  have hca : |arcsin (w / √(1 - u ^ 2)) - arcsin (w1 / √(1 - u ^ 2))| ≤ ε / 2 := by
    rcases le_total w (1 - t) with hwt | hwt
    · rw [hw1def, min_eq_left hwt, sub_self, abs_zero]; linarith
    rw [hw1def, min_eq_right hwt]
    have hu4 : 3 / 4 ≤ 1 - u ^ 2 := by nlinarith
    have hsu : 1 / 2 ≤ √(1 - u ^ 2) := by
      rw [show (1 / 2 : ℝ) = √((1 / 2) ^ 2) by rw [sqrt_sq (by norm_num)]]
      exact sqrt_le_sqrt (by linarith)
    have hs0 : 0 < √(1 - u ^ 2) := by linarith
    have ha1 : w / √(1 - u ^ 2) ≤ 1 := div_sqrt_le_one (h.le.trans huw) (by linarith)
    have hb0 : 0 ≤ (1 - t) / √(1 - u ^ 2) := div_nonneg (by linarith) hs0.le
    have hab : (1 - t) / √(1 - u ^ 2) ≤ w / √(1 - u ^ 2) := div_le_div_of_nonneg_right hwt hs0.le
    have key := arcsin_sub_le (by linarith) ha1 (by linarith) (hab.trans ha1)
    have hw1 : w ≤ 1 := by nlinarith
    have hd : |w / √(1 - u ^ 2) - (1 - t) / √(1 - u ^ 2)| ≤ 2 * t := by
      rw [abs_of_nonneg (by linarith), ← sub_div, div_le_iff₀ hs0]
      nlinarith
    have : √(|w / √(1 - u ^ 2) - (1 - t) / √(1 - u ^ 2)| / 2) ≤ e :=
      (sqrt_le_sqrt (by linarith)).trans hst
    calc _ ≤ π * √(|w / √(1 - u ^ 2) - (1 - t) / √(1 - u ^ 2)| / 2) := key
      _ ≤ π * e := mul_le_mul_of_nonneg_left this pi_pos.le
      _ = ε / 2 := hpe
  linarith

/-- `W` is uniformly continuous on `Ω` for `K = 2`. -/
theorem Wv_cont_two {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u w u' w', 0 ≤ u → u ≤ w → 0 ≤ Vsq (cK 2) u w →
      0 ≤ u' → u' ≤ w' → 0 ≤ Vsq (cK 2) u' w' → |u - u'| < δ → |w - w'| < δ →
      Wv 2 u w ≤ Wv 2 u' w' + ε := by
  obtain ⟨δA, hδA, hA⟩ := Wv_small_two hε
  set u1 := min (δA / 2) (1 / 2) with hu1
  have hu10 : 0 < u1 := by positivity
  have hu11 : u1 ≤ 1 / 2 := min_le_right _ _
  have hu12 : u1 ≤ δA / 2 := min_le_left _ _
  set smax := √(1 - u1 ^ 2) with hsmax
  have hsm1 : smax < 1 := by
    rw [hsmax, sqrt_lt' one_pos]; nlinarith
  have hK1 : (1 : ℝ) < 2 := by norm_num
  have hu01 := u0K_lt_one hK1
  set D : Set (ℝ × ℝ × ℝ) := Icc 0 (u0K 2) ×ˢ Icc 0 1 ×ˢ Icc 0 smax with hD
  have hDc : IsCompact D := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hcont : ContinuousOn (fun q : ℝ × ℝ × ℝ => famU 2 q.1 q.2.1 q.2.2) D := fun q hq =>
    (continuousAt_famU hK1 (by nlinarith [hq.1.1, hq.1.2])
      (by nlinarith [hq.2.2.1, hq.2.2.2])).continuousWithinAt
  obtain ⟨δB, hδB, hU⟩ := Metric.uniformContinuousOn_iff.1 (hDc.uniformContinuousOn_of_continuous hcont) ε hε
  refine ⟨min δB u1, by positivity, fun u w u' w' hu huw hV hu' hu'w hV' hdu hdw => ?_⟩
  have hdu1 := lt_of_lt_of_le hdu (min_le_left _ _)
  have hdw1 := lt_of_lt_of_le hdw (min_le_left _ _)
  have hdu2 := lt_of_lt_of_le hdu (min_le_right _ _)
  have hW' := Wv_nonneg (K := 2) (u := u') (w := w') hK1
  rcases lt_or_ge u (2 * u1) with hsmall | hbig
  · have := hA u w (by linarith) huw hV; linarith
  have hu'1 : u1 ≤ u' := by have := (abs_lt.1 hdu2).2; linarith
  -- On `u ≥ u₁`: `w ≤ smax`.
  have wle : ∀ a b, u1 ≤ a → a ≤ b → 0 ≤ Vsq (cK 2) a b → b ≤ smax := fun a b ha hab hv => by
    rw [Vsq_two] at hv
    rw [hsmax]
    exact (le_abs_self b).trans (abs_le_sqrt (by nlinarith))
  have hw := wle u w (by linarith) huw hV
  have hw' := wle u' w' hu'1 hu'w hV'
  have box : ∀ a b, 0 ≤ a → a ≤ b → 0 ≤ Vsq (cK 2) a b → a ≤ u0K 2 ∧ b ≤ 1 := fun a b ha hab hv => by
    rw [Vsq_two] at hv
    have h2 := u0K_sq hK1
    have h3 := u0K_pos hK1
    constructor
    · nlinarith
    · nlinarith
  obtain ⟨a1, a2⟩ := box u w hu huw hV
  obtain ⟨b1, b2⟩ := box u' w' hu' hu'w hV'
  have h0' : 0 < u' := lt_of_lt_of_le hu10 hu'1
  have h0 : 0 < u := by linarith
  have key := le_Wv_U (a := Wv 2 u w - ε) hK1 h0' hu'w fun s' hs0 hsw hsm => by
    have hs : min s' w ∈ Icc 0 smax := ⟨le_min hs0 (hu.trans huw), (min_le_right _ _).trans hw⟩
    have hss : |min s' w - s'| < δB := by
      rcases le_total s' w with h | h
      · rw [min_eq_left h, sub_self, abs_zero]; exact hδB
      · rw [min_eq_right h, abs_lt]; constructor <;> linarith [(abs_lt.1 hdw1).1, (abs_lt.1 hdw1).2]
    have hU' := hU (u, w, min s' w) ⟨⟨hu, a1⟩, ⟨hu.trans huw, a2⟩, hs⟩ (u', w', s')
      ⟨⟨hu', b1⟩, ⟨hu'.trans hu'w, b2⟩, ⟨hs0, hsw.trans hw'⟩⟩ (dist3_lt hdu1 hdw1 hss)
    rw [Real.dist_eq] at hU'
    have := Wv_le_famU h0 hs.1 (min_le_right _ _) (by rw [mK_two]; linarith [hs.2])
    linarith [(abs_lt.1 hU').2]
  linarith

/-- `W` is uniformly continuous on `Ω` for every `K ≥ 2`. -/
theorem Wv_cont_ge {K ε : ℝ} (hK : 2 ≤ K) (hε : 0 < ε) :
    ∃ δ > 0, ∀ u w u' w', 0 ≤ u → u ≤ w → 0 ≤ Vsq (cK K) u w →
      0 ≤ u' → u' ≤ w' → 0 ≤ Vsq (cK K) u' w' → |u - u'| < δ → |w - w'| < δ →
      Wv K u w ≤ Wv K u' w' + ε := by
  rcases hK.eq_or_lt with h | h
  · subst h; exact Wv_cont_two hε
  · exact Wv_cont h hε

/-- `W(u₀, u₀) = π / 2` for `K = 2`. -/
theorem Wv_start_two : Wv 2 (u0K 2) (u0K 2) = π / 2 := by
  have hK1 : (1 : ℝ) < 2 := by norm_num
  have hu0 := u0K_pos hK1
  have hu1 := u0K_lt_one hK1
  have hu2 : u0K 2 ^ 2 = 1 / 2 := by rw [u0K_sq hK1]; norm_num
  have hval : Cl (cK 2) (u0K 2) 0 (u0K 2) = π / 2 := by
    unfold Cl Ca
    simp only [Cleg_two, zero_div, arcsin_zero, sub_zero]
    have : u0K 2 / √(1 - u0K 2 ^ 2) = 1 := by
      rw [hu2, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← hu2, sqrt_sq hu0.le, div_self hu0.ne']
    rw [this, arcsin_one, abs_of_pos (by positivity)]
  have hF : famF 2 (u0K 2) (u0K 2) (u0K 2) = π / 2 := by
    unfold famF; rw [Ca_self, zero_add, hval]
  -- the wall cost decreases on `[0, u₀]`
  have hanti : AntitoneOn (wallCl 2) (Icc 0 (u0K 2)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t ht => (continuousAt_wallCl hK1 (by nlinarith [ht.1, ht.2])).continuousWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        exact (hasDerivAt_wallCl hK1 (by linarith [ht.1]) ht.2
          (by rw [Vsq_two]; nlinarith [ht.1, ht.2])).hasDerivWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    unfold wallDer
    have hV0 : 0 < Vsq (cK 2) t 0 := by rw [Vsq_two]; nlinarith [ht.1, ht.2]
    apply div_nonpos_of_nonpos_of_nonneg
    · have : (2 - 2) / (2 : ℝ) = 0 := by norm_num
      rw [this]
      have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 2) (sqrt_nonneg (Vsq (cK 2) t t)))
        (sqrt_nonneg (Vsq (cK 2) t 0))
      linarith
    · exact mul_nonneg (by nlinarith [ht.1, ht.2]) (sqrt_nonneg _)
  have hwall : wallCl 2 (u0K 2) = π / 2 := by
    rw [← famE_start hK1 hu0.le hu1, famE, Ca_self, CdK_self, zero_add, zero_add, hval]
  refine le_antisymm ?_ (le_Wv hK1 hu0 (fun w1 h1 h2 h3 => ?_) (fun t h1 h2 h3 => ?_))
  · rw [← hF]; exact Wv_le_famF hu0 le_rfl le_rfl (by rw [mK_two]; exact hu1)
  · rw [le_antisymm h2 h1, hF]
  · rw [famE_start hK1 h1 (by linarith), ← hwall]
    exact hanti ⟨h1, h2⟩ ⟨hu0.le, le_rfl⟩ h2

/-- Non-vacuity: at `K = 2` the start value is `π / 2 > 0`, and `W ≤ ε` near `u = 0` is not trivially
true on all of `Ω`, since `(u₀, u₀) ∈ Ω`. -/
theorem two_instance : 0 ≤ Vsq (cK 2) (u0K 2) (u0K 2) ∧ 0 < Wv 2 (u0K 2) (u0K 2) := by
  have hu2 : u0K 2 ^ 2 = 1 / 2 := by rw [u0K_sq (by norm_num : (1 : ℝ) < 2)]; norm_num
  refine ⟨by rw [Vsq_two, hu2]; norm_num, by rw [Wv_start_two]; positivity⟩

end PartialSearch
