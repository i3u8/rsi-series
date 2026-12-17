import PartialSearch.Rect

/-!
# Partial search: the segment lemmas La and Ll

For points with `0 < u ≤ w` and `V(u, w) > 0`:

* `seg_La`: `W(u, w) ≤ W(u, w') + Ca(u; w, w')` (a-leg, `u` fixed);
* `seg_Ll`: `W(u, w) ≤ W(u', w) + Cl(w; u, u')` (l-leg, `w` fixed), also for `u' = 0`, where `W(0, w) = 0`.

Each minimizer at the far end is turned into an admissible path at the near end: by the triangle
inequality and M0 for La; by M1, M2 and the exchange lemmas M3 to M6 for Ll.
-/

open Real Set

namespace PartialSearch

lemma Ca_triangle (c u a b d : ℝ) : Ca c u a b ≤ Ca c u a d + Ca c u d b := by
  unfold Ca; linarith [abs_sub_le (Cleg c u b) (Cleg c u d) (Cleg c u a)]

/-- `V(0, w) > 0` with `w ≥ 0` forces `w < m`. -/
lemma lt_mK_of_Vsq_pos {K w : ℝ} (hK1 : 1 < K) (hw : 0 ≤ w) (h0 : 0 < Vsq (cK K) 0 w) :
    w < mK K := by
  have hm := mK_sq hK1
  have hm0 := mK_pos hK1
  rw [Vsq_comm, Vsq_wall_zero] at h0
  nlinarith

/-- La: the a-leg segment lemma. -/
theorem seg_La {K u w w' : ℝ} (hK : 2 ≤ K) (hu : 0 < u) (huw : u ≤ w) (huw' : u ≤ w')
    (hV : 0 < Vsq (cK K) u w) (hV' : 0 < Vsq (cK K) u w') :
    Wv K u w ≤ Wv K u w' + Ca (cK K) u w w' := by
  have hK1 : 1 < K := by linarith
  have hc1 := cK_le_one (show 0 < K by linarith)
  have ec := Ca_comm (cK K) u w w'
  have key := le_Wv (w := w') (a := Wv K u w - Ca (cK K) u w w') hK1 hu ?_ ?_
  · linarith
  · intro w1 h1 h2 h3
    rcases le_or_gt w1 w with hw | hw
    · have hW := Wv_le_famF hu h1 hw h3
      have tri := Ca_triangle (cK K) u w1 w w'
      unfold famF at hW ⊢
      linarith
    · have hW := Wv_le_famF hu huw le_rfl (hw.trans h3)
      have hw0 : 0 ≤ w1 := hu.le.trans h1
      have p0 : 0 < Vsq (cK K) 0 w1 := Vsq_zero_pos hK1 hw0 h3
      have pu : 0 < Vsq (cK K) u w1 := by
        have a : 0 < Vsq (cK K) w1 u := by
          rw [Vsq_comm] at hV hV'
          exact Vsq_pos_between hw.le h2 hV hV'
        rwa [Vsq_comm] at a
      have hM0 := Cl_zero_mono hc1 hu.le huw hw.le fun x hx => Vsq_pos_between hx.1 hx.2 p0 pu
      unfold famF at hW ⊢
      rw [Ca_self] at hW
      linarith [Ca_nonneg (cK K) u w1 w', Ca_nonneg (cK K) u w w']
  · intro t h1 h2 h3
    have hW := Wv_le_famE (w := w) hu h1 h2 h3
    have tri := Ca_triangle (cK K) u u w w'
    unfold famE at hW ⊢
    linarith

/-- Ll: the l-leg segment lemma. -/
theorem seg_Ll {K u u' w : ℝ} (hK : 2 ≤ K) (hu : 0 < u) (huw : u ≤ w) (hu' : 0 ≤ u') (hu'w : u' ≤ w)
    (hV : 0 < Vsq (cK K) u w) (hV' : 0 < Vsq (cK K) u' w) :
    Wv K u w ≤ Wv K u' w + Cl (cK K) w u u' := by
  have hK1 : 1 < K := by linarith
  have hc := cK_sq_lt hK1
  have hc1 := cK_le_one (show 0 < K by linarith)
  have sw : w ^ 2 < 1 := sq_lt_one_snd hV hc
  have ec : Cl (cK K) w u u' = Cl (cK K) w u' u := Ca_comm _ _ _ _
  rcases hu'.eq_or_lt with h0 | h0
  · subst h0
    rw [Wv_of_nonpos le_rfl, ec]
    have hW := Wv_le_famF hu huw le_rfl (lt_mK_of_Vsq_pos hK1 (hu.le.trans huw) hV')
    unfold famF at hW
    rw [Ca_self] at hW
    linarith
  have key := le_Wv (w := w) (a := Wv K u w - Cl (cK K) w u u') hK1 h0 ?_ ?_
  · linarith
  · intro w1 h1 h2 h3
    rcases le_or_gt u w1 with hw | hw
    · have hW := Wv_le_famF hu hw h2 h3
      rcases le_total u u' with h | h
      · have := abs_le.1 (famF_step hK hu.le h h1 h2 h3 hV hV')
        linarith
      · have := abs_le.1 (famF_step hK hu' h hw h2 h3 hV' hV)
        linarith
    · -- `u' ≤ w₁ < u`: M3 and M4 give `E(u, w, w₁)`.
      have hw0 : 0 ≤ w1 := hu'.trans h1
      have pw : 0 < Vsq (cK K) w1 w := Vsq_pos_between h1 hw.le hV' hV
      have p11 : 0 < Vsq (cK K) u' w1 := hV'.trans_le (Vsq_anti_snd hc1 hu' h1 h2)
      have p21 : 0 < Vsq (cK K) w1 w1 := pw.trans_le (Vsq_anti_snd hc1 hw0 le_rfl h2)
      have m3 := rect_M3 hc h1 le_rfl h2 p11 hV' p21 pw
      have m4 := wall_M4 hK1 hw0 hw.le huw pw hV
      have a1 : Cl (cK K) w u' u = Cl (cK K) w u' w1 + Cl (cK K) w w1 u :=
        Ca_add hc sw h1 hw.le
      have a2 : Cl (cK K) w1 0 w1 = Cl (cK K) w1 0 u' + Cl (cK K) w1 u' w1 :=
        Ca_add hc (sq_lt_one_fst pw hc) hu' h1
      have hW := Wv_le_famE (w := w) hu hw0 hw.le h3
      unfold famE at hW
      unfold famF
      linarith
  · intro t h1 h2 h3
    rcases le_or_gt t u with ht | ht
    · have hW := Wv_le_famE (w := w) hu h1 ht h3
      rcases le_total u u' with h | h
      · have := abs_le.1 (famE_step hK h1 ht h hu'w h3 hV hV')
        linarith
      · have := abs_le.1 (famE_step hK h1 h2 h huw h3 hV' hV)
        linarith
    · -- `u < t ≤ u'`: M5 and M6 give `F(u, w, t)`.
      have pt : 0 < Vsq (cK K) t w := Vsq_pos_between ht.le h2 hV hV'
      have m5 := detour_M5 hc hu.le ht.le (h2.trans hu'w) hV pt
      have m6 := detour_M6 hK1 h1 h2 hu'w pt hV'
      have a1 : Cl (cK K) w u u' = Cl (cK K) w u t + Cl (cK K) w t u' := Ca_add hc sw ht.le h2
      have a2 : Cl (cK K) t 0 t = Cl (cK K) t 0 u + Cl (cK K) t u t :=
        Ca_add hc (sq_lt_one_fst pt hc) hu.le ht.le
      have hW := Wv_le_famF hu ht.le (h2.trans hu'w) h3
      unfold famF at hW
      unfold famE
      linarith

/-- Non-vacuity of La and Ll: at `K = 4` the points `(1/10, 3/10)`, `(1/5, 3/10)` and `(1/5, 1/5)` satisfy
all hypotheses, so `seg_Ll` applies with `u = 1/5`, `u' = 1/10`, `w = 3/10` and `seg_La` with `u = 1/5`,
`w = 3/10`, `w' = 1/5`. -/
theorem seg_instance :
    0 < Vsq (cK 4) (1 / 10) (3 / 10) ∧ 0 < Vsq (cK 4) (1 / 5) (3 / 10) ∧
      0 < Vsq (cK 4) (1 / 5) (1 / 5) := by
  unfold Vsq cK; norm_num

end PartialSearch
