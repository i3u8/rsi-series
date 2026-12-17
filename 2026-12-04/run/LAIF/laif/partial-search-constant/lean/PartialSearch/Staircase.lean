import PartialSearch.Segments

/-!
# Partial search: two-leg staircases

Between two points `P = (u, w)` and `P' = (u', w')` with `0 < u ≤ w`, `0 < u' ≤ w'`, the staircase through
the corner on the wall side (`(u, w')` if `u ≤ w'`, else `(u', w)`) gives, by La and Ll,
`W(P) ≤ W(P') + (|u - u'| + |w - w'|) / v` as soon as `V ≥ v > 0` at `P`, `P'` and both corners
(`stair`). `V²` is concave along axis lines, so `V ≥ v` at the ends of a leg gives `V ≥ v` on the leg
(`Vsq_ge_min_between`), and a leg costs at most its length divided by `v` (`Ca_le_abs`).
-/

open Real Set

namespace PartialSearch

/-- `V²` is concave in its first variable: on `[a, b]` it is at least the smaller end value. -/
lemma Vsq_ge_min_between {c a b x w : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    min (Vsq c a w) (Vsq c b w) ≤ Vsq c x w := by
  have key : (b - a) * Vsq c x w =
      (b - x) * Vsq c a w + (x - a) * Vsq c b w + (b - a) * (x - a) * (b - x) := by
    unfold Vsq; ring
  have h1 := min_le_left (Vsq c a w) (Vsq c b w)
  have h2 := min_le_right (Vsq c a w) (Vsq c b w)
  rcases hax.eq_or_lt with rfl | hlt
  · exact h1
  have hba : 0 < b - a := by linarith
  have e1 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ b - x by linarith)
  have e2 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ x - a by linarith)
  have e3 : 0 ≤ (b - a) * (x - a) * (b - x) :=
    mul_nonneg (mul_nonneg hba.le (by linarith)) (by linarith)
  have : (b - a) * min (Vsq c a w) (Vsq c b w) ≤ (b - a) * Vsq c x w := by nlinarith
  exact le_of_mul_le_mul_left this hba

/-- A leg costs at most its length over `v` when `V ≥ v` at both of its ends. -/
lemma Ca_le_abs {c u a b v : ℝ} (hv : 0 < v) (ha : v ^ 2 ≤ Vsq c u a) (hb : v ^ 2 ≤ Vsq c u b) :
    Ca c u a b ≤ |b - a| / v := by
  have hcon : ∀ p q : ℝ, p ≤ q → v ^ 2 ≤ Vsq c u p → v ^ 2 ≤ Vsq c u q →
      ∀ y ∈ Icc p q, v ^ 2 ≤ Vsq c u y := fun p q hpq hp hq y hy => by
    have := Vsq_ge_min_between (c := c) (w := u) hy.1 hy.2
    rw [Vsq_comm c p u, Vsq_comm c q u, Vsq_comm c y u] at this
    exact (le_min hp hq).trans this
  rcases le_total a b with h | h
  · rw [abs_of_nonneg (by linarith)]
    exact Ca_le_length h hv (hcon _ _ h ha hb)
  · rw [Ca_comm, abs_of_nonpos (by linarith), neg_sub]
    exact Ca_le_length h hv (hcon _ _ h hb ha)

lemma Cl_le_abs {c w a b v : ℝ} (hv : 0 < v) (ha : v ^ 2 ≤ Vsq c a w) (hb : v ^ 2 ≤ Vsq c b w) :
    Cl c w a b ≤ |b - a| / v :=
  Ca_le_abs hv (by rwa [Vsq_comm]) (by rwa [Vsq_comm])

/-- The two-leg staircase bound. -/
theorem stair {K u w u' w' v : ℝ} (hK : 2 ≤ K) (hu : 0 < u) (huw : u ≤ w) (hu' : 0 < u')
    (hu'w' : u' ≤ w') (hv : 0 < v) (hP : v ^ 2 ≤ Vsq (cK K) u w) (hP' : v ^ 2 ≤ Vsq (cK K) u' w')
    (hZ1 : v ^ 2 ≤ Vsq (cK K) u w') (hZ2 : v ^ 2 ≤ Vsq (cK K) u' w) :
    Wv K u w ≤ Wv K u' w' + (|u - u'| + |w - w'|) / v := by
  have hv2 := pow_pos hv 2
  have s1 : |w' - w| = |w - w'| := abs_sub_comm _ _
  have s2 : |u' - u| = |u - u'| := abs_sub_comm _ _
  have split : (|u - u'| + |w - w'|) / v = |w - w'| / v + |u - u'| / v := by ring
  rw [split]
  rcases le_or_gt u w' with h | h
  · have la := seg_La hK hu huw h (hv2.trans_le hP) (hv2.trans_le hZ1)
    have ll := seg_Ll hK hu h hu'.le hu'w' (hv2.trans_le hZ1) (hv2.trans_le hP')
    have c1 := Ca_le_abs hv hP hZ1
    have c2 := Cl_le_abs hv hZ1 hP'
    rw [s1] at c1; rw [s2] at c2
    linarith
  · have hu'w : u' ≤ w := by linarith
    have ll := seg_Ll hK hu huw hu'.le hu'w (hv2.trans_le hP) (hv2.trans_le hZ2)
    have la := seg_La hK hu' hu'w hu'w' (hv2.trans_le hZ2) (hv2.trans_le hP')
    have c1 := Ca_le_abs hv hZ2 hP'
    have c2 := Cl_le_abs hv hP hZ2
    rw [s1] at c1; rw [s2] at c2
    linarith

/-- `V²` moves by at most `4 |w' - w|` along an a-leg inside `[-1, 1]²` (`|c| ≤ 1`). -/
lemma Vsq_lip_snd {c u w w' : ℝ} (hc : |c| ≤ 1) (hu : |u| ≤ 1) (hw : |w| ≤ 1) (hw' : |w'| ≤ 1) :
    Vsq c u w - 4 * |w - w'| ≤ Vsq c u w' := by
  have e : Vsq c u w' = Vsq c u w + (w - w') * (w + w' - 2 * c * u) := by unfold Vsq; ring
  have hcu : |c * u| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg c, abs_nonneg u]
  have hX : |w + w' - 2 * c * u| ≤ 4 := by
    have a1 := abs_le.1 hw
    have a2 := abs_le.1 hw'
    have a3 := abs_le.1 hcu
    rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  have h1 := neg_abs_le ((w - w') * (w + w' - 2 * c * u))
  rw [abs_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left hX (abs_nonneg (w - w'))
  rw [e]
  linarith

lemma Vsq_lip_fst {c u u' w : ℝ} (hc : |c| ≤ 1) (hu : |u| ≤ 1) (hu' : |u'| ≤ 1) (hw : |w| ≤ 1) :
    Vsq c u w - 4 * |u - u'| ≤ Vsq c u' w := by
  rw [Vsq_comm c u w, Vsq_comm c u' w]; exact Vsq_lip_snd hc hw hu hu'

/-- Non-vacuity of `stair`: at `K = 4`, `v = 1/2`, the points `(1/10, 1/5)`, `(1/5, 3/10)` and both corners
`(1/10, 3/10)`, `(1/5, 1/5)` have `V² ≥ 1/4`. -/
theorem stair_instance :
    (1 / 2 : ℝ) ^ 2 ≤ Vsq (cK 4) (1 / 10) (1 / 5) ∧ (1 / 2 : ℝ) ^ 2 ≤ Vsq (cK 4) (1 / 5) (3 / 10) ∧
      (1 / 2 : ℝ) ^ 2 ≤ Vsq (cK 4) (1 / 10) (3 / 10) ∧ (1 / 2 : ℝ) ^ 2 ≤ Vsq (cK 4) (1 / 5) (1 / 5) := by
  unfold Vsq cK; norm_num

end PartialSearch
