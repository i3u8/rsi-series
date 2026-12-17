import PartialSearch.Families

/-!
# Partial search: the exchange lemmas M3 to M6

With `C = Cleg` and `D = Dleg` (`∂ₓ C`), each lemma compares two staircase paths between the same points.
Its proof is the sign of one derivative: `y ↦ D(x, y) - f(x, y)` has derivative `(1 + c)(x - y) / V³`
(`hasDerivAt_DmF`), and `y ↦ D(x, y) + f(x, y)` has derivative `(1 - c)(x + y) / V³` (`hasDerivAt_DpF`).

* `rect_M3` (rectangle): `u₁ ≤ u ≤ w₂ ≤ w`:
  `Ca(u; w₂, w) + Cl(w₂; u₁, u) ≤ Cl(w; u₁, u) + Ca(u₁; w₂, w)`.
* `wall_M4` (wall): `0 ≤ t ≤ u ≤ w`: `Ca(u; u, w) + Cd(t, u) ≤ Cl(w; t, u) + Ca(t; t, w)`.
* `detour_M5`: `0 ≤ u ≤ t ≤ w`: `Ca(u; t, w) ≤ Cl(w; u, t) + Ca(t; t, w) + Cl(t; u, t)`.
* `detour_M6`: `0 ≤ t ≤ x ≤ w`: `Ca(t; t, w) ≤ Cl(w; t, x) + Ca(x; x, w) + Cd(t, x)`.

`V > 0` is assumed at the corners of the region swept; `V²` is concave along axis lines, so it is then
positive on the whole region (`Vsq_pos_rect`).
-/

open Real Set

namespace PartialSearch

lemma sq_lt_one_fst {c x y : ℝ} (h : 0 < Vsq c x y) (hc : c ^ 2 < 1) : x ^ 2 < 1 := by
  have := one_sub_sq_pos h hc; linarith

lemma sq_lt_one_snd {c x y : ℝ} (h : 0 < Vsq c x y) (hc : c ^ 2 < 1) : y ^ 2 < 1 :=
  sq_lt_one_fst (by rwa [Vsq_comm]) hc

lemma Ca_eq_sub {c u w1 w2 : ℝ} (hc : c ^ 2 < 1) (hu : u ^ 2 < 1) (h : w1 ≤ w2) :
    Ca c u w1 w2 = Cleg c u w2 - Cleg c u w1 := by
  have := Cleg_mono_snd hc hu h
  simp only at this
  rw [Ca, abs_of_nonneg (by linarith)]

lemma Cl_eq_sub {c w u1 u2 : ℝ} (hc : c ^ 2 < 1) (hw : w ^ 2 < 1) (h : u1 ≤ u2) :
    Cl c w u1 u2 = Cleg c w u2 - Cleg c w u1 := Ca_eq_sub hc hw h

/-- `V²` is positive on a rectangle if it is positive at its four corners. -/
lemma Vsq_pos_rect {c x1 x2 y1 y2 x y : ℝ} (hx1 : x1 ≤ x) (hx2 : x ≤ x2) (hy1 : y1 ≤ y)
    (hy2 : y ≤ y2) (h11 : 0 < Vsq c x1 y1) (h12 : 0 < Vsq c x1 y2) (h21 : 0 < Vsq c x2 y1)
    (h22 : 0 < Vsq c x2 y2) : 0 < Vsq c x y := by
  have a1 : 0 < Vsq c x y1 := Vsq_pos_between hx1 hx2 h11 h21
  have a2 : 0 < Vsq c x y2 := Vsq_pos_between hx1 hx2 h12 h22
  rw [Vsq_comm] at a1 a2 ⊢
  exact Vsq_pos_between hy1 hy2 a1 a2

lemma one_add_nonneg_of_sq {c : ℝ} (hc : c ^ 2 < 1) : 0 ≤ 1 + c := by nlinarith
lemma one_sub_nonneg_of_sq {c : ℝ} (hc : c ^ 2 < 1) : 0 ≤ 1 - c := by nlinarith

/-- `y ↦ D(x, y) - f(x, y)` is nondecreasing for `y ≤ x`. -/
lemma DmF_mono_le {c x a b : ℝ} (hc : c ^ 2 < 1) (hbx : b ≤ x)
    (hpos : ∀ y ∈ Icc a b, 0 < Vsq c x y) : MonotoneOn (fun y => Dleg c x y - fV c x y) (Icc a b) :=
  monotoneOn_Icc_of_hasDerivAt (fun y hy => hasDerivAt_DmF (hpos y hy) hc) fun y hy =>
    div_nonneg (mul_nonneg (one_add_nonneg_of_sq hc) (by linarith [hy.2]))
      (pow_pos (sqrt_pos.2 (hpos y hy)) 3).le

/-- `y ↦ D(x, y) - f(x, y)` is nonincreasing for `y ≥ x`. -/
lemma DmF_anti_ge {c x a b : ℝ} (hc : c ^ 2 < 1) (hxa : x ≤ a)
    (hpos : ∀ y ∈ Icc a b, 0 < Vsq c x y) : AntitoneOn (fun y => Dleg c x y - fV c x y) (Icc a b) :=
  antitoneOn_Icc_of_hasDerivAt (fun y hy => hasDerivAt_DmF (hpos y hy) hc) fun y hy =>
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (one_add_nonneg_of_sq hc) (by linarith [hy.1]))
      (pow_pos (sqrt_pos.2 (hpos y hy)) 3).le

/-- `y ↦ D(x, y) + f(x, y)` is nondecreasing for `x + y ≥ 0`. -/
lemma DpF_mono {c x a b : ℝ} (hc : c ^ 2 < 1) (hxa : 0 ≤ x + a)
    (hpos : ∀ y ∈ Icc a b, 0 < Vsq c x y) : MonotoneOn (fun y => Dleg c x y + fV c x y) (Icc a b) :=
  monotoneOn_Icc_of_hasDerivAt (fun y hy => hasDerivAt_DpF (hpos y hy) hc) fun y hy =>
    div_nonneg (mul_nonneg (one_sub_nonneg_of_sq hc) (by linarith [hy.1]))
      (pow_pos (sqrt_pos.2 (hpos y hy)) 3).le

/-- `d/dx Cd(t, x) = 2 f(x, x)` on `(-u₀, u₀)`. -/
lemma hasDerivAt_CdK {K t x : ℝ} (hK : 1 < K) (h0 : -u0K K < x) (h1 : x < u0K K) :
    HasDerivAt (fun x => CdK K t x) (2 * fV (cK K) x x) x := by
  have hfun : (fun x => CdK K t x) =
      fun x => 2 * (√K / 2 * arcsin (x / u0K K)) - √K * arcsin (t / u0K K) := by
    funext x; unfold CdK; ring
  rw [hfun]
  exact ((hasDerivAt_wall_prim hK h0 h1).const_mul 2).sub_const _

lemma CdK_self (K t : ℝ) : CdK K t t = 0 := by simp [CdK]

/-- M3 (rectangle): lowering `w` first and then `u` costs at most lowering `u` first. -/
theorem rect_M3 {c u1 u w2 w : ℝ} (hc : c ^ 2 < 1) (h1 : u1 ≤ u) (h2 : u ≤ w2) (h3 : w2 ≤ w)
    (p11 : 0 < Vsq c u1 w2) (p12 : 0 < Vsq c u1 w) (p21 : 0 < Vsq c u w2) (p22 : 0 < Vsq c u w) :
    Ca c u w2 w + Cl c w2 u1 u ≤ Cl c w u1 u + Ca c u1 w2 w := by
  have hpos : ∀ x ∈ Icc u1 u, ∀ y ∈ Icc w2 w, 0 < Vsq c x y := fun x hx y hy =>
    Vsq_pos_rect hx.1 hx.2 hy.1 hy.2 p11 p12 p21 p22
  have hderiv : ∀ z ∈ Icc w2 w, HasDerivAt
      (fun z => (Cleg c w u - Cleg c w u1) + (Cleg c u1 w - Cleg c u1 z) -
        (Cleg c u w - Cleg c u z) - (Cleg c z u - Cleg c z u1))
      ((fV c z u - Dleg c z u) - (fV c z u1 - Dleg c z u1)) z := fun z hz => by
    have q1 : 0 < Vsq c u1 z := hpos u1 ⟨le_rfl, h1⟩ z hz
    have q2 : 0 < Vsq c u z := hpos u ⟨h1, le_rfl⟩ z hz
    have e1 := hasDerivAt_Cleg_snd q1
    have e2 := hasDerivAt_Cleg_snd q2
    have e3 := hasDerivAt_Cleg_fst (show 0 < Vsq c z u by rw [Vsq_comm]; exact q2) hc
    have e4 := hasDerivAt_Cleg_fst (show 0 < Vsq c z u1 by rw [Vsq_comm]; exact q1) hc
    refine ((((e1.const_sub (Cleg c u1 w)).const_add (Cleg c w u - Cleg c w u1)).sub
      (e2.const_sub (Cleg c u w))).sub (e3.sub e4)).congr_deriv ?_
    rw [fV_comm c u1 z, fV_comm c u z]
    unfold Dleg
    ring
  have hanti := antitoneOn_Icc_of_hasDerivAt hderiv fun z hz => by
    have hm := DmF_mono_le (x := z) (a := u1) (b := u) hc (h2.trans hz.1)
      (fun y hy => by rw [Vsq_comm]; exact hpos y hy z hz)
    have := hm ⟨le_rfl, h1⟩ ⟨h1, le_rfl⟩ h1
    simp only at this
    linarith
  have key := hanti ⟨le_rfl, h3⟩ ⟨h3, le_rfl⟩ h3
  simp only at key
  have sw : w ^ 2 < 1 := sq_lt_one_snd p22 hc
  have sw2 : w2 ^ 2 < 1 := sq_lt_one_snd p21 hc
  rw [Ca_eq_sub hc (sq_lt_one_fst p22 hc) h3, Cl_eq_sub hc sw2 h1, Cl_eq_sub hc sw h1,
    Ca_eq_sub hc (sq_lt_one_fst p12 hc) h3]
  linarith

/-- M4 (wall): sliding along the wall costs at most the l-leg plus the a-leg from `(t, t)`. -/
theorem wall_M4 {K t u w : ℝ} (hK : 1 < K) (ht : 0 ≤ t) (htu : t ≤ u) (huw : u ≤ w)
    (pt : 0 < Vsq (cK K) t w) (pu : 0 < Vsq (cK K) u w) :
    Ca (cK K) u u w + CdK K t u ≤ Cl (cK K) w t u + Ca (cK K) t t w := by
  have hc := cK_sq_lt hK
  have hc1 := cK_le_one (show 0 < K by linarith)
  have hpw : ∀ x ∈ Icc t u, 0 < Vsq (cK K) x w := fun x hx => Vsq_pos_between hx.1 hx.2 pt pu
  have hxy : ∀ x ∈ Icc t u, ∀ y ∈ Icc x w, 0 < Vsq (cK K) x y := fun x hx y hy =>
    (hpw x hx).trans_le (Vsq_anti_snd hc1 (ht.trans hx.1) hy.1 hy.2)
  have hu0 : ∀ x ∈ Icc t u, x < u0K K := fun x hx =>
    lt_u0_of_Vsq_pos hK (ht.trans hx.1) (hx.2.trans huw) (hpw x hx)
  have hderiv : ∀ x ∈ Icc t u, HasDerivAt
      (fun x => (Cleg (cK K) x w - Cleg (cK K) x x) + CdK K t x -
        (Cleg (cK K) w x - Cleg (cK K) w t) - (Cleg (cK K) t w - Cleg (cK K) t t))
      ((Dleg (cK K) x w - fV (cK K) x w) - (Dleg (cK K) x x - fV (cK K) x x)) x := fun x hx => by
    have hx0 : -u0K K < x := by linarith [u0K_pos hK, hx.1]
    have hd : 0 < Vsq (cK K) x x := Vsq_wall_diag_pos hK hx0 (hu0 x hx)
    have e1 := hasDerivAt_Cleg_fst (hpw x hx) hc
    have e2 := hasDerivAt_Cleg_diag hd hc
    have e3 := hasDerivAt_CdK (t := t) hK hx0 (hu0 x hx)
    have e4 := hasDerivAt_Cleg_snd (show 0 < Vsq (cK K) w x by rw [Vsq_comm]; exact hpw x hx)
    refine ((((e1.sub e2).add e3).sub (e4.sub_const (Cleg (cK K) w t))).sub_const
      (Cleg (cK K) t w - Cleg (cK K) t t)).congr_deriv ?_
    rw [diag_split hd hc, fV_comm (cK K) w x]
    unfold Dleg
    ring
  have hanti := antitoneOn_Icc_of_hasDerivAt hderiv fun x hx => by
    have ha := DmF_anti_ge (x := x) (a := x) (b := w) hc le_rfl (hxy x hx)
    have := ha ⟨le_rfl, hx.2.trans huw⟩ ⟨hx.2.trans huw, le_rfl⟩ (hx.2.trans huw)
    simp only at this
    linarith
  have key := hanti ⟨le_rfl, htu⟩ ⟨htu, le_rfl⟩ htu
  simp only [CdK_self] at key
  have sw : w ^ 2 < 1 := sq_lt_one_snd pu hc
  rw [Ca_eq_sub hc (sq_lt_one_fst pu hc) huw, Cl_eq_sub hc sw htu,
    Ca_eq_sub hc (sq_lt_one_fst pt hc) (htu.trans huw)]
  linarith

/-- M5 (detour): the a-leg from `(u, w)` down to `(u, t)` costs at most the detour through `(t, w)` and
`(t, t)`. -/
theorem detour_M5 {c u t w : ℝ} (hc : c ^ 2 < 1) (hu : 0 ≤ u) (hut : u ≤ t) (htw : t ≤ w)
    (pu : 0 < Vsq c u w) (pt : 0 < Vsq c t w) :
    Ca c u t w ≤ Cl c w u t + Ca c t t w + Cl c t u t := by
  have hc1 : c ≤ 1 := by nlinarith
  have put : 0 < Vsq c u t := pu.trans_le (Vsq_anti_snd hc1 hu hut htw)
  have ptt : 0 < Vsq c t t := pt.trans_le (Vsq_anti_snd hc1 (hu.trans hut) le_rfl htw)
  have hpos : ∀ x ∈ Icc u t, ∀ y ∈ Icc t w, 0 < Vsq c x y := fun x hx y hy =>
    Vsq_pos_rect hx.1 hx.2 hy.1 hy.2 put pu ptt pt
  have hderiv : ∀ x ∈ Icc u t, HasDerivAt
      (fun x => (Cleg c w x - Cleg c w u) + (Cleg c x w - Cleg c x t) + (Cleg c t x - Cleg c t u) -
        (Cleg c u w - Cleg c u t))
      (((Dleg c x w + fV c x w) - (Dleg c x t + fV c x t)) + 2 * fV c x t) x := fun x hx => by
    have qw := hpos x hx w ⟨htw, le_rfl⟩
    have qt := hpos x hx t ⟨le_rfl, htw⟩
    have e1 := hasDerivAt_Cleg_snd (show 0 < Vsq c w x by rw [Vsq_comm]; exact qw)
    have e2 := hasDerivAt_Cleg_fst qw hc
    have e3 := hasDerivAt_Cleg_fst qt hc
    have e4 := hasDerivAt_Cleg_snd (show 0 < Vsq c t x by rw [Vsq_comm]; exact qt)
    refine ((((e1.sub_const (Cleg c w u)).add (e2.sub e3)).add (e4.sub_const (Cleg c t u))).sub_const
      (Cleg c u w - Cleg c u t)).congr_deriv ?_
    rw [fV_comm c w x, fV_comm c t x]
    unfold Dleg
    ring
  have hmono := monotoneOn_Icc_of_hasDerivAt hderiv fun x hx => by
    have hm := DpF_mono (x := x) (a := t) (b := w) hc (by linarith [hx.1]) (hpos x hx)
    have := hm ⟨le_rfl, htw⟩ ⟨htw, le_rfl⟩ htw
    simp only at this
    linarith [fV_nonneg c x t]
  have key := hmono ⟨le_rfl, hut⟩ ⟨hut, le_rfl⟩ hut
  simp only at key
  have sw : w ^ 2 < 1 := sq_lt_one_snd pu hc
  have st : t ^ 2 < 1 := sq_lt_one_fst pt hc
  rw [Ca_eq_sub hc (sq_lt_one_fst pu hc) htw, Cl_eq_sub hc sw hut, Ca_eq_sub hc st htw,
    Cl_eq_sub hc st hut]
  linarith

/-- M6 (detour): the a-leg from `(t, w)` down to `(t, t)` costs at most the detour through `(x, w)`,
`(x, x)` and the wall slide to `(t, t)`. -/
theorem detour_M6 {K t x w : ℝ} (hK : 1 < K) (ht : 0 ≤ t) (htx : t ≤ x) (hxw : x ≤ w)
    (pt : 0 < Vsq (cK K) t w) (px : 0 < Vsq (cK K) x w) :
    Ca (cK K) t t w ≤ Cl (cK K) w t x + Ca (cK K) x x w + CdK K t x := by
  have hc := cK_sq_lt hK
  have hc1 := cK_le_one (show 0 < K by linarith)
  have hpw : ∀ z ∈ Icc t x, 0 < Vsq (cK K) z w := fun z hz => Vsq_pos_between hz.1 hz.2 pt px
  have hzy : ∀ z ∈ Icc t x, ∀ y ∈ Icc z w, 0 < Vsq (cK K) z y := fun z hz y hy =>
    (hpw z hz).trans_le (Vsq_anti_snd hc1 (ht.trans hz.1) hy.1 hy.2)
  have hu0 : ∀ z ∈ Icc t x, z < u0K K := fun z hz =>
    lt_u0_of_Vsq_pos hK (ht.trans hz.1) (hz.2.trans hxw) (hpw z hz)
  have hderiv : ∀ z ∈ Icc t x, HasDerivAt
      (fun z => (Cleg (cK K) w z - Cleg (cK K) w t) + (Cleg (cK K) z w - Cleg (cK K) z z) +
        CdK K t z - (Cleg (cK K) t w - Cleg (cK K) t t))
      (((Dleg (cK K) z w + fV (cK K) z w) - (Dleg (cK K) z z + fV (cK K) z z)) +
        2 * fV (cK K) z z) z := fun z hz => by
    have hz0 : -u0K K < z := by linarith [u0K_pos hK, hz.1]
    have hd : 0 < Vsq (cK K) z z := Vsq_wall_diag_pos hK hz0 (hu0 z hz)
    have e1 := hasDerivAt_Cleg_snd (show 0 < Vsq (cK K) w z by rw [Vsq_comm]; exact hpw z hz)
    have e2 := hasDerivAt_Cleg_fst (hpw z hz) hc
    have e3 := hasDerivAt_Cleg_diag hd hc
    have e4 := hasDerivAt_CdK (t := t) hK hz0 (hu0 z hz)
    refine ((((e1.sub_const (Cleg (cK K) w t)).add (e2.sub e3)).add e4).sub_const
      (Cleg (cK K) t w - Cleg (cK K) t t)).congr_deriv ?_
    rw [diag_split hd hc, fV_comm (cK K) w z]
    unfold Dleg
    ring
  have hmono := monotoneOn_Icc_of_hasDerivAt hderiv fun z hz => by
    have hm := DpF_mono (x := z) (a := z) (b := w) hc (by linarith [hz.1]) (hzy z hz)
    have := hm ⟨le_rfl, hz.2.trans hxw⟩ ⟨hz.2.trans hxw, le_rfl⟩ (hz.2.trans hxw)
    simp only at this
    linarith [fV_nonneg (cK K) z z]
  have key := hmono ⟨le_rfl, htx⟩ ⟨htx, le_rfl⟩ htx
  simp only [CdK_self] at key
  have sw : w ^ 2 < 1 := sq_lt_one_snd px hc
  rw [Ca_eq_sub hc (sq_lt_one_fst pt hc) (htx.trans hxw), Cl_eq_sub hc sw htx,
    Ca_eq_sub hc (sq_lt_one_fst px hc) hxw]
  linarith

/-- Non-vacuity of M3 to M6: at `K = 4` (`c = 1/2`) the corners `(1/10, 1/5)`, `(1/10, 3/10)`,
`(1/5, 1/5)`, `(1/5, 3/10)` all have `V > 0`, so `rect_M3` applies with `u₁ = 1/10`, `u = w₂ = 1/5`,
`w = 3/10`, and `wall_M4`, `detour_M5`, `detour_M6` apply with `t, u, x ∈ {1/10, 1/5}`, `w = 3/10`. -/
theorem rect_instance :
    0 < Vsq (cK 4) (1 / 10) (1 / 5) ∧ 0 < Vsq (cK 4) (1 / 10) (3 / 10) ∧
      0 < Vsq (cK 4) (1 / 5) (1 / 5) ∧ 0 < Vsq (cK 4) (1 / 5) (3 / 10) := by
  unfold Vsq cK; norm_num

end PartialSearch
