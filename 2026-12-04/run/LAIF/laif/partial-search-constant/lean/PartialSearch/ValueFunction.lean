import Mathlib

/-!
# Partial search: the cost density of the continuum problem

With `c = (K - 2) / K`, `V² = 1 - c² - u² - w² + 2 c u w` and `f = 1 / V`, the time of a path of the
continuum problem is at least its cost `∫ f (|du| + |dw|)` divided by `2 √K`.

* Fact (i): `∂_w V² = 2 (c x - w) < 0` for `0 ≤ x ≤ w`, `w > 0` (`hasDerivAt_Vsq_snd`,
  `deriv_Vsq_snd_neg`), so `V²(x, ·)` decreases on `[x, ∞)` (`Vsq_strictAntiOn`), `f(x, ·)` increases
  there (`fV_mono_snd`) and so does `L(u, w) = ∫_0^u f(x, w) dx` in `w ≥ u` (`Lcost_mono`).
* The partial derivatives `f_u = (u - c y) / V³`, `f_y = (y - c u) / V³` and the identities
  `f_u - f_y = (1 + c)(u - y) / V³`, `f_u + f_y = (1 - c)(u + y) / V³` (`fV_partial_identities`).
* Every leg has the closed form `∫_a^b f(x, y) dy = C(x, b) - C(x, a)` with
  `C(x, y) = arcsin ((y - c x) / √((1 - c²)(1 - x²)))` (`integral_fV_snd`).
* Fact (ii) in integrated form (`Fcost_step`): the cost `F(u) = ∫_{w₁}^{w} f(u, y) dy + L(u, w₁)` of the
  strategy `G(w₁)` obeys `|F(u') - F(u)| ≤ ∫_u^{u'} f(x, w) dx` for `0 ≤ u ≤ u' ≤ w₁ ≤ w`, which is the
  axis step in `u` of the Bellman inequality.
* Fact (iii) in integrated form (`Ecost_step`): the cost `E(u) = ∫_u^w f(u, y) dy + 2 ∫_t^u f(y, y) dy +
  L(t, t)` of the strategy `H(t)` obeys `|E(u') - E(u)| ≤ ∫_u^{u'} f(x, w) dx` for `0 ≤ t ≤ u ≤ u' ≤ w`.
-/

open Real Set

namespace PartialSearch

/-- `V² = 1 - c² - u² - w² + 2 c u w`. -/
def Vsq (c u w : ℝ) : ℝ := 1 - c ^ 2 - u ^ 2 - w ^ 2 + 2 * c * u * w

/-- The cost density `f = 1 / V`. -/
noncomputable def fV (c u w : ℝ) : ℝ := (√(Vsq c u w))⁻¹

lemma Vsq_comm (c u w : ℝ) : Vsq c u w = Vsq c w u := by unfold Vsq; ring

lemma fV_comm (c u w : ℝ) : fV c u w = fV c w u := by rw [fV, fV, Vsq_comm]

lemma Vsq_eq (c x y : ℝ) : Vsq c x y = (1 - c ^ 2) * (1 - x ^ 2) - (y - c * x) ^ 2 := by
  unfold Vsq; ring

lemma fV_nonneg (c u w : ℝ) : 0 ≤ fV c u w := inv_nonneg.2 (sqrt_nonneg _)

lemma P_pos {c x y : ℝ} (h : 0 < Vsq c x y) : 0 < (1 - c ^ 2) * (1 - x ^ 2) := by
  rw [Vsq_eq] at h; nlinarith [sq_nonneg (y - c * x)]

lemma one_sub_sq_pos {c x y : ℝ} (h : 0 < Vsq c x y) (hc : c ^ 2 < 1) : 0 < 1 - x ^ 2 := by
  have := P_pos h
  by_contra hx; rw [not_lt] at hx
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℝ) ≤ 1 - c ^ 2) hx]

/-! ## Fact (i) -/

/-- `∂_w V² = 2 (c x - w)`. -/
theorem hasDerivAt_Vsq_snd (c x w : ℝ) : HasDerivAt (fun y => Vsq c x y) (2 * (c * x - w)) w := by
  have h := (((hasDerivAt_pow 2 w).const_sub (1 - c ^ 2 - x ^ 2))).add
    ((hasDerivAt_id' w).const_mul (2 * c * x))
  refine (h.congr_deriv (by norm_num; ring)).congr_of_eventuallyEq ?_
  exact Filter.Eventually.of_forall fun y => by simp only [Vsq, Pi.add_apply]

/-- `∂_u V² = 2 (c y - u)`. -/
theorem hasDerivAt_Vsq_fst (c u y : ℝ) : HasDerivAt (fun x => Vsq c x y) (2 * (c * y - u)) u := by
  rw [show (fun x => Vsq c x y) = fun x => Vsq c y x from funext fun x => Vsq_comm c x y]
  exact hasDerivAt_Vsq_snd c y u

/-- Fact (i): `∂_w V² < 0` for `0 ≤ x ≤ w`, `w > 0`, `0 ≤ c < 1`. -/
theorem deriv_Vsq_snd_neg {c x w : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hxw : x ≤ w) (hw : 0 < w) :
    2 * (c * x - w) < 0 := by
  nlinarith [mul_le_mul_of_nonneg_left hxw hc0, mul_lt_mul_of_pos_right hc1 hw]

/-- `V²(x, w) - V²(x, w') = (w' - w)(w' + w - 2 c x)`. -/
lemma Vsq_sub_snd (c x w w' : ℝ) : Vsq c x w - Vsq c x w' = (w' - w) * (w' + w - 2 * c * x) := by
  unfold Vsq; ring

/-- Fact (i), monotone form: `V²(x, ·)` is strictly decreasing on `[x, ∞)` for `0 ≤ x`, `c ≤ 1`. -/
theorem Vsq_strictAntiOn {c x : ℝ} (hc1 : c ≤ 1) (hx : 0 ≤ x) :
    StrictAntiOn (fun w => Vsq c x w) (Ici x) := by
  intro w hw w' _ hww
  simp only [mem_Ici] at hw
  have h := Vsq_sub_snd c x w w'
  have : 0 < w' + w - 2 * c * x := by nlinarith [mul_le_mul_of_nonneg_right hc1 hx]
  nlinarith [mul_pos (sub_pos.2 hww) this]

lemma Vsq_anti_snd {c x w w' : ℝ} (hc1 : c ≤ 1) (hx : 0 ≤ x) (hxw : x ≤ w)
    (hww : w ≤ w') : Vsq c x w' ≤ Vsq c x w :=
  (Vsq_strictAntiOn hc1 hx).antitoneOn hxw (hxw.trans hww) hww

/-- `f(x, ·)` is increasing on `[x, ∞)` where `V > 0`. -/
theorem fV_mono_snd {c x w w' : ℝ} (hc1 : c ≤ 1) (hx : 0 ≤ x) (hxw : x ≤ w)
    (hww : w ≤ w') (hpos : 0 < Vsq c x w') : fV c x w ≤ fV c x w' :=
  inv_anti₀ (sqrt_pos.2 hpos) (sqrt_le_sqrt (Vsq_anti_snd hc1 hx hxw hww))

/-- `V²` is a concave quadratic in its first variable: positive at both ends of an interval, positive
inside. -/
lemma Vsq_pos_between {c a b x w : ℝ} (hax : a ≤ x) (hxb : x ≤ b) (ha : 0 < Vsq c a w)
    (hb : 0 < Vsq c b w) : 0 < Vsq c x w := by
  have key : (b - a) * Vsq c x w = (b - x) * Vsq c a w + (x - a) * Vsq c b w +
      (b - a) * (x - a) * (b - x) := by unfold Vsq; ring
  rcases eq_or_lt_of_le hax with h | h
  · rwa [← h]
  · have hba : 0 < b - a := by linarith
    have : 0 < (b - a) * Vsq c x w := by
      rw [key]
      have := mul_pos (sub_pos.2 h) hb
      have := mul_nonneg (sub_nonneg.2 hxb) ha.le
      have := mul_nonneg (mul_nonneg hba.le (sub_nonneg.2 hax)) (sub_nonneg.2 hxb)
      linarith
    exact (pos_iff_pos_of_mul_pos this).mp hba

/-! ## Partial derivatives of `f` -/

/-- `f_u = (u - c y) / V³`. -/
theorem hasDerivAt_fV_fst {c u y : ℝ} (h : 0 < Vsq c u y) :
    HasDerivAt (fun x => fV c x y) ((u - c * y) / √(Vsq c u y) ^ 3) u := by
  have hS := sqrt_pos.2 h
  have hi := ((hasDerivAt_Vsq_fst c u y).sqrt h.ne').inv hS.ne'
  refine hi.congr_deriv ?_
  have hS' := hS.ne'
  field_simp; ring

/-- `f_y = (y - c u) / V³`. -/
theorem hasDerivAt_fV_snd {c u y : ℝ} (h : 0 < Vsq c u y) :
    HasDerivAt (fun z => fV c u z) ((y - c * u) / √(Vsq c u y) ^ 3) y := by
  rw [show (fun z => fV c u z) = fun z => fV c z u from funext fun z => fV_comm c u z]
  have := hasDerivAt_fV_fst (c := c) (u := y) (y := u) (by rwa [Vsq_comm])
  rwa [Vsq_comm] at this

/-- The pointwise identities `f_u - f_y = (1 + c)(u - y) / V³` and `f_u + f_y = (1 - c)(u + y) / V³`,
with `f_u`, `f_y` the partial derivatives of `f` where `V > 0`. -/
theorem fV_partial_identities {c u y : ℝ} (h : 0 < Vsq c u y) :
    ∃ fu fy : ℝ, HasDerivAt (fun x => fV c x y) fu u ∧ HasDerivAt (fun z => fV c u z) fy y ∧
      fu - fy = (1 + c) * (u - y) / √(Vsq c u y) ^ 3 ∧
      fu + fy = (1 - c) * (u + y) / √(Vsq c u y) ^ 3 :=
  ⟨_, _, hasDerivAt_fV_fst h, hasDerivAt_fV_snd h, by ring, by ring⟩

/-! ## Closed forms of the legs -/

/-- Primitive of a leg at fixed first variable: `C(x, y) = arcsin ((y - c x) / √((1 - c²)(1 - x²)))`. -/
noncomputable def Cleg (c x y : ℝ) : ℝ := arcsin ((y - c * x) / √((1 - c ^ 2) * (1 - x ^ 2)))

lemma one_sub_leg_sq {c x y : ℝ} (h : 0 < Vsq c x y) :
    1 - ((y - c * x) / √((1 - c ^ 2) * (1 - x ^ 2))) ^ 2 = Vsq c x y / ((1 - c ^ 2) * (1 - x ^ 2)) := by
  have hP := P_pos h
  have hP' := hP.ne'
  rw [div_pow, sq_sqrt hP.le, Vsq_eq, sub_div, div_self hP']

lemma leg_arg_ne {c x y : ℝ} (h : 0 < Vsq c x y) :
    (y - c * x) / √((1 - c ^ 2) * (1 - x ^ 2)) ≠ -1 ∧
      (y - c * x) / √((1 - c ^ 2) * (1 - x ^ 2)) ≠ 1 := by
  have h1 := one_sub_leg_sq h
  have : 0 < 1 - ((y - c * x) / √((1 - c ^ 2) * (1 - x ^ 2))) ^ 2 := by
    rw [h1]; exact div_pos h (P_pos h)
  constructor <;> intro he <;> rw [he] at this <;> norm_num at this

lemma sqrt_one_sub_leg_sq {c x y : ℝ} (h : 0 < Vsq c x y) :
    √(1 - ((y - c * x) / √((1 - c ^ 2) * (1 - x ^ 2))) ^ 2) =
      √(Vsq c x y) / √((1 - c ^ 2) * (1 - x ^ 2)) := by
  rw [one_sub_leg_sq h, sqrt_div h.le]

/-- `∂_y C(x, y) = f(x, y)`. -/
theorem hasDerivAt_Cleg_snd {c x y : ℝ} (h : 0 < Vsq c x y) :
    HasDerivAt (fun z => Cleg c x z) (fV c x y) y := by
  have hP := P_pos h
  have hA := sqrt_pos.2 hP
  have hz : HasDerivAt (fun z => (z - c * x) / √((1 - c ^ 2) * (1 - x ^ 2)))
      (1 / √((1 - c ^ 2) * (1 - x ^ 2))) y :=
    ((hasDerivAt_id' y).sub_const (c * x)).div_const _
  have := (hasDerivAt_arcsin (leg_arg_ne h).1 (leg_arg_ne h).2).comp y hz
  refine this.congr_deriv ?_
  rw [sqrt_one_sub_leg_sq h]
  have hS := sqrt_pos.2 h
  have hS' := hS.ne'
  have hA' := hA.ne'
  unfold fV
  field_simp

/-- `∂_x C(x, y) = (x y - c) / ((1 - x²) V)`. -/
theorem hasDerivAt_Cleg_fst {c x y : ℝ} (h : 0 < Vsq c x y) (hc : c ^ 2 < 1) :
    HasDerivAt (fun t => Cleg c t y) ((x * y - c) / ((1 - x ^ 2) * √(Vsq c x y))) x := by
  have hP := P_pos h
  have hx2 := one_sub_sq_pos h hc
  have hc2 : 0 < 1 - c ^ 2 := by linarith
  have hQ : HasDerivAt (fun t => (1 - c ^ 2) * (1 - t ^ 2)) (-(2 * x * (1 - c ^ 2))) x :=
    (((hasDerivAt_pow 2 x).const_sub 1).const_mul (1 - c ^ 2)).congr_deriv (by norm_num; ring)
  have hA : HasDerivAt (fun t => √((1 - c ^ 2) * (1 - t ^ 2)))
      (-(x * (1 - c ^ 2)) / √((1 - c ^ 2) * (1 - x ^ 2))) x :=
    (hQ.sqrt hP.ne').congr_deriv (by ring)
  have hN : HasDerivAt (fun t => y - c * t) (-c) x :=
    (((hasDerivAt_id' x).const_mul c).const_sub y).congr_deriv (by ring)
  have hz := hN.div hA (sqrt_pos.2 hP).ne'
  have := (hasDerivAt_arcsin (leg_arg_ne h).1 (leg_arg_ne h).2).comp x hz
  refine this.congr_deriv ?_
  rw [sqrt_one_sub_leg_sq h]
  have hAA : √((1 - c ^ 2) * (1 - x ^ 2)) * √((1 - c ^ 2) * (1 - x ^ 2)) =
      (1 - c ^ 2) * (1 - x ^ 2) := mul_self_sqrt hP.le
  have hS := sqrt_pos.2 h
  have hA0 := sqrt_pos.2 hP
  generalize √((1 - c ^ 2) * (1 - x ^ 2)) = A at hAA hA0 ⊢
  generalize √(Vsq c x y) = S at hS ⊢
  have hA1 := hA0.ne'
  have hS1 := hS.ne'
  have hx3 := hx2.ne'
  have hc3 := hc2.ne'
  calc 1 / (S / A) * ((-c * A - (y - c * x) * (-(x * (1 - c ^ 2)) / A)) / A ^ 2)
      = (-c * (A * A) + (y - c * x) * (x * (1 - c ^ 2))) / ((A * A) * S) := by
        field_simp; ring
    _ = (-c * ((1 - c ^ 2) * (1 - x ^ 2)) + (y - c * x) * (x * (1 - c ^ 2))) /
          (((1 - c ^ 2) * (1 - x ^ 2)) * S) := by rw [hAA]
    _ = (x * y - c) / ((1 - x ^ 2) * S) := by
        field_simp; ring

/-- Closed form of a leg at fixed first variable: `∫_a^b f(x, y) dy = C(x, b) - C(x, a)` when `V > 0`
on the leg. -/
theorem integral_fV_snd {c x a b : ℝ} (h : ∀ y ∈ uIcc a b, 0 < Vsq c x y) :
    ∫ y in a..b, fV c x y = Cleg c x b - Cleg c x a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy => hasDerivAt_Cleg_snd (h y hy))
    (ContinuousOn.intervalIntegrable fun y hy =>
      (hasDerivAt_fV_snd (h y hy)).continuousAt.continuousWithinAt)

/-- Closed form of a leg at fixed second variable, by the symmetry of `V`. -/
theorem integral_fV_fst {c w a b : ℝ} (h : ∀ x ∈ uIcc a b, 0 < Vsq c x w) :
    ∫ x in a..b, fV c x w = Cleg c w b - Cleg c w a := by
  rw [show (fun x => fV c x w) = fun x => fV c w x from funext fun x => fV_comm c x w]
  exact integral_fV_snd fun x hx => by rw [Vsq_comm]; exact h x hx

/-- `L(u, w) = ∫_0^u f(x, w) dx`, the cost of lowering `u` to `0` at fixed `w`. -/
noncomputable def Lcost (c u w : ℝ) : ℝ := ∫ x in (0 : ℝ)..u, fV c x w

/-- Fact (i), integrated: `L(u, ·)` is increasing in `w ≥ u` while `V > 0` on the leg. -/
theorem Lcost_mono {c u w w' : ℝ} (hc1 : c ≤ 1) (hu : 0 ≤ u) (huw : u ≤ w)
    (hww : w ≤ w') (hpos : ∀ x ∈ Icc 0 u, 0 < Vsq c x w') : Lcost c u w ≤ Lcost c u w' := by
  have hpos' : ∀ x ∈ Icc 0 u, 0 < Vsq c x w := fun x hx =>
    (hpos x hx).trans_le (Vsq_anti_snd hc1 hx.1 (hx.2.trans huw) hww)
  have cont : ∀ v, (∀ x ∈ Icc 0 u, 0 < Vsq c x v) → ContinuousOn (fun x => fV c x v) (uIcc 0 u) :=
    fun v hv x hx => (hasDerivAt_fV_fst (hv x (by rwa [uIcc_of_le hu] at hx))).continuousAt
      |>.continuousWithinAt
  exact intervalIntegral.integral_mono_on hu (cont w hpos').intervalIntegrable
    (cont w' hpos).intervalIntegrable fun x hx =>
      fV_mono_snd hc1 hx.1 (hx.2.trans huw) hww (hpos x hx)

/-! ## Fact (ii): the axis step in `u` for the strategy `G(w₁)` -/

/-- `D(x, y) = (x y - c) / ((1 - x²) V)`, the `x`-derivative of `C(x, y)`. -/
noncomputable def Dleg (c x y : ℝ) : ℝ := (x * y - c) / ((1 - x ^ 2) * √(Vsq c x y))

lemma hasDerivAt_sqrt_Vsq_snd {c x y : ℝ} (h : 0 < Vsq c x y) :
    HasDerivAt (fun z => √(Vsq c x z)) ((c * x - y) / √(Vsq c x y)) y :=
  ((hasDerivAt_Vsq_snd c x y).sqrt h.ne').congr_deriv (by field_simp)

/-- `∂_y D(x, y)`. -/
theorem hasDerivAt_Dleg_snd {c x y : ℝ} (h : 0 < Vsq c x y) (hc : c ^ 2 < 1) :
    HasDerivAt (fun z => Dleg c x z)
      ((x * Vsq c x y - (x * y - c) * (c * x - y)) / ((1 - x ^ 2) * √(Vsq c x y) ^ 3)) y := by
  have hx2 := one_sub_sq_pos h hc
  have hS := sqrt_pos.2 h
  have hnum : HasDerivAt (fun z => x * z - c) x y :=
    (((hasDerivAt_id' y).const_mul x).sub_const c).congr_deriv (by ring)
  have hden := (hasDerivAt_sqrt_Vsq_snd h).const_mul (1 - x ^ 2)
  have := hnum.div hden (mul_pos hx2 hS).ne'
  refine this.congr_deriv ?_
  have hSS : √(Vsq c x y) * √(Vsq c x y) = Vsq c x y := mul_self_sqrt h.le
  generalize √(Vsq c x y) = S at hS hSS ⊢
  rw [← hSS]
  have hS1 := hS.ne'
  have hx3 := hx2.ne'
  field_simp

/-- The combination `D - f` is decreasing in `y` on `[x, ∞)`: its derivative is `(1 + c)(x - y) / V³`. -/
lemma hasDerivAt_DmF {c x y : ℝ} (h : 0 < Vsq c x y) (hc : c ^ 2 < 1) :
    HasDerivAt (fun z => Dleg c x z - fV c x z) ((1 + c) * (x - y) / √(Vsq c x y) ^ 3) y := by
  have hx2 := one_sub_sq_pos h hc
  have hS := sqrt_pos.2 h
  refine ((hasDerivAt_Dleg_snd h hc).sub (hasDerivAt_fV_snd h)).congr_deriv ?_
  generalize √(Vsq c x y) = S at hS ⊢
  have hS1 := hS.ne'
  have hx3 := hx2.ne'
  unfold Vsq
  field_simp; ring

/-- The combination `D + f` is increasing in `y ≥ -x`: its derivative is `(1 - c)(x + y) / V³`. -/
lemma hasDerivAt_DpF {c x y : ℝ} (h : 0 < Vsq c x y) (hc : c ^ 2 < 1) :
    HasDerivAt (fun z => Dleg c x z + fV c x z) ((1 - c) * (x + y) / √(Vsq c x y) ^ 3) y := by
  have hx2 := one_sub_sq_pos h hc
  have hS := sqrt_pos.2 h
  refine ((hasDerivAt_Dleg_snd h hc).add (hasDerivAt_fV_snd h)).congr_deriv ?_
  generalize √(Vsq c x y) = S at hS ⊢
  have hS1 := hS.ne'
  have hx3 := hx2.ne'
  unfold Vsq
  field_simp; ring

lemma monotoneOn_Icc_of_hasDerivAt {g g' : ℝ → ℝ} {a b : ℝ}
    (h : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x) (h' : ∀ x ∈ Icc a b, 0 ≤ g' x) :
    MonotoneOn g (Icc a b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => h' x (interior_subset hx))

lemma antitoneOn_Icc_of_hasDerivAt {g g' : ℝ → ℝ} {a b : ℝ}
    (h : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x) (h' : ∀ x ∈ Icc a b, g' x ≤ 0) :
    AntitoneOn g (Icc a b) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => h' x (interior_subset hx))

/-- Cost of the strategy `G(w₁)` from `(u, w)`: lower `w` to `w₁`, then `u` to `0`:
`F(u) = ∫_{w₁}^{w} f(u, y) dy + ∫_0^u f(x, w₁) dx`. -/
noncomputable def Fcost (c w w1 u : ℝ) : ℝ := (∫ y in w1..w, fV c u y) + Lcost c u w1

/-- Fact (ii), integrated form of `|F_u| ≤ f(u, w)`: for `0 ≤ c < 1`, `0 ≤ u ≤ u' ≤ w₁ ≤ w` with
`V(0, w₁) > 0`, `V(u, w) > 0` and `V(u', w) > 0`,
`|F(u') - F(u)| ≤ ∫_u^{u'} f(x, w) dx`. -/
theorem Fcost_step {c u u' w1 w : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hu : 0 ≤ u) (huu : u ≤ u')
    (hu'w1 : u' ≤ w1) (hw1w : w1 ≤ w) (hV0 : 0 < Vsq c 0 w1) (hVu : 0 < Vsq c u w)
    (hVu' : 0 < Vsq c u' w) :
    |Fcost c w w1 u' - Fcost c w w1 u| ≤ ∫ x in u..u', fV c x w := by
  have hc2 : c ^ 2 < 1 := by nlinarith
  have hc1' : c ≤ 1 := hc1.le
  -- positivity of `V²` on the region swept by the legs
  have posw : ∀ x ∈ Icc u u', 0 < Vsq c x w := fun x hx => Vsq_pos_between hx.1 hx.2 hVu hVu'
  have posw1 : ∀ t ∈ Icc 0 u', 0 < Vsq c t w1 := fun t ht =>
    Vsq_pos_between ht.1 ht.2 hV0
      (hVu'.trans_le (Vsq_anti_snd hc1' (hu.trans huu) hu'w1 hw1w))
  have posxy : ∀ x ∈ Icc u u', ∀ y ∈ Icc w1 w, 0 < Vsq c x y := fun x hx y hy =>
    (posw x hx).trans_le (Vsq_anti_snd hc1' (hu.trans hx.1) (hx.2.trans (hu'w1.trans hy.1)) hy.2)
  -- closed forms
  have hF : ∀ x ∈ Icc u u', Fcost c w w1 x =
      Cleg c x w - Cleg c x w1 + (Cleg c w1 x - Cleg c w1 0) := by
    intro x hx
    unfold Fcost Lcost
    rw [integral_fV_snd (fun y hy => posxy x hx y (by rwa [uIcc_of_le hw1w] at hy)),
      integral_fV_fst (fun t ht => posw1 t (by
        rw [uIcc_of_le (hu.trans hx.1)] at ht; exact ⟨ht.1, ht.2.trans hx.2⟩))]
  have hI : ∫ x in u..u', fV c x w = Cleg c w u' - Cleg c w u :=
    integral_fV_fst fun x hx => posw x (by rwa [uIcc_of_le huu] at hx)
  -- derivative of the `u`-dependent part
  have hd : ∀ x ∈ Icc u u', ∀ σ : ℝ, HasDerivAt
      (fun t => Cleg c t w - Cleg c t w1 + Cleg c w1 t + σ * Cleg c w t)
      (Dleg c x w - Dleg c x w1 + fV c x w1 + σ * fV c x w) x := by
    intro x hx σ
    have h1 := hasDerivAt_Cleg_fst (posw x hx) hc2
    have h2 := hasDerivAt_Cleg_fst (posxy x hx w1 ⟨le_rfl, hw1w⟩) hc2
    have h3 := hasDerivAt_Cleg_snd (c := c) (x := w1) (y := x)
      (by rw [Vsq_comm]; exact posxy x hx w1 ⟨le_rfl, hw1w⟩)
    have h4 := hasDerivAt_Cleg_snd (c := c) (x := w) (y := x) (by rw [Vsq_comm]; exact posw x hx)
    rw [fV_comm c x w1, fV_comm c x w]
    exact ((h1.sub h2).add h3).add (h4.const_mul σ)
  -- `D - f` and `D + f` along the `w`-leg
  have hmF : ∀ x ∈ Icc u u', Dleg c x w - fV c x w ≤ Dleg c x w1 - fV c x w1 := by
    intro x hx
    refine antitoneOn_Icc_of_hasDerivAt (fun y hy => hasDerivAt_DmF (posxy x hx y hy) hc2)
      (fun y hy => ?_) ⟨le_rfl, hw1w⟩ ⟨hw1w, le_rfl⟩ hw1w
    have hS := sqrt_pos.2 (posxy x hx y hy)
    have : x ≤ y := hx.2.trans (hu'w1.trans hy.1)
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (by positivity)
  have hpF : ∀ x ∈ Icc u u', Dleg c x w1 + fV c x w1 ≤ Dleg c x w + fV c x w := by
    intro x hx
    refine monotoneOn_Icc_of_hasDerivAt (fun y hy => hasDerivAt_DpF (posxy x hx y hy) hc2)
      (fun y hy => ?_) ⟨le_rfl, hw1w⟩ ⟨hw1w, le_rfl⟩ hw1w
    have hS := sqrt_pos.2 (posxy x hx y hy)
    have : 0 ≤ x := hu.trans hx.1
    have : 0 ≤ y := (hu.trans (huu.trans hu'w1)).trans hy.1
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  have hanti : AntitoneOn (fun t => Cleg c t w - Cleg c t w1 + Cleg c w1 t + (-1) * Cleg c w t)
      (Icc u u') :=
    antitoneOn_Icc_of_hasDerivAt (fun x hx => hd x hx (-1)) fun x hx => by
      have := hmF x hx; linarith
  have hmono : MonotoneOn (fun t => Cleg c t w - Cleg c t w1 + Cleg c w1 t + 1 * Cleg c w t)
      (Icc u u') :=
    monotoneOn_Icc_of_hasDerivAt (fun x hx => hd x hx 1) fun x hx => by
      have := hpF x hx; have := fV_nonneg c x w1; linarith
  have hu_mem : u ∈ Icc u u' := ⟨le_rfl, huu⟩
  have hu'_mem : u' ∈ Icc u u' := ⟨huu, le_rfl⟩
  have e1 := hanti hu_mem hu'_mem huu
  have e2 := hmono hu_mem hu'_mem huu
  simp only at e1 e2
  rw [hF u' hu'_mem, hF u hu_mem, hI, abs_sub_le_iff]
  constructor <;> linarith

/-- Non-vacuity: `c = 1 / 2` (`K = 4`), `u = 0`, `u' = 1/10`, `w₁ = 1/5`, `w = 3/10` satisfies all
hypotheses of `Fcost_step`. -/
theorem Fcost_step_instance :
    ∃ c u u' w1 w : ℝ, 0 ≤ c ∧ c < 1 ∧ 0 ≤ u ∧ u < u' ∧ u' ≤ w1 ∧ w1 ≤ w ∧ 0 < Vsq c 0 w1 ∧
      0 < Vsq c u w ∧ 0 < Vsq c u' w :=
  ⟨1 / 2, 0, 1 / 10, 1 / 5, 3 / 10, by unfold Vsq; norm_num⟩

/-- Content: `f ≥ 1` wherever `0 < V² ≤ 1`, so the right side of `Fcost_step` is at least `u' - u`
there and the step bound compares two positive quantities. -/
theorem fV_ge_one {c x w : ℝ} (h : 0 < Vsq c x w) (h1 : Vsq c x w ≤ 1) : 1 ≤ fV c x w := by
  unfold fV
  rw [one_le_inv₀ (sqrt_pos.2 h)]
  calc √(Vsq c x w) ≤ √1 := sqrt_le_sqrt h1
    _ = 1 := sqrt_one

/-! ## Fact (iii): the axis step in `u` for the strategy `H(t)` -/

/-- `V²` on the diagonal decreases in `y ≥ 0`. -/
lemma Vsq_diag_anti {c y y' : ℝ} (hc1 : c ≤ 1) (hy : 0 ≤ y) (hyy : y ≤ y') :
    Vsq c y' y' ≤ Vsq c y y := by
  have : Vsq c y y - Vsq c y' y' = 2 * (1 - c) * ((y' - y) * (y' + y)) := by unfold Vsq; ring
  have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.2 hc1))
    (mul_nonneg (sub_nonneg.2 hyy) (by linarith : 0 ≤ y' + y))
  linarith

/-- `d/dx C(x, x) = (1 - c) / ((1 - x²) V(x, x))`. -/
theorem hasDerivAt_Cleg_diag {c x : ℝ} (h : 0 < Vsq c x x) (hc : c ^ 2 < 1) :
    HasDerivAt (fun t => Cleg c t t) ((1 - c) / ((1 - x ^ 2) * √(Vsq c x x))) x := by
  have hP := P_pos h
  have hx2 := one_sub_sq_pos h hc
  have hc2 : 0 < 1 - c ^ 2 := by linarith
  have hQ : HasDerivAt (fun t => (1 - c ^ 2) * (1 - t ^ 2)) (-(2 * x * (1 - c ^ 2))) x :=
    (((hasDerivAt_pow 2 x).const_sub 1).const_mul (1 - c ^ 2)).congr_deriv (by norm_num; ring)
  have hA : HasDerivAt (fun t => √((1 - c ^ 2) * (1 - t ^ 2)))
      (-(x * (1 - c ^ 2)) / √((1 - c ^ 2) * (1 - x ^ 2))) x :=
    (hQ.sqrt hP.ne').congr_deriv (by ring)
  have hN : HasDerivAt (fun t => t - c * t) (1 - c) x :=
    ((hasDerivAt_id' x).sub ((hasDerivAt_id' x).const_mul c)).congr_deriv (by ring)
  have hz := hN.div hA (sqrt_pos.2 hP).ne'
  have := (hasDerivAt_arcsin (leg_arg_ne h).1 (leg_arg_ne h).2).comp x hz
  refine this.congr_deriv ?_
  rw [sqrt_one_sub_leg_sq h]
  have hAA : √((1 - c ^ 2) * (1 - x ^ 2)) * √((1 - c ^ 2) * (1 - x ^ 2)) =
      (1 - c ^ 2) * (1 - x ^ 2) := mul_self_sqrt hP.le
  have hS := sqrt_pos.2 h
  have hA0 := sqrt_pos.2 hP
  generalize √((1 - c ^ 2) * (1 - x ^ 2)) = A at hAA hA0 ⊢
  generalize √(Vsq c x x) = S at hS ⊢
  have hA1 := hA0.ne'
  have hS1 := hS.ne'
  have hx3 := hx2.ne'
  have hc3 := hc2.ne'
  calc 1 / (S / A) * (((1 - c) * A - (x - c * x) * (-(x * (1 - c ^ 2)) / A)) / A ^ 2)
      = ((1 - c) * (A * A) + (x - c * x) * (x * (1 - c ^ 2))) / ((A * A) * S) := by
        field_simp; ring
    _ = ((1 - c) * ((1 - c ^ 2) * (1 - x ^ 2)) + (x - c * x) * (x * (1 - c ^ 2))) /
          (((1 - c ^ 2) * (1 - x ^ 2)) * S) := by rw [hAA]
    _ = (1 - c) / ((1 - x ^ 2) * S) := by
        field_simp; ring

lemma diag_split {c x : ℝ} (h : 0 < Vsq c x x) (hc : c ^ 2 < 1) :
    (1 - c) / ((1 - x ^ 2) * √(Vsq c x x)) = Dleg c x x + fV c x x := by
  have hx2 := (one_sub_sq_pos h hc).ne'
  have hS := (sqrt_pos.2 h).ne'
  unfold Dleg fV
  field_simp; ring

lemma continuousAt_fV_diag {c y : ℝ} (h : 0 < Vsq c y y) : ContinuousAt (fun z => fV c z z) y :=
  ((continuous_sqrt.comp (show Continuous fun z => Vsq c z z by unfold Vsq; fun_prop)).continuousAt).inv₀
    (sqrt_pos.2 h).ne'

/-- Fundamental theorem of calculus for the diagonal leg. -/
lemma hasDerivAt_diag_integral {c t x : ℝ} (h : ∀ y ∈ uIcc t x, 0 < Vsq c y y) :
    HasDerivAt (fun s => ∫ y in t..s, fV c y y) (fV c x x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (ContinuousOn.intervalIntegrable fun y hy => (continuousAt_fV_diag (h y hy)).continuousWithinAt)
    (ContinuousAt.stronglyMeasurableAtFilter
      (isOpen_lt continuous_const (show Continuous fun z => Vsq c z z by unfold Vsq; fun_prop))
      (fun y hy => continuousAt_fV_diag hy) x (h x right_mem_uIcc))
    (continuousAt_fV_diag (h x right_mem_uIcc))

/-- Cost of the strategy `H(t)` from `(u, w)`: lower `w` to `u`, follow the wall `u = w` down to
`(t, t)`, then lower `u` to `0`: `E(u) = ∫_u^w f(u, y) dy + 2 ∫_t^u f(y, y) dy + L(t, t)`. -/
noncomputable def Ecost (c w t u : ℝ) : ℝ :=
  (∫ y in u..w, fV c u y) + 2 * (∫ y in t..u, fV c y y) + Lcost c t t

/-- Fact (iii), integrated form of `|E_u| ≤ f(u, w)`: for `0 ≤ c < 1`, `0 ≤ t ≤ u ≤ u' ≤ w` with
`V(u, w) > 0` and `V(u', w) > 0`, `|E(u') - E(u)| ≤ ∫_u^{u'} f(x, w) dx`. -/
theorem Ecost_step {c t u u' w : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (ht : 0 ≤ t) (htu : t ≤ u)
    (huu : u ≤ u') (hu'w : u' ≤ w) (hVu : 0 < Vsq c u w) (hVu' : 0 < Vsq c u' w) :
    |Ecost c w t u' - Ecost c w t u| ≤ ∫ x in u..u', fV c x w := by
  have hc2 : c ^ 2 < 1 := by nlinarith
  have hc1' : c ≤ 1 := hc1.le
  have hu : 0 ≤ u := ht.trans htu
  have posw : ∀ x ∈ Icc u u', 0 < Vsq c x w := fun x hx => Vsq_pos_between hx.1 hx.2 hVu hVu'
  have posxy : ∀ x ∈ Icc u u', ∀ y ∈ Icc x w, 0 < Vsq c x y := fun x hx y hy =>
    (posw x hx).trans_le (Vsq_anti_snd hc1' (hu.trans hx.1) hy.1 hy.2)
  have posd : ∀ y ∈ Icc 0 u', 0 < Vsq c y y := fun y hy =>
    ((posxy u' ⟨huu, le_rfl⟩ u' ⟨le_rfl, hu'w⟩)).trans_le (Vsq_diag_anti hc1' hy.1 hy.2)
  have posd' : ∀ x ∈ Icc u u', ∀ y ∈ uIcc t x, 0 < Vsq c y y := fun x hx y hy => by
    rw [uIcc_of_le (htu.trans hx.1)] at hy
    exact posd y ⟨ht.trans hy.1, hy.2.trans hx.2⟩
  have hE : ∀ x ∈ Icc u u', Ecost c w t x =
      Cleg c x w - Cleg c x x + 2 * (∫ y in t..x, fV c y y) + Lcost c t t := by
    intro x hx
    unfold Ecost
    rw [integral_fV_snd (fun y hy => posxy x hx y (by rwa [uIcc_of_le (hx.2.trans hu'w)] at hy))]
  have hI : ∫ x in u..u', fV c x w = Cleg c w u' - Cleg c w u :=
    integral_fV_fst fun x hx => posw x (by rwa [uIcc_of_le huu] at hx)
  have hd : ∀ x ∈ Icc u u', ∀ σ : ℝ, HasDerivAt
      (fun s => Cleg c s w - Cleg c s s + 2 * (∫ y in t..s, fV c y y) + σ * Cleg c w s)
      (Dleg c x w - (Dleg c x x + fV c x x) + 2 * fV c x x + σ * fV c x w) x := by
    intro x hx σ
    have hdx : 0 < Vsq c x x := posxy x hx x ⟨le_rfl, hx.2.trans hu'w⟩
    have h1 := hasDerivAt_Cleg_fst (posw x hx) hc2
    have h2 := hasDerivAt_Cleg_diag hdx hc2
    have h3 := (hasDerivAt_diag_integral (posd' x hx)).const_mul 2
    have h4 := hasDerivAt_Cleg_snd (c := c) (x := w) (y := x) (by rw [Vsq_comm]; exact posw x hx)
    rw [← diag_split hdx hc2, fV_comm c x w]
    exact ((h1.sub h2).add h3).add (h4.const_mul σ)
  have hmF : ∀ x ∈ Icc u u', Dleg c x w - fV c x w ≤ Dleg c x x - fV c x x := by
    intro x hx
    have hxw : x ≤ w := hx.2.trans hu'w
    refine antitoneOn_Icc_of_hasDerivAt (fun y hy => hasDerivAt_DmF (posxy x hx y hy) hc2)
      (fun y hy => ?_) ⟨le_rfl, hxw⟩ ⟨hxw, le_rfl⟩ hxw
    have hS := sqrt_pos.2 (posxy x hx y hy)
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hy.1])) (by positivity)
  have hpF : ∀ x ∈ Icc u u', Dleg c x x + fV c x x ≤ Dleg c x w + fV c x w := by
    intro x hx
    have hxw : x ≤ w := hx.2.trans hu'w
    refine monotoneOn_Icc_of_hasDerivAt (fun y hy => hasDerivAt_DpF (posxy x hx y hy) hc2)
      (fun y hy => ?_) ⟨le_rfl, hxw⟩ ⟨hxw, le_rfl⟩ hxw
    have hS := sqrt_pos.2 (posxy x hx y hy)
    have : 0 ≤ x := hu.trans hx.1
    have : 0 ≤ y := this.trans hy.1
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  have hanti : AntitoneOn
      (fun s => Cleg c s w - Cleg c s s + 2 * (∫ y in t..s, fV c y y) + (-1) * Cleg c w s)
      (Icc u u') :=
    antitoneOn_Icc_of_hasDerivAt (fun x hx => hd x hx (-1)) fun x hx => by
      have := hmF x hx; linarith
  have hmono : MonotoneOn
      (fun s => Cleg c s w - Cleg c s s + 2 * (∫ y in t..s, fV c y y) + 1 * Cleg c w s)
      (Icc u u') :=
    monotoneOn_Icc_of_hasDerivAt (fun x hx => hd x hx 1) fun x hx => by
      have := hpF x hx; have := fV_nonneg c x x; linarith
  have hu_mem : u ∈ Icc u u' := ⟨le_rfl, huu⟩
  have hu'_mem : u' ∈ Icc u u' := ⟨huu, le_rfl⟩
  have e1 := hanti hu_mem hu'_mem huu
  have e2 := hmono hu_mem hu'_mem huu
  simp only at e1 e2
  rw [hE u' hu'_mem, hE u hu_mem, hI, abs_sub_le_iff]
  constructor <;> linarith

/-- Non-vacuity: `c = 1 / 2` (`K = 4`), `t = 0`, `u = 1/10`, `u' = 1/5`, `w = 3/10` satisfies all
hypotheses of `Ecost_step`. -/
theorem Ecost_step_instance :
    ∃ c t u u' w : ℝ, 0 ≤ c ∧ c < 1 ∧ 0 ≤ t ∧ t ≤ u ∧ u < u' ∧ u' ≤ w ∧ 0 < Vsq c u w ∧
      0 < Vsq c u' w :=
  ⟨1 / 2, 0, 1 / 10, 1 / 5, 3 / 10, by unfold Vsq; norm_num⟩

end PartialSearch
