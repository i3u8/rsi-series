import PartialSearch.ValueFunction
import PartialSearch.GrkIdentity

/-!
# Partial search: the value of the wall family at the start

With `c = (K - 2) / K` and the start `u₀ = √((K - 1) / K)` on the wall `u = w`, the strategy `H(t)` from
`(u₀, u₀)` slides along the wall down to `(t, t)` and then lowers `u` to `0`. Its cost has the closed form
`Φ(t) = √K (π / 2 - arcsin (t / u₀)) + C(t, t) - C(t, 0)` (`wallCl`), with `C = Cleg`.

* `integral_diag_wall`: `∫_t^{u₀} f(y, y) dy = (√K / 2)(π / 2 - arcsin (t / u₀))`, and `wallCost_eq`: `Φ`
  is the cost `Ecost` of `H(t)` from `(u₀, u₀)`.
* `wallCl_theta`: with `t = u₀ sin θ`, `Φ = √K π / 2 - J(θ)`, `J(θ) = √K θ - arcsin σ - arcsin (k σ)`,
  `σ = sin θ / √(1 + (K - 1) cos² θ)`, `k = (K - 2) / 2`.
* `hasDerivAt_wallCl`, `wallDer_nonpos`, `wallDer_nonneg`: `Φ'` has the sign of `K² t² - (3K - 4)`.
* `wall_min`: for `K > 2` the minimum of `Φ` over `0 ≤ t ≤ min(u₀, m)` is attained at
  `t* = √(3K - 4) / K = u₀ sin θ*`, `tan θ* = √(3K - 4) / (K - 2)`; equivalently `J ≤ J(θ*)` (`Jw_le`).
* `wall_value`: `Φ(t*) = √K π / 2 - √K θ* + arccos ((K - 2) / (2 (K - 1)))` by the GRK identity, and
  `wall_value_tau`: `Φ(t*) / (2 √K) = π / 4 - c* / √K` with `c* = η - α`, `η = √K θ* / 2`,
  `cos 2α = (K - 2) / (2 (K - 1))`.
-/

open Real Set

namespace PartialSearch

/-- `c = (K - 2) / K`. -/
noncomputable def cK (K : ℝ) : ℝ := (K - 2) / K

/-- The start on the wall, `u₀ = √((K - 1) / K)`. -/
noncomputable def u0K (K : ℝ) : ℝ := √((K - 1) / K)

/-- The optimal switch point `t* = √(3K - 4) / K`. -/
noncomputable def tStar (K : ℝ) : ℝ := √(3 * K - 4) / K

/-- `θ* = arctan (√(3K - 4) / (K - 2))`. -/
noncomputable def thetaStar (K : ℝ) : ℝ := arctan (√(3 * K - 4) / (K - 2))

/-- `σ(θ) = sin θ / √(1 + (K - 1) cos² θ)`. -/
noncomputable def sigmaJ (K θ : ℝ) : ℝ := sin θ / √(1 + (K - 1) * cos θ ^ 2)

/-- `J(θ) = √K θ - arcsin σ - arcsin (k σ)`, `k = (K - 2) / 2`. -/
noncomputable def Jw (K θ : ℝ) : ℝ :=
  √K * θ - arcsin (sigmaJ K θ) - arcsin ((K - 2) / 2 * sigmaJ K θ)

/-- `c* = η - α` with `η = √K θ* / 2` and `2α = arccos ((K - 2) / (2 (K - 1)))`. -/
noncomputable def cStar (K : ℝ) : ℝ :=
  √K * thetaStar K / 2 - arccos ((K - 2) / (2 * (K - 1))) / 2

/-- Closed-form cost of the wall strategy `H(t)` from `(u₀, u₀)`. -/
noncomputable def wallCl (K t : ℝ) : ℝ :=
  √K * (π / 2 - arcsin (t / u0K K)) + (Cleg (cK K) t t - Cleg (cK K) t 0)

/-- `Φ'(t) = (c - (K / 2) V(t, t) V(t, 0)) / ((1 - t²) V(t, 0))`. -/
noncomputable def wallDer (K t : ℝ) : ℝ :=
  ((K - 2) / K - K / 2 * √(Vsq (cK K) t t) * √(Vsq (cK K) t 0)) /
    ((1 - t ^ 2) * √(Vsq (cK K) t 0))

lemma u0K_sq {K : ℝ} (hK : 1 < K) : u0K K ^ 2 = (K - 1) / K :=
  sq_sqrt (div_nonneg (by linarith) (by linarith))

lemma u0K_pos {K : ℝ} (hK : 1 < K) : 0 < u0K K :=
  sqrt_pos.2 (div_pos (by linarith) (by linarith))

lemma u0K_lt_one {K : ℝ} (hK : 1 < K) : u0K K < 1 := by
  have h := u0K_sq hK
  have h0 := u0K_pos hK
  have : (K - 1) / K < 1 := (div_lt_one (by linarith)).2 (by linarith)
  nlinarith

lemma cK_sq_lt {K : ℝ} (hK : 1 < K) : cK K ^ 2 < 1 := by
  rw [cK, div_pow, div_lt_one (by positivity)]
  nlinarith

lemma Vsq_wall_diag {K : ℝ} (hK : 0 < K) (y : ℝ) :
    Vsq (cK K) y y = 4 / K * ((K - 1) / K - y ^ 2) := by
  unfold Vsq cK; field_simp; ring

lemma Vsq_wall_zero (K t : ℝ) : Vsq (cK K) t 0 = 1 - cK K ^ 2 - t ^ 2 := by
  unfold Vsq; ring

lemma Vsq_wall_diag_pos {K y : ℝ} (hK : 1 < K) (h0 : -u0K K < y) (h1 : y < u0K K) :
    0 < Vsq (cK K) y y := by
  rw [Vsq_wall_diag (by linarith), ← u0K_sq hK]
  have hu := u0K_pos hK
  have : 0 < (u0K K + y) * (u0K K - y) := mul_pos (by linarith) (by linarith)
  exact mul_pos (div_pos (by norm_num) (by linarith)) (by nlinarith)

/-- The primitive of the diagonal leg: `d/dy ((√K / 2) arcsin (y / u₀)) = f(y, y)` on `(-u₀, u₀)`. -/
theorem hasDerivAt_wall_prim {K y : ℝ} (hK : 1 < K) (h0 : -u0K K < y) (h1 : y < u0K K) :
    HasDerivAt (fun y => √K / 2 * arcsin (y / u0K K)) (fV (cK K) y y) y := by
  have hu := u0K_pos hK
  have hu2 := u0K_sq hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hlt : (y / u0K K) ^ 2 < 1 := by
    rw [div_pow, div_lt_one (by positivity)]; nlinarith
  have hm1 : y / u0K K ≠ -1 := by intro h; rw [h] at hlt; norm_num at hlt
  have hp1 : y / u0K K ≠ 1 := by intro h; rw [h] at hlt; norm_num at hlt
  have hq : 0 < 1 - (y / u0K K) ^ 2 := by linarith
  have e : HasDerivAt (fun y => √K / 2 * arcsin (y / u0K K))
      (√K / 2 * (1 / √(1 - (y / u0K K) ^ 2) * (1 / u0K K))) y :=
    ((hasDerivAt_arcsin hm1 hp1).comp y ((hasDerivAt_id' y).div_const (u0K K))).const_mul (√K / 2)
  refine e.congr_deriv ?_
  rw [fV, Vsq_wall_diag hK0]
  generalize u0K K = u at hu hu2 hq ⊢
  have hs : √(4 / K * ((K - 1) / K - y ^ 2)) = 2 / √K * u * √(1 - (y / u) ^ 2) := by
    rw [← sqrt_sq (show 0 ≤ 2 / √K * u * √(1 - (y / u) ^ 2) by positivity)]
    congr 1
    rw [mul_pow, mul_pow, div_pow (2 : ℝ) (√K), sq_sqrt hK0.le, sq_sqrt hq.le, ← hu2]
    field_simp
    ring
  rw [hs]
  have : 0 < √K := sqrt_pos.2 hK0
  have : 0 < √(1 - (y / u) ^ 2) := sqrt_pos.2 hq
  field_simp

/-- The diagonal leg in closed form: `∫_t^{u₀} f(y, y) dy = (√K / 2)(π / 2 - arcsin (t / u₀))`; the
integrand is unbounded at `u₀`, where `V = 0`. -/
theorem integral_diag_wall {K t : ℝ} (hK : 1 < K) (ht : 0 ≤ t) (htu : t ≤ u0K K) :
    ∫ y in t..u0K K, fV (cK K) y y = √K / 2 * (π / 2 - arcsin (t / u0K K)) := by
  have hu := u0K_pos hK
  have hcont : ContinuousOn (fun y => √K / 2 * arcsin (y / u0K K)) (Icc t (u0K K)) :=
    (continuous_const.mul (continuous_arcsin.comp (continuous_id.div_const _))).continuousOn
  have hder : ∀ y ∈ Ioo t (u0K K),
      HasDerivAt (fun y => √K / 2 * arcsin (y / u0K K)) (fV (cK K) y y) y :=
    fun y hy => hasDerivAt_wall_prim hK (by linarith [hy.1]) hy.2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htu hcont hder
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le htu).2
      (intervalIntegral.integrableOn_deriv_of_nonneg hcont hder fun y _ => fV_nonneg _ _ _))]
  rw [div_self hu.ne', arcsin_one]
  ring

/-- `Φ` is the cost `Ecost` of the strategy `H(t)` from `(u₀, u₀)`. -/
theorem wallCost_eq {K t : ℝ} (hK : 1 < K) (ht : 0 ≤ t) (htu : t < u0K K)
    (hV : 0 < Vsq (cK K) t 0) : Ecost (cK K) (u0K K) t (u0K K) = wallCl K t := by
  have hVd := Vsq_wall_diag_pos hK (by linarith [u0K_pos hK]) htu
  have hpos : ∀ x ∈ uIcc 0 t, 0 < Vsq (cK K) x t := fun x hx => by
    rw [uIcc_of_le ht] at hx
    exact Vsq_pos_between hx.1 hx.2 (by rw [Vsq_comm]; exact hV) hVd
  unfold Ecost Lcost
  rw [intervalIntegral.integral_same, integral_diag_wall hK ht htu.le, integral_fV_fst hpos, wallCl]
  ring

/-- `Φ` as arcsines: `Φ(t) = √K (π / 2 - arcsin (t / u₀)) + arcsin ((1 - c) t / D) + arcsin (c t / D)`,
`D = √((1 - c²)(1 - t²))`. -/
theorem wallCl_eq_arcsin (K t : ℝ) :
    wallCl K t = √K * (π / 2 - arcsin (t / u0K K)) +
      arcsin ((1 - cK K) * t / √((1 - cK K ^ 2) * (1 - t ^ 2))) +
      arcsin (cK K * t / √((1 - cK K ^ 2) * (1 - t ^ 2))) := by
  unfold wallCl Cleg
  rw [show t - cK K * t = (1 - cK K) * t by ring, show (0 : ℝ) - cK K * t = -(cK K * t) by ring,
    neg_div, arcsin_neg]
  ring

/-- In the angle `θ` of the switch point `t = u₀ sin θ`: `Φ = √K π / 2 - J(θ)`. -/
theorem wallCl_theta {K θ : ℝ} (hK : 1 < K) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ π / 2) :
    wallCl K (u0K K * sin θ) = √K * π / 2 - Jw K θ := by
  have hu := u0K_pos hK
  have hu2 := u0K_sq hK
  have hK0 : 0 < K := by linarith
  have hQ : 0 < 1 + (K - 1) * cos θ ^ 2 := by
    have := sq_nonneg (cos θ); nlinarith
  have hD : √((1 - cK K ^ 2) * (1 - (u0K K * sin θ) ^ 2)) =
      2 / K * u0K K * √(1 + (K - 1) * cos θ ^ 2) := by
    rw [← sqrt_sq (show 0 ≤ 2 / K * u0K K * √(1 + (K - 1) * cos θ ^ 2) by positivity)]
    congr 1
    simp only [mul_pow, sq_sqrt hQ.le, hu2, sin_sq, cK]
    field_simp
    ring
  have harc : arcsin (u0K K * sin θ / u0K K) = θ := by
    rw [mul_div_cancel_left₀ _ hu.ne', arcsin_sin (by linarith [pi_pos]) hθ1]
  have hsQ := sqrt_pos.2 hQ
  have e1 : (1 - cK K) * (u0K K * sin θ) / (2 / K * u0K K * √(1 + (K - 1) * cos θ ^ 2)) =
      sin θ / √(1 + (K - 1) * cos θ ^ 2) := by
    rw [cK]; field_simp; ring
  have e2 : cK K * (u0K K * sin θ) / (2 / K * u0K K * √(1 + (K - 1) * cos θ ^ 2)) =
      (K - 2) / 2 * (sin θ / √(1 + (K - 1) * cos θ ^ 2)) := by
    rw [cK]; field_simp
  rw [wallCl_eq_arcsin, harc, hD, e1, e2, Jw, sigmaJ]
  ring

/-- The derivative of `Φ` on `(-u₀, u₀)` where `V(t, 0) > 0`. -/
theorem hasDerivAt_wallCl {K t : ℝ} (hK : 1 < K) (h0 : -u0K K < t) (h1 : t < u0K K)
    (hV0 : 0 < Vsq (cK K) t 0) : HasDerivAt (wallCl K) (wallDer K t) t := by
  have hc := cK_sq_lt hK
  have hK0 : 0 < K := by linarith
  have hVd := Vsq_wall_diag_pos hK h0 h1
  have hq : 0 < 1 - t ^ 2 := one_sub_sq_pos hVd hc
  have e1 := hasDerivAt_wall_prim hK h0 h1
  have e2 := hasDerivAt_Cleg_diag hVd hc
  have e3 := hasDerivAt_Cleg_fst hV0 hc
  have hfun : wallCl K = fun x => √K * π / 2 - 2 * (√K / 2 * arcsin (x / u0K K)) +
      (Cleg (cK K) x x - Cleg (cK K) x 0) := by
    funext x; unfold wallCl; ring
  rw [hfun]
  refine (((e1.const_mul 2).const_sub (√K * π / 2)).add (e2.sub e3)).congr_deriv ?_
  rw [fV, wallDer]
  have haa : √(Vsq (cK K) t t) * √(Vsq (cK K) t t) = 4 / K * ((K - 1) / K - t ^ 2) := by
    rw [mul_self_sqrt hVd.le, Vsq_wall_diag hK0]
  have ha := sqrt_pos.2 hVd
  have hb := sqrt_pos.2 hV0
  generalize √(Vsq (cK K) t t) = a at ha haa ⊢
  generalize √(Vsq (cK K) t 0) = b at hb ⊢
  rw [cK]
  have ha' := ha.ne'
  have hb' := hb.ne'
  have hq' := hq.ne'
  have hK' := hK0.ne'
  have hd : -(2 * a⁻¹) + ((1 - (K - 2) / K) / ((1 - t ^ 2) * a) -
      (t * 0 - (K - 2) / K) / ((1 - t ^ 2) * b)) -
      ((K - 2) / K - K / 2 * a * b) / ((1 - t ^ 2) * b) =
      K / 2 / ((1 - t ^ 2) * a) * (a * a - 4 / K * ((K - 1) / K - t ^ 2)) := by
    field_simp; ring
  rw [haa, sub_self] at hd
  simp only [mul_zero] at hd ⊢
  exact sub_eq_zero.1 hd

/-- `(K / 2)² V(t, t)² V(t, 0)² - c² = (3K - 4 - K² t²)(1 - t²) / K`. -/
lemma wall_sq {K : ℝ} (hK : 0 < K) (t : ℝ) :
    K ^ 2 / 4 * (Vsq (cK K) t t * Vsq (cK K) t 0) - ((K - 2) / K) ^ 2 =
      (3 * K - 4 - K ^ 2 * t ^ 2) * (1 - t ^ 2) / K := by
  unfold Vsq cK; field_simp; ring

lemma wallDer_aux {K t : ℝ} (hK : 2 < K) (h0 : 0 ≤ t) (h1 : t < u0K K)
    (hV0 : 0 < Vsq (cK K) t 0) :
    0 < 1 - t ^ 2 ∧ 0 < √(Vsq (cK K) t 0) ∧ 0 ≤ K / 2 * √(Vsq (cK K) t t) * √(Vsq (cK K) t 0) ∧
      (K / 2 * √(Vsq (cK K) t t) * √(Vsq (cK K) t 0)) ^ 2 - ((K - 2) / K) ^ 2 =
        (3 * K - 4 - K ^ 2 * t ^ 2) * (1 - t ^ 2) / K := by
  have hK1 : 1 < K := by linarith
  have hK0 : 0 < K := by linarith
  have hVd := Vsq_wall_diag_pos hK1 (by linarith [u0K_pos hK1]) h1
  refine ⟨one_sub_sq_pos hVd (cK_sq_lt hK1), sqrt_pos.2 hV0,
    mul_nonneg (mul_nonneg (div_nonneg hK0.le (by norm_num)) (sqrt_nonneg _)) (sqrt_nonneg _), ?_⟩
  rw [mul_pow, mul_pow, sq_sqrt hVd.le, sq_sqrt hV0.le, ← wall_sq hK0 t]
  ring

/-- `Φ' ≤ 0` for `K² t² ≤ 3K - 4`. -/
theorem wallDer_nonpos {K t : ℝ} (hK : 2 < K) (h0 : 0 ≤ t) (h1 : t < u0K K)
    (hV0 : 0 < Vsq (cK K) t 0) (hz : K ^ 2 * t ^ 2 ≤ 3 * K - 4) : wallDer K t ≤ 0 := by
  obtain ⟨hq, hb, hm, hsq⟩ := wallDer_aux hK h0 h1 hV0
  have hK0 : 0 < K := by linarith
  have hnn : 0 ≤ (3 * K - 4 - K ^ 2 * t ^ 2) * (1 - t ^ 2) / K :=
    div_nonneg (mul_nonneg (by linarith) hq.le) hK0.le
  have hc0 : 0 ≤ (K - 2) / K := div_nonneg (by linarith) hK0.le
  have : (K - 2) / K ≤ K / 2 * √(Vsq (cK K) t t) * √(Vsq (cK K) t 0) := by nlinarith
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_pos hq hb).le

/-- `Φ' ≥ 0` for `K² t² ≥ 3K - 4`. -/
theorem wallDer_nonneg {K t : ℝ} (hK : 2 < K) (h0 : 0 ≤ t) (h1 : t < u0K K)
    (hV0 : 0 < Vsq (cK K) t 0) (hz : 3 * K - 4 ≤ K ^ 2 * t ^ 2) : 0 ≤ wallDer K t := by
  obtain ⟨hq, hb, hm, hsq⟩ := wallDer_aux hK h0 h1 hV0
  have hK0 : 0 < K := by linarith
  have hnp : (3 * K - 4 - K ^ 2 * t ^ 2) * (1 - t ^ 2) / K ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hq.le) hK0.le
  have hc0 : 0 ≤ (K - 2) / K := div_nonneg (by linarith) hK0.le
  have : K / 2 * √(Vsq (cK K) t t) * √(Vsq (cK K) t 0) ≤ (K - 2) / K := by nlinarith
  exact div_nonneg (by linarith) (mul_pos hq hb).le

lemma continuousAt_wallCl {K t : ℝ} (hK : 1 < K) (ht : t ^ 2 < 1) : ContinuousAt (wallCl K) t := by
  have hc := cK_sq_lt hK
  have hD : √((1 - cK K ^ 2) * (1 - t ^ 2)) ≠ 0 :=
    (sqrt_pos.2 (mul_pos (by linarith) (by linarith))).ne'
  have hcont : Continuous fun s : ℝ => √((1 - cK K ^ 2) * (1 - s ^ 2)) :=
    continuous_sqrt.comp (by fun_prop)
  have hA : Continuous fun s : ℝ => √K * (π / 2 - arcsin (s / u0K K)) :=
    continuous_const.mul (continuous_const.sub (continuous_arcsin.comp (continuous_id.div_const _)))
  have hB : ContinuousAt (fun s : ℝ => Cleg (cK K) s s) t :=
    continuous_arcsin.continuousAt.comp
      ((by fun_prop : Continuous fun s : ℝ => s - cK K * s).continuousAt.div hcont.continuousAt hD)
  have hC : ContinuousAt (fun s : ℝ => Cleg (cK K) s 0) t :=
    continuous_arcsin.continuousAt.comp
      ((by fun_prop : Continuous fun s : ℝ => (0 : ℝ) - cK K * s).continuousAt.div
        hcont.continuousAt hD)
  exact hA.continuousAt.add (hB.sub hC)

lemma tStar_sq {K : ℝ} (hK : 2 < K) : tStar K ^ 2 = (3 * K - 4) / K ^ 2 := by
  rw [tStar, div_pow, sq_sqrt (by linarith)]

lemma tStar_pos {K : ℝ} (hK : 2 < K) : 0 < tStar K :=
  div_pos (sqrt_pos.2 (by linarith)) (by linarith)

lemma tStar_lt_u0 {K : ℝ} (hK : 2 < K) : tStar K < u0K K := by
  have hK1 : 1 < K := by linarith
  have h1 : tStar K ^ 2 < u0K K ^ 2 := by
    rw [tStar_sq hK, u0K_sq hK1]
    have : (K - 1) / K - (3 * K - 4) / K ^ 2 = (K - 2) ^ 2 / K ^ 2 := by
      field_simp; ring
    have : 0 < (K - 2) ^ 2 / K ^ 2 := div_pos (pow_pos (by linarith) 2) (by positivity)
    linarith
  nlinarith [tStar_pos hK, u0K_pos hK1]

lemma tStar_V0 {K : ℝ} (hK : 2 < K) : Vsq (cK K) (tStar K) 0 = 1 / K := by
  rw [Vsq_wall_zero, tStar_sq hK, cK]
  have : K ≠ 0 := by linarith
  field_simp; ring

lemma thetaStar_mem {K : ℝ} (hK : 2 < K) :
    0 < thetaStar K ∧ thetaStar K < π / 2 ∧ tan (thetaStar K) = √(3 * K - 4) / (K - 2) :=
  ⟨arctan_pos.2 (div_pos (sqrt_pos.2 (by linarith)) (by linarith)), arctan_lt_pi_div_two _,
    tan_arctan _⟩

/-- `t* = u₀ sin θ*`. -/
theorem tStar_eq {K : ℝ} (hK : 2 < K) : u0K K * sin (thetaStar K) = tStar K := by
  obtain ⟨h0, h1, htan⟩ := thetaStar_mem hK
  have hc := cos_sq_of_tan hK h0 h1 htan
  have hs : 0 < sin (thetaStar K) := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hK1 : 1 < K := by linarith
  have hsq : (u0K K * sin (thetaStar K)) ^ 2 = tStar K ^ 2 := by
    rw [mul_pow, u0K_sq hK1, sin_sq, hc, tStar_sq hK]
    have : K ≠ 0 := by linarith
    have : K - 1 ≠ 0 := by linarith
    field_simp; ring
  calc u0K K * sin (thetaStar K) = √((u0K K * sin (thetaStar K)) ^ 2) :=
        (sqrt_sq (mul_pos (u0K_pos hK1) hs).le).symm
    _ = √(tStar K ^ 2) := by rw [hsq]
    _ = tStar K := sqrt_sq (tStar_pos hK).le

/-- The explicit value at the optimum: `Φ(t*) = √K π / 2 - √K θ* + arccos ((K - 2) / (2 (K - 1)))`. -/
theorem wall_value {K : ℝ} (hK : 2 < K) :
    wallCl K (tStar K) = √K * π / 2 - √K * thetaStar K + arccos ((K - 2) / (2 * (K - 1))) := by
  obtain ⟨h0, h1, htan⟩ := thetaStar_mem hK
  rw [← tStar_eq hK, wallCl_theta (by linarith) h0.le h1.le, Jw, sigmaJ]
  have := grk_identity_arccos hK h0 h1 htan
  linarith

/-- `Φ(t*) / (2 √K) = τ* = π / 4 - c* / √K`. -/
theorem wall_value_tau {K : ℝ} (hK : 2 < K) :
    wallCl K (tStar K) / (2 * √K) = π / 4 - cStar K / √K := by
  have : 0 < √K := sqrt_pos.2 (by linarith)
  rw [wall_value hK, cStar]
  field_simp
  ring

/-- `t*` minimizes `Φ` over the switch points `0 ≤ t ≤ u₀` with `t² ≤ 1 - c²`. -/
theorem wall_min {K t : ℝ} (hK : 2 < K) (ht : 0 ≤ t) (htu : t ≤ u0K K)
    (htm : t ^ 2 ≤ 1 - cK K ^ 2) : wallCl K (tStar K) ≤ wallCl K t := by
  have hK1 : 1 < K := by linarith
  have hK0 : 0 < K := by linarith
  have hu := u0K_pos hK1
  have hu1 := u0K_lt_one hK1
  have hs := tStar_pos hK
  have hsu := tStar_lt_u0 hK
  have hs2 := tStar_sq hK
  have hsV : tStar K ^ 2 < 1 - cK K ^ 2 := by
    have h := tStar_V0 hK
    rw [Vsq_wall_zero] at h
    have : 0 < 1 / K := by positivity
    linarith
  have hKs : K ^ 2 * tStar K ^ 2 = 3 * K - 4 := by rw [hs2]; field_simp
  have hcont : ∀ a b, 0 ≤ a → b ≤ u0K K → ContinuousOn (wallCl K) (Icc a b) :=
    fun a b ha hb s hs' => (continuousAt_wallCl hK1 (by nlinarith [hs'.1, hs'.2])).continuousWithinAt
  have hder : ∀ s, 0 < s → s < u0K K → s ^ 2 < 1 - cK K ^ 2 →
      HasDerivAt (wallCl K) (wallDer K s) s :=
    fun s h0 h1 h2 => hasDerivAt_wallCl hK1 (by linarith) h1 (by rw [Vsq_wall_zero]; linarith)
  rcases le_total t (tStar K) with h | h
  · have hA : AntitoneOn (wallCl K) (Icc t (tStar K)) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := wallDer K) (convex_Icc _ _)
        (hcont _ _ ht hsu.le) (fun s hs' => ?_) (fun s hs' => ?_)
      · rw [interior_Icc] at hs' ⊢
        exact (hder s (by linarith [hs'.1]) (by linarith [hs'.2])
          (by nlinarith [hs'.1, hs'.2])).hasDerivWithinAt
      · rw [interior_Icc] at hs'
        have hss : s ^ 2 ≤ tStar K ^ 2 := pow_le_pow_left₀ (by linarith [hs'.1]) hs'.2.le 2
        exact wallDer_nonpos hK (by linarith [hs'.1]) (by linarith [hs'.2])
          (by rw [Vsq_wall_zero]; nlinarith [hs'.1, hs'.2])
          (by nlinarith [mul_le_mul_of_nonneg_left hss (sq_nonneg K)])
    exact hA ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
  · have hM : MonotoneOn (wallCl K) (Icc (tStar K) t) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := wallDer K) (convex_Icc _ _)
        (hcont _ _ hs.le htu) (fun s hs' => ?_) (fun s hs' => ?_)
      · rw [interior_Icc] at hs' ⊢
        exact (hder s (by linarith [hs'.1]) (by linarith [hs'.2])
          (by nlinarith [hs'.1, hs'.2])).hasDerivWithinAt
      · rw [interior_Icc] at hs'
        have hss : tStar K ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hs.le hs'.1.le 2
        exact wallDer_nonneg hK (by linarith [hs'.1]) (by linarith [hs'.2])
          (by rw [Vsq_wall_zero]; nlinarith [hs'.1, hs'.2])
          (by nlinarith [mul_le_mul_of_nonneg_left hss (sq_nonneg K)])
    exact hM ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h

/-- `J` attains its maximum over the admissible angles at `θ*`. -/
theorem Jw_le {K θ : ℝ} (hK : 2 < K) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ π / 2)
    (hm : (u0K K * sin θ) ^ 2 ≤ 1 - cK K ^ 2) : Jw K θ ≤ Jw K (thetaStar K) := by
  have hK1 : 1 < K := by linarith
  have hu := u0K_pos hK1
  obtain ⟨h0, h1, _⟩ := thetaStar_mem hK
  have := wall_min hK (mul_nonneg hu.le (sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [pi_pos])))
    (mul_le_of_le_one_right hu.le (sin_le_one θ)) hm
  rw [← tStar_eq hK, wallCl_theta hK1 h0.le h1.le, wallCl_theta hK1 hθ0 hθ1] at this
  linarith

/-- Every switch point costs at least `2 √K τ*`: `π / 4 - c* / √K ≤ Φ(t) / (2 √K)`. -/
theorem wall_tau_le {K t : ℝ} (hK : 2 < K) (ht : 0 ≤ t) (htu : t ≤ u0K K)
    (htm : t ^ 2 ≤ 1 - cK K ^ 2) : π / 4 - cStar K / √K ≤ wallCl K t / (2 * √K) := by
  rw [← wall_value_tau hK]
  exact div_le_div_of_nonneg_right (wall_min hK ht htu htm) (by positivity)

/-- Non-vacuity: for every `K > 2`, both `0` and `t*` are admissible switch points, so `wall_min` and
`wall_tau_le` apply to them. -/
theorem wall_dom_instance {K : ℝ} (hK : 2 < K) :
    (0 ≤ tStar K ∧ tStar K ≤ u0K K ∧ tStar K ^ 2 ≤ 1 - cK K ^ 2) ∧
      ((0 : ℝ) ≤ 0 ∧ 0 ≤ u0K K ∧ (0 : ℝ) ^ 2 ≤ 1 - cK K ^ 2) := by
  have h := tStar_V0 hK
  rw [Vsq_wall_zero] at h
  have : 0 < 1 / K := div_pos one_pos (by linarith)
  have := cK_sq_lt (show 1 < K by linarith)
  exact ⟨⟨(tStar_pos hK).le, (tStar_lt_u0 hK).le, by linarith⟩,
    ⟨le_rfl, (u0K_pos (by linarith)).le, by nlinarith⟩⟩

/-- Content: the minimum is strict against the start of the wall at `K = 4`: `t* = 1 / √2` lies strictly
inside `(0, u₀)`, `u₀ = √3 / 2`, so `wall_min` compares distinct switch points. -/
theorem wall_min_content : 0 < tStar 4 ∧ tStar 4 < u0K 4 :=
  ⟨tStar_pos (by norm_num), tStar_lt_u0 (by norm_num)⟩

end PartialSearch
