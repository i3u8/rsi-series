import PartialSearch.AngleBound

/-!
# Partial search: Lemma C, the speed bound of the continuum problem

With `r = √(1 - p² - (K - 1) s²)` the function `g(p, s, r)` of Lemma A becomes
`G(p, s) = (p + (K - 1) s) / √N + √(1 - K / N) √(1 - p² - (K - 1) s²)` (`Gc`).

* `Gc_concaveOn`: `G` is concave on the convex set `p² + (K - 1) s² ≤ 1` (`Sdom`).
* `gq_le_rho`: `g ≤ e √(1 - r²) + r ≤ √(ρ² - p² - (K - 1) s²)` with `e = √(K / N)` (that is
  `e = b^{-1/2}` for `N = K b`) and `ρ² = 1 + e + e²`.
* `segment_speed`: the discrete form of the reduction. If `√h ≤ G` at both ends of a step and both
  coordinates move by at most `2 √(h / N)`, then on every point of the segment between the two ends
  `√N |Δp|` and `√N |Δs|` are at most `2 √(ρ² - p² - (K - 1) s²)`; with `τ = t / √N` this is the
  speed limit of the continuum problem for the piecewise linear interpolation.
* `sqrt_rescale`: dividing `p` and `s` by `ρ` turns the speed limit with `ρ²` into the one with `1`.
* `arccos_inv_le`: `arccos (1 / ρ) ≤ √(ρ² - 1)`, the last step of Theorem 2.
-/

open Real

namespace PartialSearch

/-- `q(p, s) = p² + (K - 1) s²`. -/
def qf (K : ℝ) (z : ℝ × ℝ) : ℝ := z.1 ^ 2 + (K - 1) * z.2 ^ 2

/-- The domain `p² + (K - 1) s² ≤ 1`. -/
def Sdom (K : ℝ) : Set (ℝ × ℝ) := {z | qf K z ≤ 1}

/-- `G(p, s) = (p + (K - 1) s) / √N + β √(1 - p² - (K - 1) s²)`. -/
noncomputable def Gc (K N β : ℝ) (z : ℝ × ℝ) : ℝ :=
  (z.1 + (K - 1) * z.2) / √N + β * √(1 - qf K z)

lemma qf_comb (K a b : ℝ) (x y : ℝ × ℝ) :
    qf K (a • x + b • y) = (a * x.1 + b * y.1) ^ 2 + (K - 1) * (a * x.2 + b * y.2) ^ 2 := by
  simp [qf]

/-- `G` is `g` with `r = √(1 - p² - (K - 1) s²)`. -/
theorem Gc_eq_gq (K N p s : ℝ) :
    Gc K N √(1 - K / N) (p, s) = gq K N p s √(1 - p ^ 2 - (K - 1) * s ^ 2) := by
  simp only [Gc, gq, qf, sub_add_eq_sub_sub]

lemma convex_Sdom {K : ℝ} (hK : 1 ≤ K) : Convex ℝ (Sdom K) := by
  intro x hx y hy a b ha hb hab
  have hx' : qf K x ≤ 1 := hx
  have hy' : qf K y ≤ 1 := hy
  show qf K (a • x + b • y) ≤ 1
  rw [qf_comb]
  simp only [qf] at hx' hy'
  have key : a * (x.1 ^ 2 + (K - 1) * x.2 ^ 2) + b * (y.1 ^ 2 + (K - 1) * y.2 ^ 2) -
      ((a * x.1 + b * y.1) ^ 2 + (K - 1) * (a * x.2 + b * y.2) ^ 2) =
      a * b * ((x.1 - y.1) ^ 2 + (K - 1) * (x.2 - y.2) ^ 2) := by
    linear_combination (-(a * (x.1 ^ 2 + (K - 1) * x.2 ^ 2) + b * (y.1 ^ 2 + (K - 1) * y.2 ^ 2))) * hab
  have h0 : 0 ≤ a * b * ((x.1 - y.1) ^ 2 + (K - 1) * (x.2 - y.2) ^ 2) :=
    mul_nonneg (mul_nonneg ha hb)
      (add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _)))
  nlinarith

/-- The square-root part of `G` is concave: Minkowski for the unit vectors `(p, √(K-1) s, r)`. -/
lemma sqrt_part_concave {K : ℝ} (hK : 1 ≤ K) {x y : ℝ × ℝ} (hx : qf K x ≤ 1) (hy : qf K y ≤ 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * √(1 - qf K x) + b * √(1 - qf K y) ≤ √(1 - qf K (a • x + b • y)) := by
  set A := √(1 - qf K x)
  set C := √(1 - qf K y)
  have hA : A ^ 2 = 1 - qf K x := sq_sqrt (by linarith)
  have hC : C ^ 2 = 1 - qf K y := sq_sqrt (by linarith)
  apply le_sqrt_of_sq_le
  rw [qf_comb]
  simp only [qf] at hA hC
  have key : 1 - ((a * x.1 + b * y.1) ^ 2 + (K - 1) * (a * x.2 + b * y.2) ^ 2) - (a * A + b * C) ^ 2
      = a * b * ((A - C) ^ 2 + (x.1 - y.1) ^ 2 + (K - 1) * (x.2 - y.2) ^ 2) := by
    linear_combination (-a * (a + b)) * hA + (-b * (a + b)) * hC + (-(1 + a + b)) * hab
  have h0 : 0 ≤ a * b * ((A - C) ^ 2 + (x.1 - y.1) ^ 2 + (K - 1) * (x.2 - y.2) ^ 2) :=
    mul_nonneg (mul_nonneg ha hb) (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg (by linarith) (sq_nonneg _)))
  linarith

/-- Lemma C, concavity: `G` is concave on `p² + (K - 1) s² ≤ 1` for every `β ≥ 0`. -/
theorem Gc_concaveOn {K N β : ℝ} (hK : 1 ≤ K) (hβ : 0 ≤ β) : ConcaveOn ℝ (Sdom K) (Gc K N β) := by
  refine ⟨convex_Sdom hK, fun x hx y hy a b ha hb hab => ?_⟩
  have h := mul_le_mul_of_nonneg_left (sqrt_part_concave hK hx hy ha hb hab) hβ
  simp only [Gc, smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
  have hlin : a * ((x.1 + (K - 1) * x.2) / √N) + b * ((y.1 + (K - 1) * y.2) / √N) =
      (a * x.1 + b * y.1 + (K - 1) * (a * x.2 + b * y.2)) / √N := by ring
  nlinarith [hlin, h]

/-- Non-vacuity of `Gc_concaveOn`: the domain contains `(1, 0)` and `(0, 0)`. -/
theorem Sdom_mem (K : ℝ) : ((1 : ℝ), (0 : ℝ)) ∈ Sdom K ∧ ((0 : ℝ), (0 : ℝ)) ∈ Sdom K := by
  constructor <;> simp [Sdom, qf]

/-- Lemma C, bound: `g ≤ √(ρ² - p² - (K - 1) s²)` with `ρ² = 1 + e + e²`, `e = √(K / N)`. -/
theorem gq_le_rho {K N p s r : ℝ} (hK : 1 ≤ K) (hKN : K ≤ N) (hr : 0 ≤ r)
    (hnorm : p ^ 2 + (K - 1) * s ^ 2 + r ^ 2 = 1) :
    gq K N p s r ≤ √(1 + √(K / N) + K / N - p ^ 2 - (K - 1) * s ^ 2) := by
  have hN : 0 < N := by linarith
  have hKN0 : 0 ≤ K / N := by positivity
  set e := √(K / N) with he
  have he0 : 0 ≤ e := sqrt_nonneg _
  have he2 : e ^ 2 = K / N := sq_sqrt hKN0
  set q := p ^ 2 + (K - 1) * s ^ 2 with hq
  have hq0 : 0 ≤ q := add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
  have hq1 : q ≤ 1 := by nlinarith [sq_nonneg r]
  set A := √q
  have hA0 : 0 ≤ A := sqrt_nonneg _
  have hA2 : A ^ 2 = q := sq_sqrt hq0
  have hcs : (p + (K - 1) * s) ^ 2 ≤ K * q := by
    rw [hq]; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ K - 1) (sq_nonneg (p - s))]
  have hlin : p + (K - 1) * s ≤ √K * A := by
    rw [← sqrt_mul (by linarith : (0 : ℝ) ≤ K)]
    exact (le_abs_self _).trans (abs_le_sqrt hcs)
  have heN : e * √N = √K := by
    rw [he, ← sqrt_mul hKN0, div_mul_cancel₀ _ hN.ne']
  have h1 : (p + (K - 1) * s) / √N ≤ e * A := by
    rw [div_le_iff₀ (sqrt_pos.2 hN)]
    calc p + (K - 1) * s ≤ √K * A := hlin
      _ = e * A * √N := by rw [← heN]; ring
  have h2 : √(1 - K / N) * r ≤ r := by
    have : √(1 - K / N) ≤ 1 := (sqrt_le_sqrt (by linarith : 1 - K / N ≤ 1)).trans_eq sqrt_one
    exact mul_le_of_le_one_left hr this
  have hg : gq K N p s r ≤ e * A + r := by unfold gq; linarith
  refine hg.trans (le_sqrt_of_sq_le ?_)
  have hr2 : r ^ 2 = 1 - q := by linarith
  nlinarith [mul_nonneg he0 (sq_nonneg (A - r)), mul_le_of_le_one_right (sq_nonneg e) hq1]

/-- Non-vacuity of `gq_le_rho`: the start `p = 1`, `s = r = 0` satisfies the hypotheses. -/
theorem gq_le_rho_instance {K N : ℝ} (hK : 1 ≤ K) (hKN : K ≤ N) :
    gq K N 1 0 0 ≤ √(1 + √(K / N) + K / N - 1 ^ 2 - (K - 1) * 0 ^ 2) :=
  gq_le_rho hK hKN le_rfl (by ring)

/-- Lemma C, discrete reduction. Suppose `√h ≤ G` at both ends `(p, s)` and `(p', s')` of a query
step, both in the domain, and `|p' - p|, |s' - s| ≤ 2 √(h / N)` (Lemma A). Then at every point
`(p_λ, s_λ)` of the segment between them, `√N |p' - p|` and `√N |s' - s|` are at most
`2 √(ρ² - p_λ² - (K - 1) s_λ²)` with `ρ² = 1 + √(K / N) + K / N`. -/
theorem segment_speed {K N p s p' s' h l : ℝ} (hK : 1 ≤ K) (hKN : K ≤ N)
    (hq : p ^ 2 + (K - 1) * s ^ 2 ≤ 1) (hq' : p' ^ 2 + (K - 1) * s' ^ 2 ≤ 1)
    (hg : √h ≤ Gc K N √(1 - K / N) (p, s)) (hg' : √h ≤ Gc K N √(1 - K / N) (p', s'))
    (hp : |p' - p| ≤ 2 * √(h / N)) (hs : |s' - s| ≤ 2 * √(h / N)) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    √N * |p' - p| ≤
        2 * √(1 + √(K / N) + K / N - ((1 - l) * p + l * p') ^ 2 -
          (K - 1) * ((1 - l) * s + l * s') ^ 2) ∧
      √N * |s' - s| ≤
        2 * √(1 + √(K / N) + K / N - ((1 - l) * p + l * p') ^ 2 -
          (K - 1) * ((1 - l) * s + l * s') ^ 2) := by
  have hN : 0 < N := by linarith
  have hsN : 0 < √N := sqrt_pos.2 hN
  set z : ℝ × ℝ := (1 - l) • (p, s) + l • (p', s') with hz
  have hconc := Gc_concaveOn (N := N) hK (sqrt_nonneg (1 - K / N))
  have hz1 : z ∈ Sdom K := hconc.1 (show qf K (p, s) ≤ 1 from hq) (show qf K (p', s') ≤ 1 from hq')
    (by linarith) hl0 (by ring)
  have hGz : √h ≤ Gc K N √(1 - K / N) z := by
    have := hconc.2 (show qf K (p, s) ≤ 1 from hq) (show qf K (p', s') ≤ 1 from hq')
      (by linarith : 0 ≤ 1 - l) hl0 (by ring)
    rw [← hz] at this
    simp only [smul_eq_mul] at this
    nlinarith [mul_le_mul_of_nonneg_left hg (by linarith : (0 : ℝ) ≤ 1 - l),
      mul_le_mul_of_nonneg_left hg' hl0]
  have hzq : qf K z ≤ 1 := hz1
  have hz1' : z.1 = (1 - l) * p + l * p' := by simp [hz]
  have hz2' : z.2 = (1 - l) * s + l * s' := by simp [hz]
  have hbound : Gc K N √(1 - K / N) z ≤
      √(1 + √(K / N) + K / N - ((1 - l) * p + l * p') ^ 2 -
        (K - 1) * ((1 - l) * s + l * s') ^ 2) := by
    have e1 : Gc K N √(1 - K / N) z = Gc K N √(1 - K / N) (z.1, z.2) := rfl
    rw [e1, Gc_eq_gq, ← hz1', ← hz2']
    refine gq_le_rho hK hKN (sqrt_nonneg _) ?_
    rw [sq_sqrt (by simp only [qf] at hzq; linarith)]
    ring
  have hsN' := hsN.ne'
  have hstep : ∀ {x : ℝ}, x ≤ 2 * √(h / N) → √N * x ≤ 2 * √h := fun {x} hx => by
    rw [sqrt_div' h hN.le] at hx
    calc √N * x ≤ √N * (2 * (√h / √N)) := mul_le_mul_of_nonneg_left hx hsN.le
      _ = 2 * √h := by field_simp
  exact ⟨(hstep hp).trans (by linarith), (hstep hs).trans (by linarith)⟩

/-- Non-vacuity of `segment_speed`: a step that stays at `(1, 0)` with `h = 0`. -/
theorem segment_speed_instance {K N : ℝ} (hK : 1 ≤ K) (hKN : K ≤ N) :
    (1 : ℝ) ^ 2 + (K - 1) * 0 ^ 2 ≤ 1 ∧ √0 ≤ Gc K N √(1 - K / N) (1, 0) ∧
      |(1 : ℝ) - 1| ≤ 2 * √(0 / N) := by
  have e : Gc K N √(1 - K / N) (1, 0) = 1 / √N := by simp [Gc, qf]
  refine ⟨by norm_num, by rw [sqrt_zero, e]; positivity, by simp⟩

/-- Rescaling by `ρ`: `√(ρ² - q(p, s)) = ρ √(1 - q(p / ρ, s / ρ))`. -/
theorem sqrt_rescale {K ρ p s : ℝ} (hρ : 0 < ρ) :
    √(ρ ^ 2 - p ^ 2 - (K - 1) * s ^ 2) = ρ * √(1 - (p / ρ) ^ 2 - (K - 1) * (s / ρ) ^ 2) := by
  have e : ρ ^ 2 - p ^ 2 - (K - 1) * s ^ 2 = ρ ^ 2 * (1 - (p / ρ) ^ 2 - (K - 1) * (s / ρ) ^ 2) := by
    field_simp
  rw [e, sqrt_mul (sq_nonneg _), sqrt_sq hρ.le]

/-- `arccos (1 / ρ) ≤ √(ρ² - 1)` for `ρ ≥ 1`. -/
theorem arccos_inv_le {ρ : ℝ} (hρ : 1 ≤ ρ) : arccos (1 / ρ) ≤ √(ρ ^ 2 - 1) := by
  have hρ0 : 0 < ρ := by linarith
  have h1 := le_tan (arccos_nonneg _) (arccos_lt_pi_div_two.2 (by positivity : (0 : ℝ) < 1 / ρ))
  rw [tan_arccos] at h1
  have e : ρ ^ 2 - 1 = ρ ^ 2 * (1 - (1 / ρ) ^ 2) := by field_simp
  rw [e, sqrt_mul (sq_nonneg _), sqrt_sq hρ0.le]
  calc _ ≤ _ := h1
    _ = ρ * √(1 - (1 / ρ) ^ 2) := by rw [div_div_eq_mul_div, div_one, mul_comm]

/-- Content of `arccos_inv_le`: at `ρ = 2` it reads `π / 3 ≤ √3`. -/
theorem arccos_inv_le_two : π / 3 ≤ √3 := by
  have h := arccos_inv_le (ρ := 2) (by norm_num)
  rw [← cos_pi_div_three, arccos_cos (by positivity) (by linarith [pi_pos])] at h
  norm_num at h
  exact h

end PartialSearch
