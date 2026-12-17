import Mathlib

/-!
# Scalar core of the over-parameterization threshold for variational eigensolvers

The convergence proof tracks the ground-state overlap `h` of gradient flow. Write `a = L - λ₁` for the
energy above the ground energy, `g` for the spectral gap and `κ g = λ_d - λ₁`. The steps below are the
deterministic inequalities of the proof.

* `dev_le`: if the relative distortion `η` is at most `√(h/(4κ))` and `a ≥ g(1 - h)`, then
  `η · 2√(κ g a h (1 - h)) ≤ a h`, so the deviation term cannot cancel half of the gradient-flow drift.
* `rel_chain`: the distortion budget `δ + 4√2 √(1+δ) x + 8x² ≤ τ` for `δ ≤ τ/2`, `x ≤ τ/16`.
* `block_const`: the block partial-sum constant `(√(1+δ) + 2√2 x)(√(1+δ) + 2x)(1 + 1/m) ≤ 2`.
* `path_pointwise`, `path_endpoint`: the two steps of the path-length bound.
* `logistic_ode`: `h' ≥ g h (1 - h)` with `0 < h < 1` gives `1 - h(t) ≤ e^{-g t}/h(0)`.
* `K_requirement`: the choice of the number of blocks makes the rotation budget strict.
* `overlap_tail`: `1 - (1 - c/d)^(d-1) ≤ c`.
-/

namespace VqeThreshold

open Real

/-- The deviation is dominated by the drift once the distortion is below `√(h/(4κ))`. -/
theorem dev_le {κ g a h η : ℝ} (hκ : 0 < κ) (hg : 0 < g) (ha : g * (1 - h) ≤ a)
    (hh0 : 0 < h) (hh1 : h ≤ 1) (hη0 : 0 ≤ η) (hη : η ≤ √(h / (4 * κ))) :
    η * (2 * √(κ * g * a * h * (1 - h))) ≤ a * h := by
  have ha0 : 0 ≤ a := le_trans (mul_nonneg hg.le (by linarith)) ha
  have hX : 0 ≤ κ * g * a * h * (1 - h) := by
    have := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hκ.le hg.le) ha0) hh0.le) (sub_nonneg.2 hh1)
    simpa [mul_assoc] using this
  have hη2 : η ^ 2 ≤ h / (4 * κ) := by
    have h1 : η ^ 2 ≤ (√(h / (4 * κ))) ^ 2 := pow_le_pow_left₀ hη0 hη 2
    rwa [sq_sqrt (div_nonneg hh0.le (by positivity))] at h1
  have key : (η * (2 * √(κ * g * a * h * (1 - h)))) ^ 2 ≤ (a * h) ^ 2 := by
    have e : (η * (2 * √(κ * g * a * h * (1 - h)))) ^ 2 = 4 * η ^ 2 * (κ * g * a * h * (1 - h)) := by
      rw [mul_pow, mul_pow, sq_sqrt hX]; ring
    rw [e]
    have s1 : 4 * η ^ 2 * κ ≤ h := by
      have := mul_le_mul_of_nonneg_left hη2 (by positivity : (0:ℝ) ≤ 4 * κ)
      rw [mul_div_cancel₀ _ (by positivity : (4:ℝ) * κ ≠ 0)] at this
      linarith
    have s2 : g * a * h * (1 - h) ≤ a * a * h := by
      have := mul_le_mul_of_nonneg_left ha (mul_nonneg ha0 hh0.le)
      nlinarith
    calc 4 * η ^ 2 * (κ * g * a * h * (1 - h)) = (4 * η ^ 2 * κ) * (g * a * h * (1 - h)) := by ring
      _ ≤ h * (a * a * h) := by
          apply mul_le_mul s1 s2 (by
            have := mul_nonneg (mul_nonneg (mul_nonneg hg.le ha0) hh0.le) (sub_nonneg.2 hh1)
            simpa [mul_assoc] using this) hh0.le
      _ = (a * h) ^ 2 := by ring
  have hR : 0 ≤ a * h := mul_nonneg ha0 hh0.le
  have hL : 0 ≤ η * (2 * √(κ * g * a * h * (1 - h))) := by positivity
  exact (pow_le_pow_iff_left₀ hL hR two_ne_zero).1 key

lemma sqrt_le_of_sq {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y ^ 2) : √x ≤ y := by
  calc √x ≤ √(y ^ 2) := sqrt_le_sqrt h
    _ = y := sqrt_sq hy

/-- The distortion budget. -/
theorem rel_chain {δ x τ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ τ / 2) (hδ1 : δ ≤ 1 / 4) (hx0 : 0 ≤ x)
    (hx : x ≤ τ / 16) (hτ : τ ≤ 1) :
    δ + 4 * √2 * √(1 + δ) * x + 8 * x ^ 2 ≤ τ := by
  have h1 : √(1 + δ) ≤ 1.12 := sqrt_le_of_sq (by norm_num) (by nlinarith)
  have h2 : √2 ≤ 1.415 := sqrt_le_of_sq (by norm_num) (by norm_num)
  have h3 : 4 * √2 * √(1 + δ) ≤ 6.34 := by
    have := mul_le_mul h2 h1 (sqrt_nonneg _) (by norm_num)
    nlinarith [sqrt_nonneg 2, sqrt_nonneg (1 + δ)]
  have h4 : 4 * √2 * √(1 + δ) * x ≤ 6.34 * x := mul_le_mul_of_nonneg_right h3 hx0
  have h5 : 8 * x ^ 2 ≤ x / 2 := by nlinarith
  linarith

/-- The constant of the block partial sums. -/
theorem block_const {δ x m : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 16)
    (hm : 5 ≤ m) :
    (√(1 + δ) + 2 * √2 * x) * (√(1 + δ) + 2 * x) * (1 + 1 / m) ≤ 2 := by
  have h1 : √(1 + δ) ≤ 1.12 := sqrt_le_of_sq (by norm_num) (by nlinarith)
  have h2 : √2 ≤ 1.415 := sqrt_le_of_sq (by norm_num) (by norm_num)
  have hm' : 1 / m ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hm
  have hA : √(1 + δ) + 2 * √2 * x ≤ 1.12 + 2 * 1.415 * (1 / 16) := by
    have : 2 * √2 * x ≤ 2 * 1.415 * (1 / 16) := by
      apply mul_le_mul (by linarith) hx hx0 (by norm_num)
    linarith
  have hB : √(1 + δ) + 2 * x ≤ 1.12 + 2 * (1 / 16) := by linarith
  have hC : 1 + 1 / m ≤ 1 + 1 / 5 := by linarith
  have p1 : 0 ≤ √(1 + δ) + 2 * √2 * x := by positivity
  have p2 : 0 ≤ √(1 + δ) + 2 * x := by positivity
  have p3 : 0 ≤ 1 + 1 / m := by have : 0 < m := by linarith
                                positivity
  calc (√(1 + δ) + 2 * √2 * x) * (√(1 + δ) + 2 * x) * (1 + 1 / m)
      ≤ (1.12 + 2 * 1.415 * (1 / 16)) * (1.12 + 2 * (1 / 16)) * (1 + 1 / 5) := by
        apply mul_le_mul (mul_le_mul hA hB p2 (by norm_num)) hC p3 (by norm_num)
    _ ≤ 2 := by norm_num

/-- Pointwise step of the path-length bound: if `a ≤ h'/h` and `g(1-h) ≤ a`, then
`√a ≤ (h'/h)/√(g(1-h))`. -/
theorem path_pointwise {a g h r : ℝ} (hg : 0 < g) (hh : h < 1) (ha : g * (1 - h) ≤ a) (hr : a ≤ r) :
    √a ≤ r / √(g * (1 - h)) := by
  have hb : 0 < g * (1 - h) := mul_pos hg (by linarith)
  have ha0 : 0 < a := lt_of_lt_of_le hb ha
  rw [le_div_iff₀ (sqrt_pos.2 hb)]
  calc √a * √(g * (1 - h)) ≤ √a * √a := mul_le_mul_of_nonneg_left (sqrt_le_sqrt ha) (sqrt_nonneg _)
    _ = a := mul_self_sqrt ha0.le
    _ ≤ r := hr

/-- Endpoint of the path-length bound: `(1 + s)/(1 - s) ≤ 4/h₀` for `s = √(1 - h₀)`. -/
theorem path_endpoint {h₀ : ℝ} (h0 : 0 < h₀) (h1 : h₀ ≤ 1) :
    (1 + √(1 - h₀)) / (1 - √(1 - h₀)) ≤ 4 / h₀ := by
  set s := √(1 - h₀) with hs
  have s0 : 0 ≤ s := sqrt_nonneg _
  have ss : s ^ 2 = 1 - h₀ := sq_sqrt (by linarith)
  have s1 : s < 1 := by nlinarith
  have hpos : 0 < 1 - s := by linarith
  rw [div_le_div_iff₀ hpos h0]
  -- (1+s) h₀ = (1+s)(1-s)(1+s) ≤ 4 (1-s)
  have : (1 + s) * h₀ = (1 + s) ^ 2 * (1 - s) := by
    have hh : h₀ = 1 - s ^ 2 := by linarith
    rw [hh]; ring
  rw [this]
  have : (1 + s) ^ 2 ≤ 4 := by nlinarith
  nlinarith

/-- Logistic comparison: `h' ≥ g h (1 - h)` with `0 < h < 1` on `[0, T]` gives
`1 - h t ≤ e^{-g t} / h 0`. -/
theorem logistic_ode {h h' : ℝ → ℝ} {g T : ℝ}
    (hd : ∀ t ∈ Set.Icc 0 T, HasDerivAt h (h' t) t)
    (hpos : ∀ t ∈ Set.Icc 0 T, 0 < h t) (hlt : ∀ t ∈ Set.Icc 0 T, h t < 1)
    (hode : ∀ t ∈ Set.Icc 0 T, g * h t * (1 - h t) ≤ h' t) :
    ∀ t ∈ Set.Icc 0 T, 1 - h t ≤ Real.exp (-(g * t)) / h 0 := by
  -- φ t = log (h t) - log (1 - h t) - g t is monotone on [0, T]
  let φ : ℝ → ℝ := fun t => Real.log (h t) - Real.log (1 - h t) - g * t
  have hφd : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt φ (h' t / h t - (-(h' t)) / (1 - h t) - g) t := by
    intro t ht
    have h1 := (hd t ht).log (hpos t ht).ne'
    have h2 := ((hasDerivAt_const t (1:ℝ)).sub (hd t ht)).log (sub_pos.2 (hlt t ht)).ne'
    have h3 := (hasDerivAt_id t).const_mul g
    have h4 := (h1.sub h2).sub h3
    have hfun : φ = fun x => Real.log (h x) - Real.log (1 - h x) - g * id x := by
      funext x; simp [φ]
    rw [hfun]; convert h4 using 1
    first | (simp only [Pi.sub_apply]; done) | (simp only [Pi.sub_apply]; ring)
  have hφnn : ∀ t ∈ Set.Icc 0 T, 0 ≤ h' t / h t - (-(h' t)) / (1 - h t) - g := by
    intro t ht
    have p := hpos t ht; have q : 0 < 1 - h t := by linarith [hlt t ht]
    have e : h' t / h t - (-(h' t)) / (1 - h t) = h' t / (h t * (1 - h t)) := by
      field_simp; ring
    rw [e, sub_nonneg, le_div_iff₀ (mul_pos p q)]
    nlinarith [hode t ht]
  have hmono : MonotoneOn φ (Set.Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
    · exact fun t ht => (hφd t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hφd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hφd t (interior_subset ht)).deriv]
      exact hφnn t (interior_subset ht)
  intro t ht
  have h0mem : (0:ℝ) ∈ Set.Icc 0 T := ⟨le_refl _, ht.1.trans ht.2⟩
  have hle := hmono h0mem ht ht.1
  have p := hpos t ht; have q : 0 < 1 - h t := by linarith [hlt t ht]
  have p0 := hpos 0 h0mem; have q0 : 0 < 1 - h 0 := by linarith [hlt 0 h0mem]
  simp only [φ, mul_zero, sub_zero] at hle
  -- log((1 - h t)/h t) ≤ log((1 - h 0)/h 0) - g t
  have hlog : Real.log ((1 - h t) / h t) ≤ Real.log ((1 - h 0) / h 0) - g * t := by
    rw [Real.log_div q.ne' p.ne', Real.log_div q0.ne' p0.ne']; linarith
  have hexp : (1 - h t) / h t ≤ (1 - h 0) / h 0 * Real.exp (-(g * t)) := by
    have := Real.exp_le_exp.2 hlog
    rw [Real.exp_log (div_pos q p), Real.exp_sub, Real.exp_log (div_pos q0 p0)] at this
    rwa [Real.exp_neg, ← div_eq_mul_inv]
  have hA : 1 - h t ≤ (1 - h t) / h t := by
    rw [le_div_iff₀ p]; nlinarith [hlt t ht]
  have hB : (1 - h 0) / h 0 * Real.exp (-(g * t)) ≤ Real.exp (-(g * t)) / h 0 := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right p0]
    nlinarith [Real.exp_pos (-(g * t))]
  linarith

/-- The number of blocks makes the rotation budget strict: with `κ = k²`, `ρ = s²`, `c = r²`, if
`K ≥ 128 κ d (s/r) ℓ` then `(2/K) √2 k ℓ < r / (32 d k s)`. -/
theorem K_requirement {k s r d ℓ K : ℝ} (hk : 0 < k) (hs : 0 < s) (hr : 0 < r) (hd : 0 < d)
    (hℓ : 0 < ℓ) (hK : 128 * k ^ 2 * d * (s / r) * ℓ ≤ K) :
    2 / K * √2 * k * ℓ < r / (32 * d * k * s) := by
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  have h2 : √2 < 1.415 := by
    rw [sqrt_lt' (by norm_num)]; norm_num
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff₀ hK0 (by positivity)]
  have hK' : 128 * k ^ 2 * d * s * ℓ ≤ K * r := by
    have := mul_le_mul_of_nonneg_right hK hr.le
    rw [show 128 * k ^ 2 * d * (s / r) * ℓ * r = 128 * k ^ 2 * d * s * ℓ by field_simp] at this
    linarith
  have hpos : 0 < k ^ 2 * d * s * ℓ := by positivity
  calc 2 * √2 * k * ℓ * (32 * d * k * s) = 64 * √2 * (k ^ 2 * d * s * ℓ) := by ring
    _ < 64 * 1.415 * (k ^ 2 * d * s * ℓ) := by nlinarith
    _ ≤ 128 * k ^ 2 * d * s * ℓ := by nlinarith
    _ ≤ r * K := by linarith [mul_comm K r]

/-- A Haar-random state has overlap at least `c/d` with probability `(1 - c/d)^(d-1) ≥ 1 - c`. -/
theorem overlap_tail {c : ℝ} {d : ℕ} (hd : 1 ≤ d) (hc0 : 0 ≤ c) (hc : c ≤ 1) :
    1 - (1 - c / d) ^ (d - 1) ≤ c := by
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd
  have hcd : c / d ≤ 1 := by
    rw [div_le_one hdpos]; exact hc.trans (by exact_mod_cast hd)
  have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ -(c / d) by
    have : 0 ≤ c / d := div_nonneg hc0 hdpos.le
    linarith) (d - 1)
  have e : (1 + -(c / d)) = 1 - c / d := by ring
  rw [e] at hb
  have hcast : ((d - 1 : ℕ) : ℝ) = (d:ℝ) - 1 := by
    rw [Nat.cast_sub hd]; simp
  rw [hcast] at hb
  have : ((d:ℝ) - 1) * (c / d) ≤ c := by
    rw [mul_div_assoc', div_le_iff₀ hdpos]; nlinarith
  nlinarith

/-! ## Non-vacuity -/

/-- The hypotheses of `dev_le` hold for `κ = 2, g = 1, a = 1/2, h = 1/2, η = 1/4`. -/
theorem dev_le_hyps_sat : ∃ κ g a h η : ℝ, 0 < κ ∧ 0 < g ∧ g * (1 - h) ≤ a ∧ 0 < h ∧ h ≤ 1 ∧
    0 ≤ η ∧ η ≤ √(h / (4 * κ)) ∧ 0 < η :=
  ⟨2, 1, 1/2, 1/2, 1/4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num, by norm_num⟩

/-- The conclusion of `dev_le` has content: for `η = 1` it fails at `κ = 1, g = 1, a = 1/2, h = 1/2`. -/
theorem dev_le_can_fail :
    ¬ ((1:ℝ) * (2 * √(1 * 1 * (1/2) * (1/2) * (1 - 1/2))) ≤ 1/2 * (1/2)) := by
  rw [not_le]
  have : √(1 * 1 * (1/2:ℝ) * (1/2) * (1 - 1/2)) = √(1/8) := by norm_num
  rw [this]
  have : (1/4:ℝ) < 2 * √(1/8) := by
    have h : (1/8:ℝ) < √(1/8) := by
      rw [lt_sqrt (by norm_num)]; norm_num
    linarith
  linarith

/-- The hypotheses of `K_requirement` are satisfiable. -/
theorem K_requirement_hyps_sat : ∃ k s r d ℓ K : ℝ, 0 < k ∧ 0 < s ∧ 0 < r ∧ 0 < d ∧ 0 < ℓ ∧
    128 * k ^ 2 * d * (s / r) * ℓ ≤ K :=
  ⟨1, 1, 1, 1, 1, 128, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The hypotheses of `logistic_ode` are satisfiable: the logistic solution `h t = 1/(1 + e^{-t})`
with `g = 1` on `[0, 1]`. -/
theorem logistic_ode_hyps_sat :
    ∃ h h' : ℝ → ℝ, (∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt h (h' t) t) ∧
      (∀ t ∈ Set.Icc (0:ℝ) 1, 0 < h t) ∧ (∀ t ∈ Set.Icc (0:ℝ) 1, h t < 1) ∧
      (∀ t ∈ Set.Icc (0:ℝ) 1, 1 * h t * (1 - h t) ≤ h' t) := by
  refine ⟨fun t => 1 / (1 + Real.exp (-t)), fun t => Real.exp (-t) / (1 + Real.exp (-t)) ^ 2,
    ?_, ?_, ?_, ?_⟩
  · intro t _
    have hpos : (1 + Real.exp (-t)) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun t => 1 + Real.exp (-t)) (-Real.exp (-t)) t := by
      simpa using ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).const_add 1
    have := (hasDerivAt_const t (1:ℝ)).div h1 hpos
    convert this using 1; ring
  · intro t _; positivity
  · intro t _
    rw [div_lt_one (by positivity)]; linarith [Real.exp_pos (-t)]
  · intro t _
    have hp : 0 < 1 + Real.exp (-t) := by positivity
    apply le_of_eq
    field_simp
    ring

end VqeThreshold
