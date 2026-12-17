import Mathlib

/-!
# Approximate k-clique counting: finite cores of Lemmas 7, 9, 10 and 11 and Theorem 4

* Lemma 7(a): `|sin(Nθ)| ≤ N |sin θ|` and `sin²(Nθ) ≤ N² sin²θ` (`abs_sin_nat_mul_le`,
  `sin_sq_nat_mul_le`); over `s` stages with a coin of bias `c ≥ 0` the output is at most
  `(c ∏ N_i²) p = A p` (`stages_le`, `amplifier_le`).
* Lemma 7(b): `sin² y ≥ y²(1 - y²/3)` (`sin_sq_ge`); for `0 ≤ θ ≤ π/2` and
  `N² sin²θ ≤ η ≤ 1/4`, `sin²(Nθ) ≥ N² sin²θ (1 - η/2)` (`sin_sq_nat_mul_ge`,
  `sin_sq_nat_mul_ge_eta`); over `s` stages the loss is at most `1 - sη/2` (`stages_ge`).
* Lemma 9: `τ^U/τ^L = 4(k!)²(6k)^k` (`tau_ratio`) and the separation factor
  `3(6k)^k` (`separation`).
* Lemma 10(c): `2^(k+1) γ ñ ≤ ε ñ/18` with `γ = ε/(16 k k!)` (`costly_const`,
  `costly_weight`), with equality of the constants at `k = 3`.
* Lemma 11: the threshold window `x_hi/x_lo ≥ (7/16)(1 - kγ) k k! (6k)^k` (`threshold_ratio`),
  the two sides of (b) (`active_sides`), the measure bound (c) for a log-uniform threshold
  (`fuzzy_measure_le`), `ln((1+e)/(1-e)) ≤ 2.1 e` for `0 ≤ e ≤ 1/10` (`log_ratio_le`) and
  their combination (`fuzzy_measure_le_lin`).
* Theorem 4: `L ≥ 2.1 e` (`L_ge`) and the bias bound `e (k!)² 2.1 ε' C/L ≤ εC/100` for
  `ε' = ε/(100 (k!)²)` (`bias_le`).
* Non-vacuity: `sin_strict_instance`, `sin_lower_instance`, `stages_instance`,
  `costly_const_three`, `fuzzy_instance`, `threshold_instance`.
-/

namespace KCliqueCount

open Real MeasureTheory Finset

/-! ## Lemma 7(a): the deterministic upper bound -/

/-- `|sin(Nθ)| ≤ N |sin θ|` for every natural `N`. -/
theorem abs_sin_nat_mul_le (N : ℕ) (θ : ℝ) : |sin (N * θ)| ≤ N * |sin θ| := by
  induction N with
  | zero => simp
  | succ n ih =>
    have h : sin (((n + 1 : ℕ) : ℝ) * θ) = sin (n * θ) * cos θ + cos (n * θ) * sin θ := by
      rw [← sin_add]; push_cast; ring_nf
    rw [h]
    calc |sin (n * θ) * cos θ + cos (n * θ) * sin θ|
        ≤ |sin (n * θ)| * |cos θ| + |cos (n * θ)| * |sin θ| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |sin (n * θ)| * 1 + 1 * |sin θ| := by
          gcongr
          · exact abs_cos_le_one θ
          · exact abs_cos_le_one _
      _ ≤ ((n + 1 : ℕ) : ℝ) * |sin θ| := by push_cast; linarith

/-- Amplitude amplification with `N` rounds maps the mass `sin²θ` to at most `N² sin²θ`. -/
theorem sin_sq_nat_mul_le (N : ℕ) (θ : ℝ) : sin (N * θ) ^ 2 ≤ (N : ℝ) ^ 2 * sin θ ^ 2 := by
  have h := abs_sin_nat_mul_le N θ
  have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
  rwa [sq_abs, mul_pow, sq_abs] at h'

/-- If stage `i` maps the mass `p i` to `p (i+1) ≤ N_i² p i`, then after `s` stages the mass is
at most `(∏ N_i²) p 0`. -/
theorem stages_le (p : ℕ → ℝ) (N : ℕ → ℕ) (s : ℕ)
    (h : ∀ i < s, p (i + 1) ≤ (N i : ℝ) ^ 2 * p i) :
    p s ≤ (∏ i ∈ range s, (N i : ℝ) ^ 2) * p 0 := by
  induction s with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun i hi => h i (by omega))
    calc p (n + 1) ≤ (N n : ℝ) ^ 2 * p n := h n (by omega)
      _ ≤ (N n : ℝ) ^ 2 * ((∏ i ∈ range n, (N i : ℝ) ^ 2) * p 0) :=
          mul_le_mul_of_nonneg_left ih' (sq_nonneg _)
      _ = (∏ i ∈ range (n + 1), (N i : ℝ) ^ 2) * p 0 := by rw [prod_range_succ]; ring

/-- Lemma 7(a): with a final coin of bias `c ≥ 0` and `A = c ∏ N_i²`, the accepted mass is at
most `A p`. -/
theorem amplifier_le (p : ℕ → ℝ) (N : ℕ → ℕ) (s : ℕ) (c out A : ℝ) (hc : 0 ≤ c)
    (h : ∀ i < s, p (i + 1) ≤ (N i : ℝ) ^ 2 * p i) (hout : out ≤ c * p s)
    (hA : A = c * ∏ i ∈ range s, (N i : ℝ) ^ 2) : out ≤ A * p 0 := by
  calc out ≤ c * p s := hout
    _ ≤ c * ((∏ i ∈ range s, (N i : ℝ) ^ 2) * p 0) :=
        mul_le_mul_of_nonneg_left (stages_le p N s h) hc
    _ = A * p 0 := by rw [hA]; ring

/-! ## Lemma 7(b): the linear regime -/

/-- `sin² y ≥ y²(1 - y²/3)` for every real `y`. -/
theorem sin_sq_ge (y : ℝ) : y ^ 2 * (1 - y ^ 2 / 3) ≤ sin y ^ 2 := by
  have key : ∀ x : ℝ, 0 ≤ x → x ^ 2 * (1 - x ^ 2 / 3) ≤ sin x ^ 2 := by
    intro x hx
    by_cases h6 : x ^ 2 ≤ 6
    · have hs := sin_ge_sub_cube hx
      have h0 : 0 ≤ x - x ^ 3 / 6 := by nlinarith
      have := pow_le_pow_left₀ h0 hs 2
      nlinarith [sq_nonneg (x ^ 3)]
    · nlinarith [sq_nonneg (sin x)]
  rcases le_total 0 y with hy | hy
  · exact key y hy
  · have := key (-y) (by linarith)
    rwa [sin_neg, neg_sq, neg_sq] at this

/-- For `0 ≤ θ ≤ π/2` and `N² sin²θ ≤ 1/2`, with `X = N² sin²θ`: `sin²(Nθ) ≥ X(1 - X/3)`. -/
theorem sin_sq_nat_mul_ge {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2) (N : ℕ)
    (hX : (N : ℝ) ^ 2 * sin θ ^ 2 ≤ 1 / 2) :
    (N : ℝ) ^ 2 * sin θ ^ 2 * (1 - (N : ℝ) ^ 2 * sin θ ^ 2 / 3) ≤ sin (N * θ) ^ 2 := by
  have hY := sin_sq_ge (N * θ)
  have hs0 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  have hsθ : sin θ ≤ θ := sin_le h0
  have hj := mul_le_sin h0 h1
  have hθ2 : θ ≤ 2 * sin θ := by
    have hp := pi_pos
    have hp4 := pi_le_four
    rw [div_mul_eq_mul_div, div_le_iff₀ hp] at hj
    nlinarith
  set X := (N : ℝ) ^ 2 * sin θ ^ 2
  have hXY : X ≤ (N * θ) ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hsθ 2) (sq_nonneg _)
  have hY4 : (N * θ) ^ 2 ≤ 4 * X := by
    have := pow_le_pow_left₀ h0 hθ2 2
    rw [mul_pow]; nlinarith [sq_nonneg (N : ℝ)]
  have hX0 : 0 ≤ X := by positivity
  nlinarith [mul_nonneg (sub_nonneg.2 hXY) (by nlinarith : (0 : ℝ) ≤ 1 - (X + (N * θ) ^ 2) / 3)]

/-- Lemma 7(b), one stage: for `0 ≤ θ ≤ π/2` and `N² sin²θ ≤ η ≤ 1/4`,
`sin²(Nθ) ≥ N² sin²θ (1 - η/2)`. -/
theorem sin_sq_nat_mul_ge_eta {θ η : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2) (N : ℕ)
    (hX : (N : ℝ) ^ 2 * sin θ ^ 2 ≤ η) (hη : η ≤ 1 / 4) :
    (N : ℝ) ^ 2 * sin θ ^ 2 * (1 - η / 2) ≤ sin (N * θ) ^ 2 := by
  have h := sin_sq_nat_mul_ge h0 h1 N (by linarith)
  have hX0 : 0 ≤ (N : ℝ) ^ 2 * sin θ ^ 2 := by positivity
  nlinarith

/-- Lemma 7(b), all stages: if `p (i+1) ≥ N_i² p i (1 - η/2)` with `p 0 ≥ 0` and `η ≤ 2`,
then `p s ≥ (∏ N_i²)(1 - sη/2) p 0`. -/
theorem stages_ge (p : ℕ → ℝ) (N : ℕ → ℕ) (s : ℕ) (η : ℝ) (hη : η ≤ 2) (hp : 0 ≤ p 0)
    (h : ∀ i < s, (N i : ℝ) ^ 2 * p i * (1 - η / 2) ≤ p (i + 1)) :
    (∏ i ∈ range s, (N i : ℝ) ^ 2) * (1 - s * (η / 2)) * p 0 ≤ p s := by
  have hpow : ∀ n ≤ s, (∏ i ∈ range n, (N i : ℝ) ^ 2) * (1 - η / 2) ^ n * p 0 ≤ p n := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have ih' := ih (by omega)
      have hc : 0 ≤ (N n : ℝ) ^ 2 * (1 - η / 2) := mul_nonneg (sq_nonneg _) (by linarith)
      calc (∏ i ∈ range (n + 1), (N i : ℝ) ^ 2) * (1 - η / 2) ^ (n + 1) * p 0
          = (N n : ℝ) ^ 2 * (1 - η / 2) *
              ((∏ i ∈ range n, (N i : ℝ) ^ 2) * (1 - η / 2) ^ n * p 0) := by
            rw [prod_range_succ]; ring
        _ ≤ (N n : ℝ) ^ 2 * (1 - η / 2) * p n := mul_le_mul_of_nonneg_left ih' hc
        _ = (N n : ℝ) ^ 2 * p n * (1 - η / 2) := by ring
        _ ≤ p (n + 1) := h n (by omega)
  have hb : 1 - s * (η / 2) ≤ (1 - η / 2) ^ s := by
    have := one_add_mul_le_pow (a := -(η / 2)) (by linarith) s
    simpa [sub_eq_add_neg, mul_neg] using this
  have hP : 0 ≤ ∏ i ∈ range s, (N i : ℝ) ^ 2 := prod_nonneg (fun _ _ => sq_nonneg _)
  calc (∏ i ∈ range s, (N i : ℝ) ^ 2) * (1 - s * (η / 2)) * p 0
      ≤ (∏ i ∈ range s, (N i : ℝ) ^ 2) * (1 - η / 2) ^ s * p 0 := by gcongr
    _ ≤ p s := hpow s le_rfl

/-! ## Lemma 9: the separation of the two bounds -/

/-- With `τ^L = β^k τ^U/(4(k!)²)` and `β = 1/(6k)`: `τ^U/τ^L = 4(k!)²(6k)^k`. -/
theorem tau_ratio (k : ℕ) (hk : 1 ≤ k) {τU : ℝ} (hτ : τU ≠ 0) :
    τU / ((1 / (6 * k : ℝ)) ^ k * τU / (4 * (k.factorial : ℝ) ^ 2)) =
      4 * (k.factorial : ℝ) ^ 2 * (6 * k) ^ k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk' : (6 * k : ℝ) ≠ 0 := by positivity
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  rw [one_div_pow]
  field_simp

/-- Lemma 9: for `k ≥ 3`, `ε ≤ 1` and `γ = ε/(16 k k!)`, the factor
`(7/8)(1 - kγ) 4(k!)²(6k)^k/(k-i)!` between the two bounds is at least `3(6k)^k`. -/
theorem separation (k i : ℕ) (hk : 3 ≤ k) {ε : ℝ} (hε1 : ε ≤ 1) :
    3 * (6 * k : ℝ) ^ k ≤
      7 / 8 * (1 - k * (ε / (16 * k * k.factorial))) *
        (4 * (k.factorial : ℝ) ^ 2 * (6 * k) ^ k) / ((k - i).factorial : ℝ) := by
  have hF6 : (6 : ℝ) ≤ k.factorial := by
    have := Nat.factorial_le hk; exact_mod_cast this
  have hD1 : (1 : ℝ) ≤ (k - i).factorial := by
    have : 1 ≤ (k - i).factorial := Nat.factorial_pos _
    exact_mod_cast this
  have hDF : ((k - i).factorial : ℝ) ≤ k.factorial := by
    exact_mod_cast Nat.factorial_le (Nat.sub_le k i)
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hkγ : (k : ℝ) * (ε / (16 * k * k.factorial)) = ε / (16 * k.factorial) := by
    field_simp
  have hkγ' : ε / (16 * (k.factorial : ℝ)) ≤ 1 / 96 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hP : (0 : ℝ) < (6 * k) ^ k := by positivity
  rw [hkγ, le_div_iff₀ (by linarith)]
  set F := (k.factorial : ℝ)
  set D := ((k - i).factorial : ℝ)
  set P := (6 * (k : ℝ)) ^ k
  have hc : 7 / 8 * (95 / 96 : ℝ) ≤ 7 / 8 * (1 - ε / (16 * F)) := by linarith
  have h1 : 3 * P * D ≤ 7 / 8 * (95 / 96) * (4 * F ^ 2 * P) := by
    have : 3 * D ≤ 7 / 8 * (95 / 96) * (4 * F ^ 2) := by nlinarith
    nlinarith
  calc 3 * P * D ≤ 7 / 8 * (95 / 96) * (4 * F ^ 2 * P) := h1
    _ ≤ 7 / 8 * (1 - ε / (16 * F)) * (4 * F ^ 2 * P) :=
        mul_le_mul_of_nonneg_right hc (by positivity)

/-! ## Lemma 10(c): the costly cliques -/

/-- `2^(k+1)·18 ≤ 16 k k!` for every `k ≥ 3`. -/
theorem costly_const (k : ℕ) (hk : 3 ≤ k) : 2 ^ (k + 1) * 18 ≤ 16 * k * k.factorial := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ, pow_succ]
    have : 2 * (16 * n * n.factorial) ≤ 16 * (n + 1) * ((n + 1) * n.factorial) := by
      have h1 : 2 * n ≤ (n + 1) * (n + 1) := by nlinarith
      calc 2 * (16 * n * n.factorial) = 16 * (2 * n) * n.factorial := by ring
        _ ≤ 16 * ((n + 1) * (n + 1)) * n.factorial := by gcongr
        _ = 16 * (n + 1) * ((n + 1) * n.factorial) := by ring
    calc 2 ^ (n + 1) * 2 * 18 = 2 * (2 ^ (n + 1) * 18) := by ring
      _ ≤ 2 * (16 * n * n.factorial) := by omega
      _ ≤ _ := this

/-- Lemma 10(c): with `γ = ε/(16 k k!)`, `2^(k+1) γ ñ ≤ ε ñ/18` for `k ≥ 3`, `ε, ñ ≥ 0`. -/
theorem costly_weight (k : ℕ) (hk : 3 ≤ k) {ε n : ℝ} (hε : 0 ≤ ε) (hn : 0 ≤ n) :
    2 ^ (k + 1) * (ε / (16 * k * k.factorial)) * n ≤ ε * n / 18 := by
  have hc : ((2 ^ (k + 1) * 18 : ℕ) : ℝ) ≤ ((16 * k * k.factorial : ℕ) : ℝ) := by
    exact_mod_cast costly_const k hk
  push_cast at hc
  have hpos : (0 : ℝ) < 16 * k * k.factorial := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    positivity
  rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ hpos (by norm_num)]
  have hεn : 0 ≤ ε * n := mul_nonneg hε hn
  nlinarith

/-- At `k = 3` the constant of `costly_const` is attained: `2^4·18 = 16·3·3!`. -/
theorem costly_const_three : 2 ^ (3 + 1) * 18 = 16 * 3 * Nat.factorial 3 := by decide

/-! ## Lemma 11: one fixed threshold -/

/-- Lemma 11: with `x_lo = 4(η/64) τ^L/τ^U`, `τ^L = (6k)^(-k) τ^U/(4(k!)²)`,
`x_hi = (7/16)(1 - kγ)(η/64)/(k-i)!` and `1 ≤ i`:
`x_hi/x_lo ≥ (7/16)(1 - kγ) k k! (6k)^k`. -/
theorem threshold_ratio (k i : ℕ) (hk : 1 ≤ k) (hi : 1 ≤ i) {η τU γ : ℝ} (hη : 0 < η)
    (hτ : 0 < τU) (hγ : (k : ℝ) * γ ≤ 1) :
    7 / 16 * (1 - k * γ) * k * k.factorial * (6 * k) ^ k ≤
      (7 / 16 * (1 - k * γ) * (η / 64) / (k - i).factorial) /
        (4 * (η / 64) * ((1 / (6 * k : ℝ)) ^ k * τU / (4 * (k.factorial : ℝ) ^ 2)) / τU) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hD : (0 : ℝ) < (k - i).factorial := by positivity
  have hF : (0 : ℝ) < k.factorial := by positivity
  have hP : (0 : ℝ) < (6 * k) ^ k := by positivity
  have hkey : (7 / 16 * (1 - k * γ) * (η / 64) / (k - i).factorial) /
      (4 * (η / 64) * ((1 / (6 * k : ℝ)) ^ k * τU / (4 * (k.factorial : ℝ) ^ 2)) / τU) =
      7 / 16 * (1 - k * γ) * (k.factorial : ℝ) ^ 2 * (6 * k) ^ k / (k - i).factorial := by
    rw [one_div_pow]; field_simp
  rw [hkey, le_div_iff₀ hD]
  -- `k (k-i)! ≤ k (k-1)! = k!`
  have hDk : (k : ℝ) * (k - i).factorial ≤ k.factorial := by
    have h1 : (k - i).factorial ≤ (k - 1).factorial := Nat.factorial_le (by omega)
    have h2 : k.factorial = k * (k - 1).factorial := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [Nat.factorial_succ, Nat.sub_add_cancel hk]
    have : k * (k - i).factorial ≤ k.factorial := by rw [h2]; exact Nat.mul_le_mul_left k h1
    exact_mod_cast this
  have hc : 0 ≤ 7 / 16 * (1 - k * γ) := by nlinarith
  have := mul_le_mul_of_nonneg_left hDk (mul_nonneg (mul_nonneg hc hF.le) hP.le)
  nlinarith

/-- Lemma 11(b), the two sides: for `x_lo ≤ x ≤ x_hi`, `ε' ≤ 1/10`,
a value at most `x_lo/4 + e + x_lo/4` with `e ≤ x_lo/4` lies below `x(1 - ε')`, and a value at
least `2 x_hi - e` with `e ≤ x_hi/2` lies above `x(1 + ε')`. -/
theorem active_sides {xlo xhi x ε e : ℝ} (hlo : 0 < xlo) (h1 : xlo ≤ x) (h2 : x ≤ xhi)
    (hε : ε ≤ 1 / 10) :
    (e ≤ xlo / 4 → xlo / 4 + e + xlo / 4 < x * (1 - ε)) ∧
      (e ≤ xhi / 2 → x * (1 + ε) < 2 * xhi - e) := by
  constructor
  · intro he; nlinarith
  · intro he; nlinarith

/-- Lemma 11(c): for `x = x_lo R^u` with `u` uniform on `[0,1]`, `x_lo > 0`, `R > 0` and
`ln R ≥ L > 0`, the set of `u` with `|g - x| ≤ ε' x` has measure at most
`ln((1+ε')/(1-ε'))/L`, for `0 ≤ ε' < 1`. -/
theorem fuzzy_measure_le {g xlo R ε L : ℝ} (hx : 0 < xlo) (hR : 0 < R) (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) (hL : 0 < L) (hLR : L ≤ log R) :
    volume {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ |g - xlo * R ^ u| ≤ ε * (xlo * R ^ u)} ≤
      ENNReal.ofReal (log ((1 + ε) / (1 - ε)) / L) := by
  set ℓ := log R
  have hℓ : 0 < ℓ := lt_of_lt_of_le hL hLR
  have h1e : 0 < 1 - ε := by linarith
  set a := (log g - log (1 + ε) - log xlo) / ℓ
  set b := (log g - log (1 - ε) - log xlo) / ℓ
  have hsub : {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ |g - xlo * R ^ u| ≤ ε * (xlo * R ^ u)} ⊆
      Set.Icc a b := by
    rintro u ⟨-, hu⟩
    have hxu : 0 < xlo * R ^ u := mul_pos hx (rpow_pos_of_pos hR u)
    have hlx : log (xlo * R ^ u) = log xlo + u * ℓ := by
      rw [log_mul hx.ne' (rpow_pos_of_pos hR u).ne', log_rpow hR]
    obtain ⟨hl, hr⟩ := abs_le.1 hu
    have hg : 0 < g := by nlinarith
    have hlo : log ((1 - ε) * (xlo * R ^ u)) ≤ log g := log_le_log (by positivity) (by linarith)
    have hhi : log g ≤ log ((1 + ε) * (xlo * R ^ u)) := log_le_log hg (by linarith)
    rw [log_mul h1e.ne' hxu.ne', hlx] at hlo
    rw [log_mul (by linarith) hxu.ne', hlx] at hhi
    constructor
    · rw [div_le_iff₀ hℓ]; linarith
    · rw [le_div_iff₀ hℓ]; linarith
  have hba : b - a = log ((1 + ε) / (1 - ε)) / ℓ := by
    rw [log_div (by linarith) h1e.ne']; simp only [a, b]; field_simp; ring
  have hlog : 0 ≤ log ((1 + ε) / (1 - ε)) :=
    log_nonneg (by rw [le_div_iff₀ h1e]; linarith)
  calc volume {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ |g - xlo * R ^ u| ≤ ε * (xlo * R ^ u)}
      ≤ volume (Set.Icc a b) := measure_mono hsub
    _ = ENNReal.ofReal (log ((1 + ε) / (1 - ε)) / ℓ) := by rw [Real.volume_Icc, hba]
    _ ≤ ENNReal.ofReal (log ((1 + ε) / (1 - ε)) / L) :=
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hlog hL hLR)

/-- `ln((1+e)/(1-e)) ≤ 2.1 e` for `0 ≤ e ≤ 1/10`. -/
theorem log_ratio_le {e : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1 / 10) :
    log ((1 + e) / (1 - e)) ≤ 21 / 10 * e := by
  have h1e : 0 < 1 - e := by linarith
  rw [log_le_iff_le_exp (by positivity), div_le_iff₀ h1e]
  have hq := quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ 21 / 10 * e)
  have hm := mul_le_mul_of_nonneg_left hq h1e.le
  have hp : 0 ≤ e * (1 / 10 + 21 / 200 * e - 441 / 200 * e ^ 2) :=
    mul_nonneg he0 (by nlinarith)
  nlinarith

/-- Lemma 11(c) in linear form: for `0 ≤ ε' ≤ 1/10` the measure is at most `2.1 ε'/L`. -/
theorem fuzzy_measure_le_lin {g xlo R ε L : ℝ} (hx : 0 < xlo) (hR : 0 < R) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 10) (hL : 0 < L) (hLR : L ≤ log R) :
    volume {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ |g - xlo * R ^ u| ≤ ε * (xlo * R ^ u)} ≤
      ENNReal.ofReal (21 / 10 * ε / L) :=
  (fuzzy_measure_le hx hR hε0 (by linarith) hL hLR).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (log_ratio_le hε0 hε1) hL.le))

/-! ## Theorem 4: the bias of the fuzzy cliques -/

/-- For `k ≥ 3`, `ε ≤ 1` and `γ = ε/(16 k k!)`, the log-width of the threshold window
satisfies `ln((7/16)(1 - kγ) k k! (6k)^k) ≥ 2.1 e`. -/
theorem L_ge (k : ℕ) (hk : 3 ≤ k) {ε : ℝ} (hε1 : ε ≤ 1) :
    21 / 10 * exp 1 ≤
      log (7 / 16 * (1 - k * (ε / (16 * k * k.factorial))) * k * k.factorial * (6 * k) ^ k) := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hF6 : (6 : ℝ) ≤ k.factorial := by have := Nat.factorial_le hk; exact_mod_cast this
  have hkγ : (k : ℝ) * (ε / (16 * k * k.factorial)) = ε / (16 * k.factorial) := by
    field_simp
  have hkγ' : ε / (16 * (k.factorial : ℝ)) ≤ 1 / 96 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hP : (18 : ℝ) ^ 3 ≤ (6 * k) ^ k := by
    calc (18 : ℝ) ^ 3 ≤ (6 * k) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      _ ≤ (6 * k) ^ k := pow_le_pow_right₀ (by linarith) hk
  have he := exp_one_lt_d9
  have he6 : exp 6 ≤ 729 := by
    have : exp 6 = exp 1 ^ 6 := by rw [← exp_nat_mul]; norm_num
    rw [this]
    calc exp 1 ^ 6 ≤ 3 ^ 6 := pow_le_pow_left₀ (exp_pos 1).le (by linarith) 6
      _ = 729 := by norm_num
  rw [hkγ]
  have hval : 729 ≤ 7 / 16 * (1 - ε / (16 * k.factorial)) * k * k.factorial * (6 * k) ^ k := by
    have h1 : 7 / 16 * (95 / 96 : ℝ) ≤ 7 / 16 * (1 - ε / (16 * k.factorial)) := by linarith
    have h2 : (3 * 6 * 18 ^ 3 : ℝ) ≤ k * k.factorial * (6 * k) ^ k := by
      have := mul_le_mul hk3 hF6 (by norm_num) (by linarith)
      exact mul_le_mul this hP (by norm_num) (by positivity)
    have := mul_le_mul h1 h2 (by norm_num) (by linarith)
    nlinarith
  calc 21 / 10 * exp 1 ≤ 6 := by linarith
    _ = log (exp 6) := (log_exp 6).symm
    _ ≤ _ := log_le_log (exp_pos 6) (he6.trans hval)

/-- Theorem 4: with `ε' = ε/(100 (k!)²)` and `L ≥ 2.1 e`, the expected bias
`e (k!)² · 2.1 ε' · C/L` is at most `εC/100`. -/
theorem bias_le (k : ℕ) {ε C L : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C) (hL : 21 / 10 * exp 1 ≤ L) :
    exp 1 * (k.factorial : ℝ) ^ 2 * (21 / 10 * (ε / (100 * (k.factorial : ℝ) ^ 2))) * C / L ≤
      ε * C / 100 := by
  have hF : (0 : ℝ) < (k.factorial : ℝ) ^ 2 := by positivity
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hsimp : exp 1 * (k.factorial : ℝ) ^ 2 * (21 / 10 * (ε / (100 * (k.factorial : ℝ) ^ 2)))
      * C = 21 / 10 * exp 1 * (ε * C / 100) := by field_simp
  rw [hsimp, div_le_iff₀ hL0]
  have := mul_le_mul_of_nonneg_right hL (by positivity : (0 : ℝ) ≤ ε * C / 100)
  linarith

/-! ## Non-vacuity -/

/-- `θ = π/6`, `N = 3`: `|sin(3θ)| = 1 < 3/2 = 3 |sin θ|`, and the squared bound
`1 ≤ 9/4` holds. -/
theorem sin_strict_instance :
    |sin ((3 : ℕ) * (π / 6))| < (3 : ℕ) * |sin (π / 6)| ∧
      sin ((3 : ℕ) * (π / 6)) ^ 2 ≤ ((3 : ℕ) : ℝ) ^ 2 * sin (π / 6) ^ 2 := by
  have h3 : ((3 : ℕ) : ℝ) * (π / 6) = π / 2 := by push_cast; ring
  refine ⟨?_, sin_sq_nat_mul_le 3 (π / 6)⟩
  rw [h3, sin_pi_div_two, sin_pi_div_six]; norm_num

/-- `θ = π/6`, `N = 1`, `η = 1/4` satisfy every hypothesis of `sin_sq_nat_mul_ge_eta`. -/
theorem sin_lower_instance :
    ((1 : ℕ) : ℝ) ^ 2 * sin (π / 6) ^ 2 * (1 - (1 / 4 : ℝ) / 2) ≤ sin ((1 : ℕ) * (π / 6)) ^ 2 :=
  sin_sq_nat_mul_ge_eta (by positivity) (by linarith [pi_pos]) 1
    (by rw [sin_pi_div_six]; norm_num) le_rfl

/-- `p i = 4^i`, `N i = 2`: the hypotheses of `stages_le` hold and the bound is an equality. -/
theorem stages_instance (s : ℕ) :
    (4 : ℝ) ^ s ≤ (∏ i ∈ range s, ((fun _ => 2 : ℕ → ℕ) i : ℝ) ^ 2) * (4 : ℝ) ^ 0 ∧
      (∏ i ∈ range s, ((fun _ => 2 : ℕ → ℕ) i : ℝ) ^ 2) * (4 : ℝ) ^ 0 = 4 ^ s := by
  have h := stages_le (fun i => (4 : ℝ) ^ i) (fun _ => 2) s
    (fun i _ => by push_cast; rw [pow_succ]; norm_num; ring_nf; rfl)
  refine ⟨h, ?_⟩
  simp; norm_num

/-- `g = x_lo = 1`, `R = e`, `L = 1`, `ε' = 1/10` satisfy every hypothesis of
`fuzzy_measure_le_lin`; the set is nonempty (it contains `u = 0`) and the bound `0.21` is below 1. -/
theorem fuzzy_instance :
    (0 : ℝ) ∈ {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧
        |1 - 1 * exp 1 ^ u| ≤ 1 / 10 * (1 * exp 1 ^ u)} ∧
      volume {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧
        |1 - 1 * exp 1 ^ u| ≤ 1 / 10 * (1 * exp 1 ^ u)} ≤ ENNReal.ofReal (21 / 10 * (1 / 10) / 1) ∧
      21 / 10 * (1 / 10 : ℝ) / 1 < 1 := by
  refine ⟨⟨⟨le_rfl, zero_le_one⟩, by simp⟩, ?_, by norm_num⟩
  exact fuzzy_measure_le_lin one_pos (exp_pos 1) (by norm_num) le_rfl one_pos (by rw [log_exp])

/-- `k = 3`, `i = 1`, `η = τ^U = 1`, `γ = 1/288` satisfy every hypothesis of
`threshold_ratio`, and `k = 3`, `ε = 1` give `L_ge`. -/
theorem threshold_instance :
    7 / 16 * (1 - (3 : ℕ) * (1 / 288 : ℝ)) * (3 : ℕ) * (Nat.factorial 3) * (6 * (3 : ℕ)) ^ 3 ≤
      (7 / 16 * (1 - (3 : ℕ) * (1 / 288 : ℝ)) * (1 / 64) / (3 - 1).factorial) /
        (4 * (1 / 64) * ((1 / (6 * (3 : ℕ) : ℝ)) ^ 3 * 1 / (4 * ((Nat.factorial 3 : ℕ) : ℝ) ^ 2))
          / 1) ∧
      21 / 10 * exp 1 ≤
        log (7 / 16 * (1 - (3 : ℕ) * (1 / (16 * (3 : ℕ) * (Nat.factorial 3)))) * (3 : ℕ) *
          (Nat.factorial 3) * (6 * (3 : ℕ)) ^ 3) :=
  ⟨threshold_ratio 3 1 (by norm_num) le_rfl one_pos one_pos (by norm_num),
    L_ge 3 le_rfl le_rfl⟩

end KCliqueCount
