import Mathlib

/-!
# Scalar and counting steps for certifying the completely depolarizing channel from Choi states

Notation of the README of `depolarizing-channel-certification-choi`: `d = d_in`, `o = d_out`, `x_j = 2^{-j}`
is the level of a dyadic class of eigenvalues of `A = ρ^{1/2}`, `r_j` its size, `η₀` the block mass.

Upper bound.
* `level_card`: `√r_j ≤ 2/x_j` (that is `2^j ≥ √r_j/2`), since the squared eigenvalues sum to at most `1`.
* `frob_F`, `frob_S`: the two lower bounds (F) and (S) of Step 2.
* `min_le_cube`: `min(A/r, √r B) ≤ X` whenever `X³ = A B²`; with `bookkeeping` this gives the worst case
  `r = d^{1/3}` of Step 4, and with `extra_le_main_iff` the comparison of the last term.
* `freedman_exponent`, `variance_sum`: the numbers of the null bound of Lemma 3.

Lower bound.
* `log_mgf_bound`: `∏_{a,b} (1 − θ² c_a c_b)^{−D/2} ≤ exp(κ s²)` in logarithmic form.
* `selberg_ratio`: the ratio of Selberg normalizations, `≤ exp(g r²/(β − g + 1))` for integer `g ≤ β`.
* `tail_constants`: with `g = ⌈3β/4⌉` and `β ≥ 4r²`, `g r²/(β − g + 1) ≤ 3r² + 1`.
* `lb_balance`: at `r = d^{1/3}` the three constraints of Theorem 2 are `d^{8/3} o²`, `d^{5/3} o`, `d^{5/3} o`.
-/

open Real Finset

namespace DepolCert

variable {ι : Type*}

/-- A dyadic class of eigenvalues `a_i > x/2` with `Σ a_i² ≤ 1` has `√r ≤ 2/x`. -/
theorem level_card (S : Finset ι) (a : ι → ℝ) (x : ℝ) (hx : 0 < x)
    (h : ∀ i ∈ S, x / 2 < a i) (hsum : ∑ i ∈ S, a i ^ 2 ≤ 1) :
    √(S.card : ℝ) ≤ 2 / x := by
  have h1 : ∑ i ∈ S, (x / 2) ^ 2 ≤ ∑ i ∈ S, a i ^ 2 :=
    sum_le_sum fun i hi => pow_le_pow_left₀ (by positivity) (h i hi).le 2
  rw [sum_const, nsmul_eq_mul] at h1
  have hc : (S.card : ℝ) ≤ (2 / x) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]; nlinarith
  calc √(S.card : ℝ) ≤ √((2 / x) ^ 2) := sqrt_le_sqrt hc
    _ = 2 / x := sqrt_sq (by positivity)

/-- (F): from `d x_j x_l ‖B‖_1 ≥ η₀`, `‖B‖_F² ≥ ‖B‖_1²/(r_j o)` and `√r ≤ 2/x` for both levels,
`‖B‖_F² ≥ η₀² r_l/(16 d² o)`. -/
theorem frob_F {d o xj xl rj rl T1 F2 η₀ : ℝ} (hd : 0 < d) (ho : 0 < o) (hxj : 0 < xj)
    (hxl : 0 < xl) (hrj : 0 < rj) (hrl : 0 ≤ rl) (hη : 0 ≤ η₀)
    (hT : η₀ ≤ d * xj * xl * T1) (hF : T1 ^ 2 / (rj * o) ≤ F2)
    (hcj : √rj ≤ 2 / xj) (hcl : √rl ≤ 2 / xl) :
    η₀ ^ 2 * rl / (16 * d ^ 2 * o) ≤ F2 := by
  -- r ≤ 4/x²
  have sj : rj * xj ^ 2 ≤ 4 := by
    have := pow_le_pow_left₀ (sqrt_nonneg _) hcj 2
    rw [sq_sqrt hrj.le, div_pow, le_div_iff₀ (by positivity)] at this; linarith
  have sl : rl * xl ^ 2 ≤ 4 := by
    have := pow_le_pow_left₀ (sqrt_nonneg _) hcl 2
    rw [sq_sqrt hrl, div_pow, le_div_iff₀ (by positivity)] at this; linarith
  have hT2 : η₀ ^ 2 ≤ (d * xj * xl * T1) ^ 2 := pow_le_pow_left₀ hη hT 2
  refine le_trans ?_ hF
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  -- η₀² r_l r_j o ≤ 16 d² o T1² follows from η₀² ≤ d² x_j² x_l² T1² and r_j x_j² r_l x_l² ≤ 16
  have hp : rj * xj ^ 2 * (rl * xl ^ 2) ≤ 16 := by nlinarith [mul_nonneg hrj.le (sq_nonneg xj)]
  have hT0 : 0 ≤ T1 ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hT2 (mul_nonneg (mul_nonneg hrl hrj.le) ho.le),
    mul_le_mul_of_nonneg_right hp (mul_nonneg (mul_nonneg (sq_nonneg d) hT0) ho.le)]

/-- (S): the hit state has `‖X_Q‖_F² ≥ 2 (d/k)² ‖B‖_F² ≥ η₀² r_l/(8 k² o)`. -/
theorem frob_S {d o k rl F2 η₀ XQ : ℝ} (hd : 0 < d) (ho : 0 < o) (hk : 0 < k)
    (hB : η₀ ^ 2 * rl / (16 * d ^ 2 * o) ≤ F2) (hX : 2 * (d / k) ^ 2 * F2 ≤ XQ) :
    η₀ ^ 2 * rl / (8 * k ^ 2 * o) ≤ XQ := by
  refine le_trans ?_ hX
  have : η₀ ^ 2 * rl / (8 * k ^ 2 * o) = 2 * (d / k) ^ 2 * (η₀ ^ 2 * rl / (16 * d ^ 2 * o)) := by
    field_simp; ring
  rw [this]
  exact mul_le_mul_of_nonneg_left hB (by positivity)

/-- `min(A/r, √r B) ≤ X` whenever `X³ = A B²` (all positive). -/
theorem min_le_cube {A B r X : ℝ} (hB : 0 < B) (hr : 0 < r) (hX : 0 < X)
    (hcube : X ^ 3 = A * B ^ 2) : min (A / r) (√r * B) ≤ X := by
  by_cases h : A / r ≤ X
  · exact (min_le_left _ _).trans h
  · push Not at h
    apply (min_le_right _ _).trans
    have hr' : r < A / X := by
      rw [lt_div_iff₀ hX]; have := (lt_div_iff₀ hr).mp h; linarith [mul_comm X r]
    -- (√r B)² = r B² < A B²/X = X²
    have hsq : (√r * B) ^ 2 ≤ X ^ 2 := by
      rw [mul_pow, sq_sqrt hr.le]
      have : A / X * B ^ 2 = X ^ 2 := by
        field_simp; nlinarith [hcube]
      nlinarith [mul_lt_mul_of_pos_right hr' (by positivity : (0 : ℝ) < B ^ 2)]
    exact (pow_le_pow_iff_left₀ (by positivity) hX.le two_ne_zero).mp hsq

/-- The worst case of Step 4: with `d = y⁶` (so `d² = y¹²`, `d^{3/2} = y⁹`), the cheaper of the two
tests costs at most `d^{5/3} o = y¹⁰ o`, for every level size `r`. -/
theorem bookkeeping {y o r : ℝ} (hy : 0 < y) (ho : 0 < o) (hr : 0 < r) :
    min (y ^ 12 * o / r) (√r * (y ^ 9 * o)) ≤ y ^ 10 * o :=
  min_le_cube (by positivity) hr (by positivity) (by ring)

/-- The last term of Theorem 1 is below the first exactly when `d ε² ≤ o`:
`X³ = d⁶ o²/ε⁴` (`X = d² o^{2/3}/ε^{4/3}`) and `Y³ = d⁵ o³/ε⁶` (`Y = d^{5/3} o/ε²`). -/
theorem extra_le_main_iff {d o ε X Y : ℝ} (hd : 0 < d) (ho : 0 < o) (hε : 0 < ε) (hX : 0 < X)
    (hY : 0 < Y) (hXc : X ^ 3 = d ^ 6 * o ^ 2 / ε ^ 4) (hYc : Y ^ 3 = d ^ 5 * o ^ 3 / ε ^ 6) :
    X ≤ Y ↔ d * ε ^ 2 ≤ o := by
  rw [← pow_le_pow_iff_left₀ hX.le hY.le (by norm_num : (3 : ℕ) ≠ 0), hXc, hYc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  constructor
  · intro h
    have : d ^ 5 * o ^ 2 * ε ^ 4 * (d * ε ^ 2) ≤ d ^ 5 * o ^ 2 * ε ^ 4 * o := by
      nlinarith [h]
    exact le_of_mul_le_mul_left this (by positivity)
  · intro h
    nlinarith [mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ d ^ 5 * o ^ 2 * ε ^ 4)]

/-- Lemma 3, null bound: with `x = 2m√t + 8mt/K + 2bt` and `v = m²/2 + 2mx/K`,
`x² ≥ 2t(v + bx)`, so the Freedman bound `exp(−x²/(2(v + bx)))` is at most `e^{−t}`. -/
theorem freedman_exponent {m t K b : ℝ} (hm : 0 < m) (ht : 0 < t) (hK : 0 < K) (hb : 0 ≤ b) :
    let x := 2 * m * √t + 8 * m * t / K + 2 * b * t
    let v := m ^ 2 / 2 + 2 * m * x / K
    2 * t * (v + b * x) ≤ x ^ 2 ∧ exp (-(x ^ 2 / (2 * (v + b * x)))) ≤ exp (-t) := by
  intro x v
  have hu := sq_sqrt ht.le
  have hu0 : 0 < √t := sqrt_pos.mpr ht
  have hmK : 0 ≤ m * t / K := by positivity
  have hx0 : 2 * m * √t ≤ x := by
    show 2 * m * √t ≤ 2 * m * √t + 8 * m * t / K + 2 * b * t
    have : 0 ≤ 8 * m * t / K := by positivity
    have : 0 ≤ 2 * b * t := by positivity
    linarith
  have hxc : 2 * m * √t ≤ x - (4 * m * t / K + 2 * b * t) := by
    show 2 * m * √t ≤ 2 * m * √t + 8 * m * t / K + 2 * b * t - (4 * m * t / K + 2 * b * t)
    have : 8 * m * t / K = 2 * (4 * m * t / K) := by ring
    have : 0 ≤ 4 * m * t / K := by positivity
    linarith
  have key : 2 * t * (v + b * x) ≤ x ^ 2 := by
    have e1 : 2 * t * (v + b * x) = t * m ^ 2 + (4 * m * t / K + 2 * b * t) * x := by
      show 2 * t * (m ^ 2 / 2 + 2 * m * x / K + b * x) = _; ring
    rw [e1]
    have h2 : (2 * m * √t) * (2 * m * √t) ≤ x * (x - (4 * m * t / K + 2 * b * t)) :=
      mul_le_mul hx0 hxc (by positivity) (le_trans (by positivity) hx0)
    nlinarith [h2, hu]
  refine ⟨key, exp_le_exp.mpr ?_⟩
  have hv : 0 < v + b * x := by
    show 0 < m ^ 2 / 2 + 2 * m * x / K + b * x
    have : 0 ≤ x := le_trans (by positivity) hx0
    have : 0 ≤ 2 * m * x / K := by positivity
    nlinarith [mul_nonneg hb (le_trans (by positivity) hx0)]
  rw [neg_le_neg_iff, le_div_iff₀ (by positivity)]
  linarith

/-- Lemma 3: the conditional variances `(k − 1) + 2x/K`, summed over `k = 1, …, m`, give at most
`v = m²/2 + 2mx/K`. -/
theorem variance_sum (m : ℕ) {x K : ℝ} :
    ∑ k ∈ range m, ((k : ℝ) + 2 * x / K) ≤ (m : ℝ) ^ 2 / 2 + 2 * m * x / K := by
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  have h := Finset.sum_range_id_mul_two m
  have : (∑ k ∈ range m, (k : ℝ)) = ((m * (m - 1) : ℕ) : ℝ) / 2 := by
    rw [← h]; push_cast; ring
  rw [this]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have : ((m * (m - 1) : ℕ) : ℝ) = m * (m - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hm]; simp
    rw [this]
    have e : (m : ℝ) * (m - 1) / 2 + m * (2 * x / K) = m ^ 2 / 2 + 2 * m * x / K - m / 2 := by ring
    rw [e]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- Theorem 2, step (ii): for `c_a ∈ [0, 1]` and `θ² < 1`,
`Σ_{a,b} −(D/2) log(1 − θ² c_a c_b) ≤ κ (Σ c_a)²` with `κ = D θ²/(2(1 − θ²))`. -/
theorem log_mgf_bound (S : Finset ι) (c : ι → ℝ) {θ D : ℝ} (hD : 0 ≤ D) (hθ : θ ^ 2 < 1)
    (hc : ∀ a ∈ S, 0 ≤ c a ∧ c a ≤ 1) :
    ∑ a ∈ S, ∑ b ∈ S, -(D / 2) * log (1 - θ ^ 2 * c a * c b) ≤
      D * θ ^ 2 / (2 * (1 - θ ^ 2)) * (∑ a ∈ S, c a) ^ 2 := by
  have h1 : 0 < 1 - θ ^ 2 := by linarith
  rw [pow_two (∑ a ∈ S, c a), sum_mul_sum, mul_sum]
  refine sum_le_sum fun a ha => ?_
  rw [mul_sum]
  refine sum_le_sum fun b hb => ?_
  obtain ⟨ca0, ca1⟩ := hc a ha
  obtain ⟨cb0, cb1⟩ := hc b hb
  set z := θ ^ 2 * c a * c b
  have hz0 : 0 ≤ z := by positivity
  have hcc : c a * c b ≤ 1 := by nlinarith
  have hz1 : z ≤ θ ^ 2 := by
    show θ ^ 2 * c a * c b ≤ θ ^ 2
    nlinarith [sq_nonneg θ]
  have hpos : 0 < 1 - z := by linarith
  -- −log(1 − z) = log(1/(1 − z)) ≤ 1/(1 − z) − 1 = z/(1 − z) ≤ z/(1 − θ²)
  have hlog : -log (1 - z) ≤ z / (1 - θ ^ 2) := by
    have := log_le_sub_one_of_pos (by positivity : 0 < 1 / (1 - z))
    rw [one_div, log_inv] at this
    have h2 : (1 - z)⁻¹ - 1 ≤ z / (1 - θ ^ 2) := by
      rw [inv_eq_one_div, div_sub_one hpos.ne', div_le_div_iff₀ hpos h1]
      nlinarith
    linarith
  have : -(D / 2) * log (1 - z) = D / 2 * -log (1 - z) := by ring
  rw [this]
  calc D / 2 * -log (1 - z) ≤ D / 2 * (z / (1 - θ ^ 2)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = D * θ ^ 2 / (2 * (1 - θ ^ 2)) * (c a * c b) := by
        simp only [z]; field_simp

/-- One factor of the Selberg ratio: `(y + g + r)! y! ≤ (y + g)! (y + r)! exp(g r/(y + 1))`. -/
theorem factorial_ratio (y r g : ℕ) :
    ((y + g + r).factorial : ℝ) * y.factorial ≤
      (y + g).factorial * (y + r).factorial * exp (g * r / (y + 1)) := by
  induction g with
  | zero => simp; exact (mul_comm _ _).le
  | succ g ih =>
    have hy : (0 : ℝ) < y + 1 := by positivity
    -- the new factor (y + g + r + 1)/(y + g + 1) is at most exp(r/(y + 1))
    have hstep : ((y + g + r + 1 : ℕ) : ℝ) ≤ ((y + g + 1 : ℕ) : ℝ) * exp (r / (y + 1)) := by
      have h1 : (1 : ℝ) + r / (y + 1) ≤ exp (r / (y + 1)) := by
        have := add_one_le_exp (r / (y + 1 : ℝ)); linarith
      have h2 : ((y + g + r + 1 : ℕ) : ℝ) ≤ ((y + g + 1 : ℕ) : ℝ) * (1 + r / (y + 1)) := by
        push_cast
        rw [mul_add, mul_one, mul_div_assoc']
        have : (r : ℝ) ≤ (y + g + 1) * r / (y + 1) := by
          rw [le_div_iff₀ hy]; nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g),
            (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
        linarith
      exact h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    have e1 : (y + (g + 1) + r).factorial = (y + g + r + 1) * (y + g + r).factorial := by
      rw [show y + (g + 1) + r = (y + g + r) + 1 by ring, Nat.factorial_succ]
    have e2 : (y + (g + 1)).factorial = (y + g + 1) * (y + g).factorial := by
      rw [show y + (g + 1) = (y + g) + 1 by ring, Nat.factorial_succ]
    rw [e1, e2]
    push_cast
    have hexp : exp (((g : ℝ) + 1) * r / (y + 1)) = exp (g * r / (y + 1)) * exp (r / (y + 1)) := by
      rw [← exp_add]; congr 1; ring
    rw [hexp]
    have hf0 : (0 : ℝ) ≤ (y + g + r).factorial * y.factorial := by positivity
    calc ((y : ℝ) + g + r + 1) * (y + g + r).factorial * y.factorial
        = ((y + g + r + 1 : ℕ) : ℝ) * ((y + g + r).factorial * y.factorial) := by push_cast; ring
      _ ≤ (((y + g + 1 : ℕ) : ℝ) * exp (r / (y + 1))) *
            ((y + g).factorial * (y + r).factorial * exp (g * r / (y + 1))) :=
          mul_le_mul hstep ih hf0 (by positivity)
      _ = _ := by push_cast; ring

/-- The Selberg ratio of step (iii), for integer `g` and `β = y₀ + g`:
`∏_{j<r} [(β − g + j)! (β + r + j)!]/[(β + j)! (β − g + r + j)!] ≤ exp(g r²/(β − g + 1))`. -/
theorem selberg_ratio (y₀ g r : ℕ) :
    ∏ j ∈ range r, (((y₀ + j).factorial : ℝ) * (y₀ + g + r + j).factorial /
      ((y₀ + g + j).factorial * (y₀ + r + j).factorial)) ≤ exp (g * r ^ 2 / (y₀ + 1)) := by
  have hfac : ∀ j ∈ range r, ((y₀ + j).factorial : ℝ) * (y₀ + g + r + j).factorial /
      ((y₀ + g + j).factorial * (y₀ + r + j).factorial) ≤ exp (g * r / (y₀ + 1)) := by
    intro j _
    have h := factorial_ratio (y₀ + j) r g
    rw [show y₀ + j + g + r = y₀ + g + r + j by ring, show y₀ + j + g = y₀ + g + j by ring,
      show y₀ + j + r = y₀ + r + j by ring] at h
    rw [div_le_iff₀ (by positivity)]
    have hmono : exp (g * r / ((y₀ + j : ℕ) + 1 : ℝ)) ≤ exp (g * r / (y₀ + 1)) := by
      apply exp_le_exp.mpr
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    calc ((y₀ + j).factorial : ℝ) * (y₀ + g + r + j).factorial
        = (y₀ + g + r + j).factorial * (y₀ + j).factorial := by ring
      _ ≤ (y₀ + g + j).factorial * (y₀ + r + j).factorial * exp (g * r / ((y₀ + j : ℕ) + 1 : ℝ)) := h
      _ ≤ (y₀ + g + j).factorial * (y₀ + r + j).factorial * exp (g * r / (y₀ + 1)) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = _ := by ring
  calc ∏ j ∈ range r, (((y₀ + j).factorial : ℝ) * (y₀ + g + r + j).factorial /
        ((y₀ + g + j).factorial * (y₀ + r + j).factorial))
      ≤ ∏ _j ∈ range r, exp (g * r / (y₀ + 1)) :=
        prod_le_prod₀ (fun j _ => by positivity) hfac
    _ = exp (g * r ^ 2 / (y₀ + 1)) := by
        rw [prod_const, card_range, ← exp_nat_mul]; congr 1; ring

/-- Constants of step (iii): with `g ≤ 3β/4 + 1`, `g ≤ β` and `β ≥ 4r²` (for `g = ⌈3β/4⌉`),
`g r²/(β − g + 1) ≤ 3r² + 1`. -/
theorem tail_constants {β g r : ℝ} (hg2 : g ≤ 3 * β / 4 + 1) (hgb : g ≤ β) (hβ : 4 * r ^ 2 ≤ β) :
    g * r ^ 2 / (β - g + 1) ≤ 3 * r ^ 2 + 1 := by
  have hden : β / 4 ≤ β - g + 1 := by linarith
  have hden0 : 0 < β - g + 1 := by linarith
  rw [div_le_iff₀ hden0]
  -- g r² ≤ (3β/4 + 1) r² ≤ (3r² + 1)(β/4) ≤ (3r² + 1)(β − g + 1)
  nlinarith [mul_le_mul_of_nonneg_right hg2 (sq_nonneg r),
    mul_le_mul_of_nonneg_left hden (by positivity : (0 : ℝ) ≤ 3 * r ^ 2 + 1)]

/-- At `r = d^{1/3}` (`d = y⁶`, `r = y²`, `√r = y`) the three constraints of Theorem 2,
`r d o²`, `√r d^{3/2} o` and `d² o/r`, are `y⁸ o²`, `y¹⁰ o` and `y¹⁰ o`. -/
theorem lb_balance {y o : ℝ} (hy : 0 < y) :
    y ^ 2 * y ^ 6 * o ^ 2 = y ^ 8 * o ^ 2 ∧ y * y ^ 9 * o = y ^ 10 * o ∧
      (y ^ 6) ^ 2 * o / y ^ 2 = y ^ 10 * o := by
  refine ⟨by ring, by ring, ?_⟩
  rw [div_eq_iff (by positivity)]; ring

/-! ## Non-vacuity -/

/-- `min_le_cube` is attained at the balancing point `r = A/X`. -/
theorem min_le_cube_tight : min ((8 : ℝ) / 4) (√4 * 1) = 2 ∧ (2 : ℝ) ^ 3 = 8 * 1 ^ 2 := by
  have : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  rw [this]; norm_num

/-- The Freedman step has content: with `x = m√t` in place of the stated `x` the inequality fails
(`m = t = K = 1`, `b = 0`). -/
theorem freedman_content :
    let x := (1 * √1 : ℝ)
    let v := (1 : ℝ) ^ 2 / 2 + 2 * 1 * x / 1
    ¬ (2 * 1 * (v + 0 * x) ≤ x ^ 2) := by
  intro x v
  simp only [x, v, sqrt_one]
  norm_num

/-- The Selberg ratio bound is not trivial: for `y₀ = 0`, `g = r = 1` the ratio is `2`, which exceeds
`exp(1/2)` but not the bound `exp(1)`. -/
theorem selberg_content :
    ∏ j ∈ range 1, (((0 + j).factorial : ℝ) * (0 + 1 + 1 + j).factorial /
      ((0 + 1 + j).factorial * (0 + 1 + j).factorial)) = 2 ∧ exp (1 / 2) < 2 ∧ 2 ≤ exp 1 := by
  refine ⟨by simp [Nat.factorial], ?_, ?_⟩
  · have := exp_one_lt_d9
    have h : exp (1 / 2) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
    nlinarith [exp_pos (1 / 2)]
  · have := exp_one_gt_d9; linarith

/-- The hypotheses of `tail_constants` hold for `β = 400`, `r = 10`, `g = 300 = ⌈3β/4⌉`, and the
bound `3r² + 1 = 301` is then within a factor `1.02` of `g r²/(β − g + 1) = 30000/101`. -/
theorem tail_constants_sat : (300 : ℝ) ≤ 3 * 400 / 4 + 1 ∧ (300 : ℝ) ≤ 400 ∧
    4 * (10 : ℝ) ^ 2 ≤ 400 ∧ 301 ≤ 1.02 * (300 * 10 ^ 2 / (400 - 300 + 1) : ℝ) := by norm_num

/-- The hypotheses of `frob_F` can hold together, with equality in the conclusion
(`d = o = 1`, `x_j = x_l = 1`, `r_j = r_l = 4`, `‖B‖_1 = η₀ = 1`, `‖B‖_F² = 1/4`). -/
theorem frob_F_sat : (1 : ℝ) ≤ 1 * 1 * 1 * 1 ∧ (1 : ℝ) ^ 2 / (4 * 1) ≤ 1 / 4 ∧
    √(4 : ℝ) ≤ 2 / 1 ∧ (1 : ℝ) ^ 2 * 4 / (16 * 1 ^ 2 * 1) = 1 / 4 := by
  have : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  rw [this]; norm_num

end DepolCert
