import Mathlib

/-!
# Approximate k-clique counting: the inequalities behind Lemmas 1 to 5 and Theorems 1 and 3

The estimator of the k-clique counting algorithm is analysed through a few finite
inequalities. This file checks them.

* Repetitions: with `D ≥ θ > 0` and `r = ⌈D/θ⌉`, `D/r ≤ θ` and `r/D ≤ 2/θ`
  (`D_div_r_le`, `r_div_D_le`).
* Lemma 1: one trial has mean `f(T)` (`trial_mean`).
* Lemma 2: the second moment of a mean of `r` copies (`mean_of_copies_le`, `second_moment_step`),
  and the unrolled bound `E[F(T)²] ≤ (j+1) L^j f(T)` over any tree of chains of height `j`
  (`second_moment_unroll`, `second_moment_bound`, with `geomSum_le`).
* Lemma 3: the averaging step over the first neighbour (`lemma3_avg`) and the constants for
  `θ = √m̄` (`phi_div_theta_le`, `rho_le`, `M_le`).
* Lemma 4: the recursions `a_i`, `b_i` with `a_i ≤ (ρ+1)^i` and `b_i ≤ (ρ+2)^(2i)`
  (`aSeq_le`, `bSeq_le`, `Qv_const`), and `E_w[r²] ≤ 18` (`mean_r_sq_le`).
* Lemma 5: `(2/θ)^j f(T) ≤ M^j` (`mu_le_M_pow`).
* Fact 1 and the heavy counts of Theorem 1: Markov counting (`card_gt_mul_le_sum`,
  `fact1_count`, `heavy_count`), the k-cliques inside a vertex set (`cliques_inside_le`),
  the all-heavy clique bound of step (iii) (`allHeavy_small`) and the degree-heavy weight of
  step (ii) (`degHeavy_weight`).
* Theorem 3(a) against Theorem 1: the squared lower-bound term times `k^(k-2)` is the squared
  upper-bound term (`lb_sq_mul`), and the minimum is the first term when `C ≥ (√m/k)^(k-2)`
  (`lb_le_sqrt_m`).
* Non-vacuity: `unroll_instance`, `mean_r_sq_instance`, `allHeavy_instance`,
  `degHeavy_instance`, `cliques_inside_instance`.
-/

namespace KCliqueCount

open Finset

/-! ## Repetitions -/

/-- With `D ≥ θ > 0` and `r = ⌈D/θ⌉`, `D / r ≤ θ`. -/
theorem D_div_r_le {θ D : ℝ} (hθ : 0 < θ) (hD : θ ≤ D) : D / (⌈D / θ⌉₊ : ℝ) ≤ θ := by
  have hx : D / θ ≤ (⌈D / θ⌉₊ : ℝ) := Nat.le_ceil _
  have hpos : (0 : ℝ) < ⌈D / θ⌉₊ := lt_of_lt_of_le (div_pos (hθ.trans_le hD) hθ) hx
  rw [div_le_iff₀ hpos]
  calc D = D / θ * θ := (div_mul_cancel₀ D hθ.ne').symm
    _ ≤ (⌈D / θ⌉₊ : ℝ) * θ := mul_le_mul_of_nonneg_right hx hθ.le
    _ = θ * ⌈D / θ⌉₊ := mul_comm _ _

/-- With `D ≥ θ > 0` and `r = ⌈D/θ⌉`, `r / D ≤ 2/θ`. -/
theorem r_div_D_le {θ D : ℝ} (hθ : 0 < θ) (hD : θ ≤ D) : (⌈D / θ⌉₊ : ℝ) / D ≤ 2 / θ := by
  have hDpos : 0 < D := hθ.trans_le hD
  have h1 : 1 ≤ D / θ := by rw [le_div_iff₀ hθ]; linarith
  have h2 : (⌈D / θ⌉₊ : ℝ) < D / θ + 1 := Nat.ceil_lt_add_one (by linarith)
  have h3 : (⌈D / θ⌉₊ : ℝ) ≤ 2 * (D / θ) := by linarith
  rw [div_le_div_iff₀ hDpos hθ]
  calc (⌈D / θ⌉₊ : ℝ) * θ ≤ 2 * (D / θ) * θ := mul_le_mul_of_nonneg_right h3 hθ.le
    _ = 2 * D := by field_simp

/-! ## Lemma 1 -/

/-- One trial hits each valid extension `x` with probability `1/D` and then returns `D · f(Tx)`,
so its mean is `Σ_x f(Tx)`. -/
theorem trial_mean {ι : Type*} (V : Finset ι) (f : ι → ℝ) {D : ℝ} (hD : D ≠ 0) :
    ∑ x ∈ V, (1 / D) * (D * f x) = ∑ x ∈ V, f x := by
  apply sum_congr rfl; intro x _; field_simp

/-! ## Lemma 2 -/

/-- The mean of `r ≥ 1` independent copies of `Y` has second moment
`E[Y²]/r + (1 - 1/r) E[Y]²`, which is at most `E[Y²]/r + E[Y]²`. -/
theorem mean_of_copies_le {r b μ : ℝ} (hr : 1 ≤ r) :
    b / r + (1 - 1 / r) * μ ^ 2 ≤ b / r + μ ^ 2 := by
  have : 0 ≤ 1 / r := by positivity
  nlinarith [sq_nonneg μ]

/-- The step of Lemma 2: with `E[Y²] = D · S` and `D/r ≤ θ`,
`E[F²] ≤ f² + θ S`. -/
theorem second_moment_step {r D S θ μ : ℝ} (hr : 1 ≤ r) (hS : 0 ≤ S) (hDr : D / r ≤ θ) :
    D * S / r + (1 - 1 / r) * μ ^ 2 ≤ μ ^ 2 + θ * S := by
  have h1 := mean_of_copies_le (b := D * S) (μ := μ) hr
  have h2 : D * S / r = D / r * S := by ring
  have h3 : D / r * S ≤ θ * S := mul_le_mul_of_nonneg_right hDr hS
  linarith

/-- The weighted geometric sum `Σ_{i ≤ j} θ^i Φ^(j-i)`. -/
noncomputable def geomSum (θ Φ : ℝ) (j : ℕ) : ℝ := ∑ i ∈ range (j + 1), θ ^ i * Φ ^ (j - i)

theorem geomSum_zero (θ Φ : ℝ) : geomSum θ Φ 0 = 1 := by simp [geomSum]

theorem geomSum_succ (θ Φ : ℝ) (j : ℕ) :
    geomSum θ Φ (j + 1) = Φ ^ (j + 1) + θ * geomSum θ Φ j := by
  unfold geomSum
  rw [sum_range_succ', mul_sum, add_comm]
  congr 1
  · simp
  · apply sum_congr rfl; intro i _
    rw [Nat.add_sub_add_right, pow_succ]; ring

/-- Each of the `j+1` terms is at most `L^j` with `L = max θ Φ`. -/
theorem geomSum_le {θ Φ : ℝ} (hθ : 0 ≤ θ) (hΦ : 0 ≤ Φ) (j : ℕ) :
    geomSum θ Φ j ≤ (j + 1) * (max θ Φ) ^ j := by
  unfold geomSum
  calc ∑ i ∈ range (j + 1), θ ^ i * Φ ^ (j - i) ≤ ∑ _i ∈ range (j + 1), (max θ Φ) ^ j := by
        apply sum_le_sum; intro i hi
        have hij : i ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hi)
        calc θ ^ i * Φ ^ (j - i) ≤ (max θ Φ) ^ i * (max θ Φ) ^ (j - i) :=
              mul_le_mul (pow_le_pow_left₀ hθ (le_max_left _ _) _)
                (pow_le_pow_left₀ hΦ (le_max_right _ _) _) (pow_nonneg hΦ _)
                (pow_nonneg (le_trans hθ (le_max_left _ _)) _)
          _ = (max θ Φ) ^ j := by rw [← pow_add, Nat.add_sub_cancel' hij]
    _ = (j + 1) * (max θ Φ) ^ j := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- Lemma 2, unrolled. A tree of chains: `ch T` are the one-vertex extensions of `T`, `ht T` is
the number of vertices still missing (`k - |T|`), `f T` the number of completions and `g T` the
second moment of the estimator. If `f` is additive over extensions, `f T ≤ Φ^(ht T)`, and the
one-level step `g T ≤ f(T)² + θ Σ_x g(Tx)` holds, then `g T ≤ (Σ_{i ≤ j} θ^i Φ^(j-i)) f T`
with `j = ht T`. -/
theorem second_moment_unroll {α : Type*} (ch : α → Finset α) (ht : α → ℕ) (f g : α → ℝ)
    {θ Φ : ℝ} (hθ : 0 ≤ θ)
    (hch : ∀ T, ∀ x ∈ ch T, ht x + 1 = ht T)
    (hf0 : ∀ T, 0 ≤ f T) (hfΦ : ∀ T, f T ≤ Φ ^ ht T)
    (hsum : ∀ T, 0 < ht T → f T = ∑ x ∈ ch T, f x)
    (hg : ∀ T, g T ≤ f T ^ 2 + θ * ∑ x ∈ ch T, g x) :
    ∀ T, g T ≤ geomSum θ Φ (ht T) * f T := by
  have key : ∀ j, ∀ T, ht T = j → g T ≤ geomSum θ Φ j * f T := by
    intro j
    induction j with
    | zero =>
      intro T hT
      have hempty : ch T = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx; have := hch T x hx; omega
      have h1 : f T ≤ 1 := by simpa [hT] using hfΦ T
      have hgT := hg T
      rw [hempty, sum_empty, mul_zero, add_zero] at hgT
      rw [geomSum_zero, one_mul]
      have : f T ^ 2 ≤ f T := by rw [sq]; exact mul_le_of_le_one_left (hf0 T) h1
      linarith
    | succ j ih =>
      intro T hT
      have hS : ∑ x ∈ ch T, g x ≤ geomSum θ Φ j * f T := by
        rw [hsum T (by omega), mul_sum]
        apply sum_le_sum
        intro x hx
        exact ih x (by have := hch T x hx; omega)
      have hf2 : f T ^ 2 ≤ Φ ^ (j + 1) * f T := by
        have := hfΦ T; rw [hT] at this
        rw [sq]; exact mul_le_mul_of_nonneg_right this (hf0 T)
      rw [geomSum_succ]
      calc g T ≤ f T ^ 2 + θ * ∑ x ∈ ch T, g x := hg T
        _ ≤ Φ ^ (j + 1) * f T + θ * (geomSum θ Φ j * f T) := by gcongr
        _ = (Φ ^ (j + 1) + θ * geomSum θ Φ j) * f T := by ring
  exact fun T => key _ T rfl

/-- Lemma 2: `E[F(T)²] ≤ (k - |T| + 1) L^(k-|T|) f(T)` with `L = max θ Φ`. -/
theorem second_moment_bound {α : Type*} (ch : α → Finset α) (ht : α → ℕ) (f g : α → ℝ)
    {θ Φ : ℝ} (hθ : 0 ≤ θ) (hΦ : 0 ≤ Φ)
    (hch : ∀ T, ∀ x ∈ ch T, ht x + 1 = ht T)
    (hf0 : ∀ T, 0 ≤ f T) (hfΦ : ∀ T, f T ≤ Φ ^ ht T)
    (hsum : ∀ T, 0 < ht T → f T = ∑ x ∈ ch T, f x)
    (hg : ∀ T, g T ≤ f T ^ 2 + θ * ∑ x ∈ ch T, g x) (T : α) :
    g T ≤ (ht T + 1) * (max θ Φ) ^ ht T * f T :=
  (second_moment_unroll ch ht f g hθ hch hf0 hfΦ hsum hg T).trans
    (mul_le_mul_of_nonneg_right (geomSum_le hθ hΦ _) (hf0 T))

/-- A path of chains, with `θ = Φ = 1`, `f = 1` and `g n = n + 1`, satisfies all hypotheses of
Lemma 2 and attains the bound with equality. -/
theorem unroll_instance :
    (∀ T, ∀ x ∈ (fun n : ℕ => if n = 0 then (∅ : Finset ℕ) else {n - 1}) T, x + 1 = T) ∧
    (∀ T : ℕ, (1 : ℝ) ≤ 1 ^ T) ∧
    (∀ T : ℕ, 0 < T → (1 : ℝ) =
      ∑ _x ∈ (fun n : ℕ => if n = 0 then (∅ : Finset ℕ) else {n - 1}) T, (1 : ℝ)) ∧
    (∀ T : ℕ, ((T : ℝ) + 1) ≤ 1 ^ 2 + 1 *
      ∑ x ∈ (fun n : ℕ => if n = 0 then (∅ : Finset ℕ) else {n - 1}) T, ((x : ℝ) + 1)) ∧
    (∀ T : ℕ, geomSum 1 1 T * 1 = (T : ℝ) + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T x hx
    by_cases h : T = 0
    · simp [h] at hx
    · simp [h] at hx; omega
  · intro T; simp
  · intro T hT; simp [Nat.pos_iff_ne_zero.mp hT]
  · intro T
    by_cases h : T = 0
    · simp [h]
    · simp only [h, ite_false, sum_singleton]
      have : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h)]; simp
      rw [this]; ring_nf; rfl
  · intro T; simp [geomSum]

/-! ## Lemma 3 -/

/-- Lemma 3: `E[X_v²] = (1/d_v) Σ_w d_v² E[F((v,w))²] ≤ B d_v c_v` whenever each
`E[F((v,w))²] ≤ B f((v,w))` and `Σ_w f((v,w)) = c_v`. -/
theorem lemma3_avg {ι : Type*} (N : Finset ι) (fw gw : ι → ℝ) {d c B : ℝ} (hd : 0 < d)
    (hg : ∀ w ∈ N, gw w ≤ B * fw w) (hc : ∑ w ∈ N, fw w = c) :
    (1 / d) * ∑ w ∈ N, d ^ 2 * gw w ≤ B * d * c := by
  calc (1 / d) * ∑ w ∈ N, d ^ 2 * gw w = d * ∑ w ∈ N, gw w := by
        rw [← mul_sum]; field_simp
    _ ≤ d * ∑ w ∈ N, B * fw w := by
        gcongr with w hw; exact hg w hw
    _ = B * d * c := by rw [← mul_sum, hc]; ring

/-- For `θ = √m̄` with `m ≤ 4 m̄` and `Φ ≤ √(2m)`: `Φ/θ ≤ √8`. -/
theorem phi_div_theta_le {Φ m mb : ℝ} (hmb : 0 < mb) (hm : m ≤ 4 * mb)
    (hΦ : Φ ≤ Real.sqrt (2 * m)) : Φ / Real.sqrt mb ≤ Real.sqrt 8 := by
  have hs : 0 < Real.sqrt mb := Real.sqrt_pos.mpr hmb
  rw [div_le_iff₀ hs]
  calc Φ ≤ Real.sqrt (2 * m) := hΦ
    _ ≤ Real.sqrt (8 * mb) := Real.sqrt_le_sqrt (by linarith)
    _ = Real.sqrt 8 * Real.sqrt mb := Real.sqrt_mul (by norm_num) _

/-- `ρ = 1 + Φ/θ ≤ 1 + √8` for `θ = √m̄`. -/
theorem rho_le {Φ m mb : ℝ} (hmb : 0 < mb) (hm : m ≤ 4 * mb) (hΦ : Φ ≤ Real.sqrt (2 * m)) :
    1 + Φ / Real.sqrt mb ≤ 1 + Real.sqrt 8 := by
  linarith [phi_div_theta_le hmb hm hΦ]

/-- `M = 2 max(1, Φ/θ) ≤ 2√8` for `θ = √m̄`. -/
theorem M_le {Φ m mb : ℝ} (hmb : 0 < mb) (hm : m ≤ 4 * mb) (hΦ : Φ ≤ Real.sqrt (2 * m)) :
    2 * max 1 (Φ / Real.sqrt mb) ≤ 2 * Real.sqrt 8 := by
  have h1 : (1 : ℝ) ≤ Real.sqrt 8 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have := max_le h1 (phi_div_theta_le hmb hm hΦ)
  linarith

/-! ## Lemma 4 -/

/-- `a_0 = 0`, `a_{i+1} = 1 + ρ a_i`. -/
def aSeq (ρ : ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => 1 + ρ * aSeq ρ i

/-- `b_0 = 0`, `b_{i+1} = 2 + 2ρ b_i + a_{i+1}²`. -/
def bSeq (ρ : ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => 2 + 2 * ρ * bSeq ρ i + aSeq ρ (i + 1) ^ 2

theorem aSeq_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) : ∀ i, 0 ≤ aSeq ρ i
  | 0 => le_refl _
  | i + 1 => by
    have := aSeq_nonneg hρ i
    simp only [aSeq]; positivity

theorem aSeq_le {ρ : ℝ} (hρ : 0 ≤ ρ) : ∀ i, aSeq ρ i ≤ (ρ + 1) ^ i
  | 0 => by simp [aSeq]
  | i + 1 => by
    have ih := aSeq_le hρ i
    have h1 : (1 : ℝ) ≤ (ρ + 1) ^ i := one_le_pow₀ (by linarith)
    simp only [aSeq, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left ih hρ]

theorem bSeq_le {ρ : ℝ} (hρ : 0 ≤ ρ) : ∀ i, bSeq ρ i ≤ (ρ + 2) ^ (2 * i)
  | 0 => by simp [bSeq]
  | i + 1 => by
    have ih := bSeq_le hρ i
    have ha := aSeq_le hρ (i + 1)
    have ha0 := aSeq_nonneg hρ (i + 1)
    have hP1 : (1 : ℝ) ≤ (ρ + 2) ^ (2 * i) := one_le_pow₀ (by linarith)
    have hQ : (ρ + 1) ^ (2 * i) ≤ (ρ + 2) ^ (2 * i) :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    have hA : aSeq ρ (i + 1) ^ 2 ≤ (ρ + 1) ^ 2 * (ρ + 2) ^ (2 * i) := by
      calc aSeq ρ (i + 1) ^ 2 ≤ ((ρ + 1) ^ (i + 1)) ^ 2 := pow_le_pow_left₀ ha0 ha 2
        _ = (ρ + 1) ^ 2 * (ρ + 1) ^ (2 * i) := by rw [← pow_mul, ← pow_add]; ring_nf
        _ ≤ (ρ + 1) ^ 2 * (ρ + 2) ^ (2 * i) := by gcongr
    have hE : (ρ + 2) ^ (2 * (i + 1)) = (ρ + 2) ^ 2 * (ρ + 2) ^ (2 * i) := by
      rw [← pow_add]; ring_nf
    rw [hE]; simp only [bSeq]
    nlinarith [mul_le_mul_of_nonneg_left ih hρ]

/-- Lemma 4, the constant: with `ρ ≤ 1 + √8`, `E[Q_v²] ≤ 2 + 2 b_j · 18 ≤ 38 · 36^j`. -/
theorem Qv_const {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1 + Real.sqrt 8) (j : ℕ) :
    2 + 2 * bSeq ρ j * 18 ≤ 38 * 36 ^ j := by
  have h8 : Real.sqrt 8 ≤ 3 := by
    rw [show (3 : ℝ) = Real.sqrt 9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hb := bSeq_le hρ j
  have h36 : (ρ + 2) ^ (2 * j) ≤ 36 ^ j := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  have h1 : (1 : ℝ) ≤ 36 ^ j := one_le_pow₀ (by norm_num)
  nlinarith

/-- Lemma 4: `E_w[r((v,w))²] ≤ 18` when `r_w ≤ 1 + min(d_v, d_w)/θ`, `Σ_{w ∈ N(v)} d_w ≤ 2m`,
`|N(v)| = d_v` and `θ² = m̄ ≥ m/4`. -/
theorem mean_r_sq_le {ι : Type*} (N : Finset ι) (r dw : ι → ℝ) {dv θ m : ℝ} (hθ : 0 < θ)
    (hN : (N.card : ℝ) = dv) (hdv : 0 < dv)
    (hr0 : ∀ w ∈ N, 0 ≤ r w) (hr : ∀ w ∈ N, r w ≤ 1 + min dv (dw w) / θ)
    (hdw : ∀ w ∈ N, 0 ≤ dw w) (hsum : ∑ w ∈ N, dw w ≤ 2 * m) (hm : m ≤ 4 * θ ^ 2) :
    (1 / dv) * ∑ w ∈ N, r w ^ 2 ≤ 18 := by
  have hθ2 : 0 < θ ^ 2 := by positivity
  have hterm : ∀ w ∈ N, r w ^ 2 ≤ 2 + 2 * ((dv * dw w) / θ ^ 2) := by
    intro w hw
    have hy0 : 0 ≤ min dv (dw w) := le_min hdv.le (hdw w hw)
    have hy2 : (min dv (dw w)) ^ 2 ≤ dv * dw w := by
      rw [sq]; exact mul_le_mul (min_le_left _ _) (min_le_right _ _) hy0 hdv.le
    have h1 : r w ^ 2 ≤ (1 + min dv (dw w) / θ) ^ 2 := pow_le_pow_left₀ (hr0 w hw) (hr w hw) 2
    have h2 : (1 + min dv (dw w) / θ) ^ 2 ≤ 2 + 2 * (min dv (dw w) / θ) ^ 2 := by
      nlinarith [sq_nonneg (1 - min dv (dw w) / θ)]
    have h3 : (min dv (dw w) / θ) ^ 2 ≤ (dv * dw w) / θ ^ 2 := by
      rw [div_pow]; exact div_le_div_of_nonneg_right hy2 hθ2.le
    linarith
  have hsum2 : ∑ w ∈ N, (2 + 2 * ((dv * dw w) / θ ^ 2)) =
      2 * dv + 2 * (dv / θ ^ 2) * ∑ w ∈ N, dw w := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, hN, mul_sum]
    congr 1
    · ring
    · apply sum_congr rfl; intro w _; ring
  have hS : ∑ w ∈ N, r w ^ 2 ≤ 18 * dv := by
    calc ∑ w ∈ N, r w ^ 2 ≤ ∑ w ∈ N, (2 + 2 * ((dv * dw w) / θ ^ 2)) := sum_le_sum hterm
      _ = 2 * dv + 2 * (dv / θ ^ 2) * ∑ w ∈ N, dw w := hsum2
      _ ≤ 2 * dv + 2 * (dv / θ ^ 2) * (8 * θ ^ 2) := by gcongr; linarith
      _ = 18 * dv := by field_simp; ring
  rw [one_div, inv_mul_le_iff₀ hdv]; linarith

/-- A vertex with one neighbour of degree 1 in a graph with one edge satisfies the hypotheses. -/
theorem mean_r_sq_instance :
    ((({0} : Finset ℕ).card : ℝ) = 1) ∧ (∀ w ∈ ({0} : Finset ℕ), (1 : ℝ) ≤ 1 + min 1 1 / 1) ∧
    (∑ _w ∈ ({0} : Finset ℕ), (1 : ℝ) ≤ 2 * 1) ∧ ((1 : ℝ) ≤ 4 * 1 ^ 2) := by
  refine ⟨by simp, ?_, by simp, by norm_num⟩
  intro w _; norm_num

/-! ## Lemma 5 -/

/-- Lemma 5: `(2/θ)^j f(T) ≤ M^j` with `M = 2 max(1, Φ/θ)` when `f(T) ≤ Φ^j`. -/
theorem mu_le_M_pow {θ Φ f : ℝ} (hθ : 0 < θ) (hΦ : 0 ≤ Φ) (j : ℕ)
    (hf : f ≤ Φ ^ j) : (2 / θ) ^ j * f ≤ (2 * max 1 (Φ / θ)) ^ j := by
  calc (2 / θ) ^ j * f ≤ (2 / θ) ^ j * Φ ^ j := mul_le_mul_of_nonneg_left hf (by positivity)
    _ = (2 * (Φ / θ)) ^ j := by rw [← mul_pow]; ring
    _ ≤ (2 * max 1 (Φ / θ)) ^ j :=
        pow_le_pow_left₀ (by positivity) (by have := le_max_right 1 (Φ / θ); linarith) _

/-! ## Counting -/

/-- Markov counting: the number of `v` with `c_v > τ`, times `τ`, is at most `Σ_v c_v`. -/
theorem card_gt_mul_le_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (hc : ∀ v ∈ s, 0 ≤ c v)
    (τ : ℝ) : ((s.filter (fun v => τ < c v)).card : ℝ) * τ ≤ ∑ v ∈ s, c v := by
  calc ((s.filter (fun v => τ < c v)).card : ℝ) * τ
      = ∑ _v ∈ s.filter (fun v => τ < c v), τ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ v ∈ s.filter (fun v => τ < c v), c v :=
        sum_le_sum (fun v hv => ((mem_filter.mp hv).2).le)
    _ ≤ ∑ v ∈ s, c v :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun v hv _ => hc v hv)

/-- Fact 1: fewer than `√(2m)` vertices have degree above `√(2m)` (here: at most `√(2m)`). -/
theorem fact1_count {ι : Type*} (s : Finset ι) (d : ι → ℝ) (hd : ∀ v ∈ s, 0 ≤ d v) {m : ℝ}
    (hm : 0 < m) (hsum : ∑ v ∈ s, d v = 2 * m) :
    ((s.filter (fun v => Real.sqrt (2 * m) < d v)).card : ℝ) ≤ Real.sqrt (2 * m) := by
  have h := card_gt_mul_le_sum s d hd (Real.sqrt (2 * m))
  have hs : 0 < Real.sqrt (2 * m) := Real.sqrt_pos.mpr (by linarith)
  have hsq : Real.sqrt (2 * m) * Real.sqrt (2 * m) = 2 * m := Real.mul_self_sqrt (by linarith)
  have h' : ((s.filter (fun v => Real.sqrt (2 * m) < d v)).card : ℝ) * Real.sqrt (2 * m) ≤
      Real.sqrt (2 * m) * Real.sqrt (2 * m) := h.trans (le_of_eq (by rw [hsum, hsq]))
  exact le_of_mul_le_mul_right h' hs

/-- Step (iii) of Theorem 1: at most `kC/τ` vertices have `c_v > τ` when `Σ_v c_v = kC`. -/
theorem heavy_count {ι : Type*} (s : Finset ι) (c : ι → ℝ) (hc : ∀ v ∈ s, 0 ≤ c v) {k C τ : ℝ}
    (hτ : 0 < τ) (hsum : ∑ v ∈ s, c v = k * C) :
    ((s.filter (fun v => τ < c v)).card : ℝ) ≤ k * C / τ := by
  rw [le_div_iff₀ hτ, ← hsum]; exact card_gt_mul_le_sum s c hc τ

/-- The number of k-cliques inside a vertex set `H` is at most `|H|^k / k!`. -/
theorem cliques_inside_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (H : Finset V) (k : ℕ) :
    (((G.cliqueFinset k).filter (· ⊆ H)).card : ℝ) ≤ (H.card : ℝ) ^ k / k.factorial := by
  have hsub : (G.cliqueFinset k).filter (· ⊆ H) ⊆ H.powersetCard k := by
    intro s hs
    rw [mem_filter, SimpleGraph.mem_cliqueFinset_iff] at hs
    exact mem_powersetCard.mpr ⟨hs.2, hs.1.card_eq⟩
  have h1 := card_le_card hsub
  rw [card_powersetCard] at h1
  calc (((G.cliqueFinset k).filter (· ⊆ H)).card : ℝ) ≤ ((H.card.choose k : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ ≤ (H.card : ℝ) ^ k / k.factorial := by
        have := Nat.choose_le_pow_div (α := ℝ) k H.card
        simpa using this

/-- On the complete graph on three vertices with `H` everything, the triangle lies inside `H`:
the set counted in `cliques_inside_le` is nonempty. -/
theorem cliques_inside_instance :
    0 < (((⊤ : SimpleGraph (Fin 3)).cliqueFinset 3).filter (· ⊆ Finset.univ)).card := by
  apply card_pos.mpr
  refine ⟨Finset.univ, ?_⟩
  rw [mem_filter, SimpleGraph.mem_cliqueFinset_iff]
  refine ⟨?_, subset_refl _⟩
  rw [SimpleGraph.isNClique_iff]
  refine ⟨fun x _ y _ hxy => (SimpleGraph.top_adj x y).mpr hxy, by simp⟩

/-- `k! ≥ (k/e)^k`, from `x^k/k! ≤ e^x`. -/
theorem pow_le_exp_mul_factorial (k : ℕ) :
    (k : ℝ) ^ k ≤ Real.exp 1 ^ k * k.factorial := by
  have h := Real.pow_div_factorial_le_exp (x := (k : ℝ)) (Nat.cast_nonneg k) k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hf, ← Real.exp_one_pow] at h
  exact h

/-- Step (iii) of Theorem 1: with the threshold `τ^k ε ≥ c_k^k C̄^(k-1)`, `c_k = 96 e k`, and
`C̄ ≥ C/(12k)`, a set `H` with `|H| τ ≤ kC` has `|H|^k/k! ≤ εC/(100k)`, for `k ≥ 2`. -/
theorem allHeavy_small {k : ℕ} (hk : 2 ≤ k) {ε C Cb τ h : ℝ} (hε : 0 < ε) (hC : 0 < C)
    (hτ : 0 < τ) (hh : 0 ≤ h) (hCb : C / (12 * k) ≤ Cb)
    (hτk : (96 * Real.exp 1 * k) ^ k * Cb ^ (k - 1) ≤ τ ^ k * ε)
    (hH : h * τ ≤ k * C) :
    h ^ k / k.factorial ≤ ε * C / (100 * k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hj : 1 ≤ j := by omega
  simp only [Nat.add_sub_cancel] at hτk
  set K : ℝ := ((j + 1 : ℕ) : ℝ) with hKdef
  have hK : 0 < K := by positivity
  have hK1 : (1 : ℝ) ≤ K := by rw [hKdef]; exact_mod_cast Nat.le_add_left 1 j
  set e := Real.exp 1 with he
  have he0 : 0 < e := Real.exp_pos 1
  have hf : (0 : ℝ) < (j + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  -- (C/(12K))^j ≤ C̄^j
  have hCbj : (C / (12 * K)) ^ j ≤ Cb ^ j := pow_le_pow_left₀ (by positivity) hCb j
  -- h^k τ^k ≤ (KC)^k
  have hHk : h ^ (j + 1) * τ ^ (j + 1) ≤ (K * C) ^ (j + 1) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hH _
  -- chain: h^k (96eK)^k (C/(12K))^j ≤ (KC)^k ε
  have hchain : h ^ (j + 1) * ((96 * e * K) ^ (j + 1) * (C / (12 * K)) ^ j) ≤
      (K * C) ^ (j + 1) * ε := by
    calc h ^ (j + 1) * ((96 * e * K) ^ (j + 1) * (C / (12 * K)) ^ j)
        ≤ h ^ (j + 1) * ((96 * e * K) ^ (j + 1) * Cb ^ j) := by gcongr
      _ ≤ h ^ (j + 1) * (τ ^ (j + 1) * ε) := by gcongr
      _ = h ^ (j + 1) * τ ^ (j + 1) * ε := by ring
      _ ≤ (K * C) ^ (j + 1) * ε := by gcongr
  -- simplify: h^k 96^k e^k ≤ ε C 12^j K^j
  have hsimp : h ^ (j + 1) * (96 ^ (j + 1) * e ^ (j + 1)) ≤ ε * C * (12 ^ j * K ^ j) := by
    have hpos : 0 < K ^ (j + 1) * C ^ j / (12 * K) ^ j := by positivity
    have e1 : h ^ (j + 1) * ((96 * e * K) ^ (j + 1) * (C / (12 * K)) ^ j) =
        (h ^ (j + 1) * (96 ^ (j + 1) * e ^ (j + 1))) * (K ^ (j + 1) * C ^ j / (12 * K) ^ j) := by
      rw [div_pow, mul_pow, mul_pow]; ring
    have e2 : (K * C) ^ (j + 1) * ε =
        (ε * C * (12 ^ j * K ^ j)) * (K ^ (j + 1) * C ^ j / (12 * K) ^ j) := by
      rw [mul_pow, mul_pow]; field_simp; ring
    rw [e1, e2] at hchain
    exact le_of_mul_le_mul_right hchain hpos
  -- k^k ≤ e^k k!
  have hst := pow_le_exp_mul_factorial (j + 1)
  rw [← hKdef] at hst
  -- 100 · 12^j ≤ 96^(j+1)
  have h96 : (100 : ℝ) * 12 ^ j ≤ 96 ^ (j + 1) := by
    have : (12 : ℝ) ^ j * 8 ≤ 96 ^ j := by
      calc (12 : ℝ) ^ j * 8 ≤ 12 ^ j * 8 ^ j :=
            mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) hj) (by positivity)
        _ = 96 ^ j := by rw [← mul_pow]; norm_num
    rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0:ℝ) < 12) j]
  rw [div_le_div_iff₀ hf (by positivity)]
  -- goal: h^k (100 K) ≤ ε C k!
  have hA : 0 < 96 ^ (j + 1) * e ^ (j + 1) := by positivity
  have hgoal : h ^ (j + 1) * (100 * K) * (96 ^ (j + 1) * e ^ (j + 1)) ≤
      ε * C * (j + 1).factorial * (96 ^ (j + 1) * e ^ (j + 1)) := by
    calc h ^ (j + 1) * (100 * K) * (96 ^ (j + 1) * e ^ (j + 1))
        = (h ^ (j + 1) * (96 ^ (j + 1) * e ^ (j + 1))) * (100 * K) := by ring
      _ ≤ ε * C * (12 ^ j * K ^ j) * (100 * K) := by gcongr
      _ = ε * C * (100 * 12 ^ j) * K ^ (j + 1) := by ring
      _ ≤ ε * C * 96 ^ (j + 1) * (e ^ (j + 1) * (j + 1).factorial) := by
          rw [mul_assoc (ε * C) _ (K ^ (j + 1)), mul_assoc (ε * C) _ (_ * _)]
          gcongr
      _ = ε * C * (j + 1).factorial * (96 ^ (j + 1) * e ^ (j + 1)) := by ring
  have := le_of_mul_le_mul_right hgoal hA
  simpa [hKdef, mul_comm, mul_left_comm, mul_assoc] using this

/-- Concrete values satisfying every hypothesis of `allHeavy_small`, in its own form and order,
for `k = 3`: `ε = C = C̄ = 1`, `τ = 288e` and `h = 3/(288e) > 0`. The theorem then gives
`h³/3! ≤ εC/300`. -/
theorem allHeavy_instance :
    ∃ ε C Cb τ h : ℝ, 2 ≤ (3 : ℕ) ∧ 0 < ε ∧ 0 < C ∧ 0 < τ ∧ 0 ≤ h ∧
      C / (12 * ((3 : ℕ) : ℝ)) ≤ Cb ∧
      (96 * Real.exp 1 * ((3 : ℕ) : ℝ)) ^ (3 : ℕ) * Cb ^ ((3 : ℕ) - 1) ≤ τ ^ (3 : ℕ) * ε ∧
      h * τ ≤ ((3 : ℕ) : ℝ) * C ∧ 0 < h ∧
      h ^ (3 : ℕ) / ((3 : ℕ).factorial : ℝ) ≤ ε * C / (100 * ((3 : ℕ) : ℝ)) := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hτ : (0 : ℝ) < 288 * Real.exp 1 := by positivity
  have hh : (0 : ℝ) < 3 / (288 * Real.exp 1) := by positivity
  have h1 : (1 : ℝ) / (12 * ((3 : ℕ) : ℝ)) ≤ 1 := by norm_num
  have h2 : (96 * Real.exp 1 * ((3 : ℕ) : ℝ)) ^ (3 : ℕ) * (1 : ℝ) ^ ((3 : ℕ) - 1) ≤
      (288 * Real.exp 1) ^ (3 : ℕ) * 1 := le_of_eq (by push_cast; ring)
  have h3 : 3 / (288 * Real.exp 1) * (288 * Real.exp 1) ≤ ((3 : ℕ) : ℝ) * 1 := by
    rw [div_mul_cancel₀ _ hτ.ne']; norm_num
  exact ⟨1, 1, 1, 288 * Real.exp 1, 3 / (288 * Real.exp 1), by norm_num, one_pos, one_pos, hτ,
    hh.le, h1, h2, h3, hh,
    allHeavy_small (k := 3) (by norm_num) one_pos one_pos hτ hh.le h1 h2 h3⟩

/-- Step (ii) of Theorem 1: with `|H₁| ≤ 8 ε^(1+1/k) C^(1/k)/γ_k`, `γ_k = 2^11 k c_k`, and
`τ⁺ ≤ 2.02 c_k C^(1-1/k)/ε^(1/k)`, the weight `|H₁| τ⁺` is at most `εC/(100k)`. -/
theorem degHeavy_weight {k : ℕ} (hk : 1 ≤ k) {ε C c x τp : ℝ} (hε : 0 < ε) (hC : 0 < C)
    (hc : 0 < c) (hx0 : 0 ≤ x)
    (hx : x ≤ 8 * ε ^ (1 + 1 / (k : ℝ)) * C ^ (1 / (k : ℝ)) / (2 ^ 11 * k * c))
    (hτ : τp ≤ 2.02 * c * C ^ (1 - 1 / (k : ℝ)) / ε ^ (1 / (k : ℝ))) :
    x * τp ≤ ε * C / (100 * k) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Real.rpow_add hε, Real.rpow_one] at hx
  rw [Real.rpow_sub hC, Real.rpow_one] at hτ
  set a := ε ^ (1 / (k : ℝ)) with ha
  set b := C ^ (1 / (k : ℝ)) with hb
  have ha0 : 0 < a := Real.rpow_pos_of_pos hε _
  have hb0 : 0 < b := Real.rpow_pos_of_pos hC _
  calc x * τp ≤ x * (2.02 * c * (C / b) / a) := mul_le_mul_of_nonneg_left hτ hx0
    _ ≤ (8 * (ε * a) * b / (2 ^ 11 * k * c)) * (2.02 * c * (C / b) / a) :=
        mul_le_mul_of_nonneg_right hx (by positivity)
    _ = (808 / 102400) * (ε * C / k) := by
        rw [show (2.02 : ℝ) = 101 / 50 by norm_num]; field_simp; ring
    _ ≤ (1 / 100) * (ε * C / k) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = ε * C / (100 * k) := by field_simp

/-- Concrete values satisfying every hypothesis of `degHeavy_weight`, in its own form and order,
for `k = 3` and `c_k = 96ek`: `ε = C = 1`, `|H₁| = x = 8/(2^11 · 3 · c_k) > 0` and
`τ⁺ = 2.02 c_k`. The theorem then gives `|H₁| τ⁺ ≤ εC/300`. -/
theorem degHeavy_instance :
    ∃ ε C c x τp : ℝ, 1 ≤ (3 : ℕ) ∧ 0 < ε ∧ 0 < C ∧ 0 < c ∧ 0 ≤ x ∧
      x ≤ 8 * ε ^ (1 + 1 / ((3 : ℕ) : ℝ)) * C ^ (1 / ((3 : ℕ) : ℝ)) / (2 ^ 11 * ((3 : ℕ) : ℝ) * c) ∧
      τp ≤ 2.02 * c * C ^ (1 - 1 / ((3 : ℕ) : ℝ)) / ε ^ (1 / ((3 : ℕ) : ℝ)) ∧
      c = 96 * Real.exp 1 * ((3 : ℕ) : ℝ) ∧ 0 < x ∧ 0 < τp ∧
      x * τp ≤ ε * C / (100 * ((3 : ℕ) : ℝ)) := by
  have hc0 : (0 : ℝ) < 96 * Real.exp 1 * ((3 : ℕ) : ℝ) := by
    have := Real.exp_pos 1; positivity
  have hx0 : (0 : ℝ) < 8 / (2 ^ 11 * ((3 : ℕ) : ℝ) * (96 * Real.exp 1 * ((3 : ℕ) : ℝ))) := by
    positivity
  have hx : 8 / (2 ^ 11 * ((3 : ℕ) : ℝ) * (96 * Real.exp 1 * ((3 : ℕ) : ℝ))) ≤
      8 * (1 : ℝ) ^ (1 + 1 / ((3 : ℕ) : ℝ)) * (1 : ℝ) ^ (1 / ((3 : ℕ) : ℝ)) /
        (2 ^ 11 * ((3 : ℕ) : ℝ) * (96 * Real.exp 1 * ((3 : ℕ) : ℝ))) :=
    le_of_eq (by rw [Real.one_rpow, Real.one_rpow, mul_one, mul_one])
  have hτ : 2.02 * (96 * Real.exp 1 * ((3 : ℕ) : ℝ)) ≤
      2.02 * (96 * Real.exp 1 * ((3 : ℕ) : ℝ)) * (1 : ℝ) ^ (1 - 1 / ((3 : ℕ) : ℝ)) /
        (1 : ℝ) ^ (1 / ((3 : ℕ) : ℝ)) :=
    le_of_eq (by rw [Real.one_rpow, Real.one_rpow, mul_one, div_one])
  exact ⟨1, 1, 96 * Real.exp 1 * ((3 : ℕ) : ℝ),
    8 / (2 ^ 11 * ((3 : ℕ) : ℝ) * (96 * Real.exp 1 * ((3 : ℕ) : ℝ))),
    2.02 * (96 * Real.exp 1 * ((3 : ℕ) : ℝ)), by norm_num, one_pos, one_pos, hc0, hx0.le, hx, hτ,
    rfl, hx0, by positivity,
    degHeavy_weight (k := 3) (by norm_num) one_pos one_pos hc0 hx0.le hx hτ⟩

/-! ## Theorem 3(a) against Theorem 1 -/

/-- With `s = √m`: the squared lower-bound term `m (√m/k)^(k-2)/C` times `k^(k-2)` equals the
squared upper-bound term `m^(k/2)/C = s^k/C`. -/
theorem lb_sq_mul {k : ℕ} (hk : 2 ≤ k) (s C : ℝ) (hC : 0 < C) :
    s ^ 2 * (s / k) ^ (k - 2) / C * (k : ℝ) ^ (k - 2) = s ^ k / C := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have hK : ((j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel]
  rw [div_pow]
  field_simp
  ring

/-- For `C ≥ (√m/k)^(k-2)` the minimum in Theorem 3(a) is the first term:
`m (√m/k)^(k-2)/C ≤ m`. -/
theorem lb_le_sqrt_m {k : ℕ} {s C : ℝ} (hC : 0 < C)
    (hCk : (s / k) ^ (k - 2) ≤ C) : s ^ 2 * (s / k) ^ (k - 2) / C ≤ s ^ 2 := by
  rw [div_le_iff₀ hC]
  exact mul_le_mul_of_nonneg_left hCk (by positivity)

end KCliqueCount
