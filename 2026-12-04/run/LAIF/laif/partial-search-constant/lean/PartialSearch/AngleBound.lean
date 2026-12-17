import Mathlib

/-!
# Partial search: the angle bound for every N and K

A database of `N = K b` items is split into `K` blocks. For the joint state after `t` queries write
`p = ‖Π₁Ψ‖`, `s = ‖Π₂Ψ‖ / √(K - 1)` and `r = ‖Π₃Ψ‖`, so that `p² + (K - 1) s² + r² = 1`. One query obeys
`p' ≥ p - 2 √(h / N)` with `√h ≤ g(p, s, r) = (p + (K - 1) s) / √N + √(1 - K / N) r`.

* `cos_sub_two_sin_mul_sin`: `cos w - 2 sin θ sin (w + θ) = cos (w + 2θ)`.
* `step_bound`: one query moves the angle `w = arccos p` by at most `2θ`, `sin θ = 1 / √N`.
* `g_le_sin`: `g(p, s, r) ≤ sin (arccos p + θ)` (Cauchy-Schwarz).
* `query_angle_bound`: the telescoped bound `arccos a ≤ 2 arcsin (1 / √N) T` when `p_T ≤ a`.
* `exact_query_bound`, `error_query_bound`: Theorem 1 (a) and (b).
* `block_sum_sq_le'`, `error_query_bound'`: the sharper end condition `p² ≤ 1 / K + (1 - 1 / K) ε`.
* `block_sum_sq_le`: the end condition in Gram-matrix form: unit vectors `ψ (k, i)` whose inner products
  across different blocks have modulus at most `ε` satisfy `(‖∑ ψ‖ / N)² ≤ 1 / K + ε`.
-/

open Real Finset
open scoped InnerProductSpace

namespace PartialSearch

/-- The angle identity behind one query. -/
theorem cos_sub_two_sin_mul_sin (w θ : ℝ) :
    cos w - 2 * sin θ * sin (w + θ) = cos (w + 2 * θ) := by
  have h1 := cos_sub (w + θ) θ
  have h2 := cos_add (w + θ) θ
  rw [show w + θ - θ = w by ring] at h1
  rw [show w + θ + θ = w + 2 * θ by ring] at h2
  rw [h1, h2]; ring

/-- One step: if `p = cos w`, `sin θ ≥ 0`, `g ≤ sin (w + θ)` and `p' ≥ p - 2 sin θ g`, then
`p' ≥ cos (w + 2θ)`. -/
theorem step_bound {p p' g w θ : ℝ} (hp : p = cos w) (hθ : 0 ≤ sin θ) (hg : g ≤ sin (w + θ))
    (hstep : p - 2 * sin θ * g ≤ p') : cos (w + 2 * θ) ≤ p' := by
  rw [← cos_sub_two_sin_mul_sin, ← hp]
  nlinarith [mul_le_mul_of_nonneg_left hg hθ]

/-- The angle `arccos p` grows by at most `2θ` per step; angles beyond `π / 2` (and beyond `π`) are
allowed. -/
theorem arccos_step {p p' θ : ℝ} (hθ : 0 ≤ θ) (h : cos (arccos p + 2 * θ) ≤ p') :
    arccos p' ≤ arccos p + 2 * θ := by
  rcases le_or_gt (arccos p + 2 * θ) π with hle | hgt
  · calc arccos p' ≤ arccos (cos (arccos p + 2 * θ)) := arccos_le_arccos h
      _ = arccos p + 2 * θ := arccos_cos (by linarith [arccos_nonneg p]) hle
  · linarith [arccos_le_pi p']

/-- Telescoping: a sequence with `p 0 = 1` and `cos (arccos p_t + 2θ) ≤ p_{t+1}` for `t < T` has
`arccos p_T ≤ 2θ T`. -/
theorem arccos_telescope {θ : ℝ} (hθ : 0 ≤ θ) {p : ℕ → ℝ} (h0 : p 0 = 1) (T : ℕ)
    (hstep : ∀ t < T, cos (arccos (p t) + 2 * θ) ≤ p (t + 1)) :
    arccos (p T) ≤ 2 * θ * T := by
  induction T with
  | zero => simp [h0, arccos_one]
  | succ n ih =>
    have h1 := arccos_step hθ (hstep n (Nat.lt_succ_self n))
    have h2 := ih (fun t ht => hstep t (Nat.lt_succ_of_lt ht))
    push_cast; linarith

/-- The bound of one query on the overlap with the marked subspace:
`g(p, s, r) = (p + (K - 1) s) / √N + √(1 - K / N) r`. -/
noncomputable def gq (K N p s r : ℝ) : ℝ := (p + (K - 1) * s) / √N + √(1 - K / N) * r

/-- Cauchy-Schwarz: on the sphere `p² + (K - 1) s² + r² = 1`, `g(p, s, r) ≤ sin (arccos p + θ)` with
`sin θ = 1 / √N`. -/
theorem g_le_sin {K N p s r : ℝ} (hK : 1 ≤ K) (hKN : K ≤ N)
    (hnorm : p ^ 2 + (K - 1) * s ^ 2 + r ^ 2 = 1) :
    gq K N p s r ≤ sin (arccos p + arcsin (1 / √N)) := by
  have hN : 0 < N := by linarith
  have hsN : 0 < √N := sqrt_pos.2 hN
  set n := 1 / √N with hn
  have hn2 : n ^ 2 = 1 / N := by rw [hn, div_pow, sq_sqrt hN.le, one_pow]
  have hn0 : 0 ≤ n := by positivity
  have hn1 : n ≤ 1 := by
    rw [hn, div_le_one hsN]; calc (1 : ℝ) = √1 := sqrt_one.symm
      _ ≤ √N := sqrt_le_sqrt (by linarith)
  set β := √(1 - K / N) with hβdef
  have hKN' : 0 ≤ 1 - K / N := by rw [sub_nonneg, div_le_one hN]; exact hKN
  have hβ : β ^ 2 = 1 - K * n ^ 2 := by
    rw [hβdef, sq_sqrt hKN', hn2]; ring
  have hp2 : p ^ 2 ≤ 1 := by nlinarith [sq_nonneg s, sq_nonneg r]
  have hp1 : -1 ≤ p ∧ p ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (p + 1), sq_nonneg (p - 1)]
  have hsin : sin (arccos p + arcsin n) = √(1 - p ^ 2) * √(1 - n ^ 2) + p * n := by
    rw [sin_add, sin_arccos, cos_arccos hp1.1 hp1.2, cos_arcsin,
      sin_arcsin (by linarith) hn1]
  rw [hsin]
  have hg : gq K N p s r = p * n + ((K - 1) * s * n + β * r) := by
    simp only [gq, hn, hβdef]; ring
  rw [hg]
  have key : (1 - n ^ 2) * ((K - 1) * s ^ 2 + r ^ 2) - ((K - 1) * s * n + β * r) ^ 2 =
      (K - 1) * (s * β - r * n) ^ 2 := by
    linear_combination (-((K - 1) * s ^ 2 + r ^ 2)) * hβ
  have hX : ((K - 1) * s * n + β * r) ^ 2 ≤ (1 - n ^ 2) * (1 - p ^ 2) := by
    have : 0 ≤ (K - 1) * (s * β - r * n) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h1p : (K - 1) * s ^ 2 + r ^ 2 = 1 - p ^ 2 := by linarith
    rw [← h1p]; linarith
  have := abs_le_sqrt hX
  rw [sqrt_mul (by nlinarith)] at this
  nlinarith [le_abs_self ((K - 1) * s * n + β * r)]

/-- The telescoped angle bound (scalar core of Theorem 1). If `p_t² + (K - 1) s_t² + r_t² = 1`,
`p_0 = 1`, every query obeys `p_{t+1} ≥ p_t - (2 / √N) g(p_t, s_t, r_t)` and the final value is
`p_T ≤ a`, then `arccos a ≤ 2 arcsin (1 / √N) T`. -/
theorem query_angle_bound {K N a : ℝ} (hK : 1 ≤ K) (hKN : K ≤ N) {T : ℕ} {p s r : ℕ → ℝ}
    (hnorm : ∀ t < T, p t ^ 2 + (K - 1) * s t ^ 2 + r t ^ 2 = 1) (h0 : p 0 = 1)
    (hstep : ∀ t < T, p t - 2 / √N * gq K N (p t) (s t) (r t) ≤ p (t + 1))
    (hend : p T ≤ a) :
    arccos a ≤ 2 * arcsin (1 / √N) * T := by
  have hN : 0 < N := by linarith
  have hθ : 0 ≤ arcsin (1 / √N) := arcsin_nonneg.2 (by positivity)
  have hn1 : 1 / √N ≤ 1 := by
    rw [div_le_one (sqrt_pos.2 hN)]; calc (1 : ℝ) = √1 := sqrt_one.symm
      _ ≤ √N := sqrt_le_sqrt (by linarith)
  have hsinθ : sin (arcsin (1 / √N)) = 1 / √N :=
    sin_arcsin (by linarith [show 0 ≤ 1 / √N by positivity]) hn1
  have hT := arccos_telescope hθ h0 T (fun t ht => by
    have hn := hnorm t ht
    have hp1 : -1 ≤ p t ∧ p t ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg (s t), sq_nonneg (r t), sq_nonneg (p t + 1),
        sq_nonneg (p t - 1)]
    refine step_bound (cos_arccos hp1.1 hp1.2).symm (by rw [hsinθ]; positivity)
      (g_le_sin hK hKN hn) ?_
    rw [hsinθ]; have := hstep t ht; rw [show 2 / √N = 2 * (1 / √N) by ring] at this; exact this)
  exact (arccos_le_arccos hend).trans hT

/-- Theorem 1 (a), scalar form: an exact algorithm (final `p_T ≤ 1 / √K`) makes
`T ≥ arccos (1 / √K) / (2 arcsin (1 / √N))` queries. -/
theorem exact_query_bound {K N : ℝ} (hK : 1 ≤ K) (hKN : K ≤ N) {T : ℕ} {p s r : ℕ → ℝ}
    (hnorm : ∀ t < T, p t ^ 2 + (K - 1) * s t ^ 2 + r t ^ 2 = 1) (h0 : p 0 = 1)
    (hstep : ∀ t < T, p t - 2 / √N * gq K N (p t) (s t) (r t) ≤ p (t + 1))
    (hend : p T ≤ 1 / √K) :
    arccos (1 / √K) / (2 * arcsin (1 / √N)) ≤ T := by
  have hN : 0 < N := by linarith
  have hθ : 0 < arcsin (1 / √N) := arcsin_pos.2 (by positivity)
  rw [div_le_iff₀ (by positivity)]
  have := query_angle_bound hK hKN hnorm h0 hstep hend
  linarith

/-- Theorem 1 (b), scalar form: with error `δ` the final value obeys `p_T² ≤ 1 / K + 2 √δ`, and then
`T ≥ arccos √(1 / K + 2 √δ) / (2 arcsin (1 / √N))`. -/
theorem error_query_bound {K N δ : ℝ} (hK : 1 ≤ K) (hKN : K ≤ N) {T : ℕ} {p s r : ℕ → ℝ}
    (hnorm : ∀ t < T, p t ^ 2 + (K - 1) * s t ^ 2 + r t ^ 2 = 1) (h0 : p 0 = 1)
    (hstep : ∀ t < T, p t - 2 / √N * gq K N (p t) (s t) (r t) ≤ p (t + 1))
    (hend : p T ^ 2 ≤ 1 / K + 2 * √δ) :
    arccos √(1 / K + 2 * √δ) / (2 * arcsin (1 / √N)) ≤ T := by
  have hN : 0 < N := by linarith
  have hθ : 0 < arcsin (1 / √N) := arcsin_pos.2 (by positivity)
  rw [div_le_iff₀ (by positivity)]
  have hend' : p T ≤ √(1 / K + 2 * √δ) :=
    (le_abs_self _).trans ((sqrt_sq_eq_abs (p T)).symm ▸ sqrt_le_sqrt hend)
  have := query_angle_bound hK hKN hnorm h0 hstep hend'
  linarith

/-- Non-vacuity: exact search of one item among `N = K = 4` with one Grover query satisfies all
hypotheses of `exact_query_bound` with `T = 1`. -/
theorem exact_query_bound_instance :
    ∃ p s r : ℕ → ℝ, (∀ t < 1, p t ^ 2 + (4 - 1) * s t ^ 2 + r t ^ 2 = 1) ∧ p 0 = 1 ∧
      (∀ t < 1, p t - 2 / √4 * gq 4 4 (p t) (s t) (r t) ≤ p (t + 1)) ∧ p 1 ≤ 1 / √4 := by
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  refine ⟨fun t => if t = 0 then 1 else 1 / 2, fun _ => 0, fun _ => 0, ?_, by simp, ?_, ?_⟩
  · intro t ht; obtain rfl : t = 0 := by omega
    norm_num
  · intro t ht; obtain rfl : t = 0 := by omega
    simp [gq, h4]; norm_num
  · simp [h4]

/-- Content: the conclusion of `exact_query_bound` fails for `T = 0` whenever `K > 1`. -/
theorem exact_query_bound_content {K N : ℝ} (hK : 1 < K) (hN : 0 < N) :
    ¬ arccos (1 / √K) / (2 * arcsin (1 / √N)) ≤ (0 : ℕ) := by
  have h1 : 1 / √K < 1 := by
    rw [div_lt_one (sqrt_pos.2 (by linarith))]
    calc (1 : ℝ) = √1 := sqrt_one.symm
      _ < √K := sqrt_lt_sqrt (by norm_num) hK
  have ha : 0 < arccos (1 / √K) := arccos_pos.2 h1
  have hθ : 0 < arcsin (1 / √N) := arcsin_pos.2 (by positivity)
  rw [not_le]; push_cast; exact div_pos ha (by linarith)

/-! ## End condition in Gram-matrix form -/

/-- Unit vectors `ψ (k, i)` (block `k`, item `i`) whose inner products across different blocks have
modulus at most `ε` satisfy `‖∑ ψ‖² ≤ K b² + (K b)² ε`. -/
theorem block_sum_norm_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {K b : ℕ}
    (ψ : Fin K × Fin b → E) (hψ : ∀ x, ‖ψ x‖ = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hcross : ∀ k l i j, k ≠ l → ‖⟪ψ (k, i), ψ (l, j)⟫_ℂ‖ ≤ ε) :
    ‖∑ x, ψ x‖ ^ 2 ≤ K * b ^ 2 + ((K : ℝ) * b) ^ 2 * ε := by
  set S : Fin K → E := fun k => ∑ i, ψ (k, i) with hS
  have hsum : ∑ x, ψ x = ∑ k, S k := Fintype.sum_prod_type _
  have hSn : ∀ k, ‖S k‖ ≤ b := fun k => by
    calc ‖S k‖ ≤ ∑ i, ‖ψ (k, i)‖ := norm_sum_le _ _
      _ = b := by simp [hψ]
  have hpair : ∀ k l, RCLike.re ⟪S k, S l⟫_ℂ ≤ (if k = l then (b : ℝ) ^ 2 else 0) + b ^ 2 * ε := by
    intro k l
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte]; rw [inner_self_eq_norm_sq]
      have := hSn k
      have : ‖S k‖ ^ 2 ≤ (b : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
      nlinarith [sq_nonneg (b : ℝ)]
    · simp only [hkl, ↓reduceIte, zero_add]
      have h1 : ⟪S k, S l⟫_ℂ = ∑ i, ∑ j, ⟪ψ (k, i), ψ (l, j)⟫_ℂ := by
        simp only [hS, sum_inner, inner_sum]; exact Finset.sum_comm
      calc RCLike.re ⟪S k, S l⟫_ℂ ≤ ‖⟪S k, S l⟫_ℂ‖ := RCLike.re_le_norm _
        _ ≤ ∑ i, ∑ j, ‖⟪ψ (k, i), ψ (l, j)⟫_ℂ‖ := by
          rw [h1]; exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => norm_sum_le _ _)
        _ ≤ ∑ _i : Fin b, ∑ _j : Fin b, ε :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => hcross k l i j hkl
        _ = b ^ 2 * ε := by simp; ring
  have hexp : ‖∑ x, ψ x‖ ^ 2 = ∑ k, ∑ l, RCLike.re ⟪S k, S l⟫_ℂ := by
    rw [hsum, ← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
    simp only [inner_sum, map_sum]
  rw [hexp]
  calc ∑ k, ∑ l, RCLike.re ⟪S k, S l⟫_ℂ
      ≤ ∑ k : Fin K, ∑ l : Fin K, ((if k = l then (b : ℝ) ^ 2 else 0) + b ^ 2 * ε) :=
        sum_le_sum fun k _ => sum_le_sum fun l _ => hpair k l
    _ = K * b ^ 2 + ((K : ℝ) * b) ^ 2 * ε := by
        simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring

/-- End condition of Lemma B and Theorem 1 (b) in Gram-matrix form: with `N = K b`, unit vectors whose
cross-block inner products have modulus at most `ε` give `p² = (‖∑ ψ‖ / N)² ≤ 1 / K + ε`; for an exact
algorithm (`ε = 0`, orthogonal blocks) this is `p ≤ 1 / √K`. -/
theorem block_sum_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {K b : ℕ}
    (hK : 0 < K) (hb : 0 < b) (ψ : Fin K × Fin b → E) (hψ : ∀ x, ‖ψ x‖ = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hcross : ∀ k l i j, k ≠ l → ‖⟪ψ (k, i), ψ (l, j)⟫_ℂ‖ ≤ ε) :
    (‖∑ x, ψ x‖ / (K * b)) ^ 2 ≤ 1 / K + ε := by
  have h := block_sum_norm_sq_le ψ hψ hε hcross
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_pow, div_le_iff₀ (by positivity)]
  calc ‖∑ x, ψ x‖ ^ 2 ≤ K * b ^ 2 + ((K : ℝ) * b) ^ 2 * ε := h
    _ = (1 / K + ε) * (K * b) ^ 2 := by field_simp

/-- Non-vacuity: `K = 2`, `b = 1`, the two standard basis vectors of `ℂ²` are orthogonal unit
vectors in different blocks, so `block_sum_sq_le` applies with `ε = 0`. -/
theorem block_sum_sq_le_instance :
    ∃ ψ : Fin 2 × Fin 1 → EuclideanSpace ℂ (Fin 2), (∀ x, ‖ψ x‖ = 1) ∧
      ∀ k l i j, k ≠ l → ‖⟪ψ (k, i), ψ (l, j)⟫_ℂ‖ ≤ 0 := by
  refine ⟨fun x => EuclideanSpace.single x.1 1, fun x => by simp, ?_⟩
  intro k l i j hkl
  simp [EuclideanSpace.inner_single_left, hkl]

/-! ## Sharper end condition: only cross-block pairs carry the overlap -/

/-- Only the `K (K - 1) b²` cross-block pairs carry the overlap bound:
`‖∑ ψ‖² ≤ K b² + K (K - 1) b² ε`. -/
theorem block_sum_norm_sq_le' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {K b : ℕ}
    (ψ : Fin K × Fin b → E) (hψ : ∀ x, ‖ψ x‖ = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hcross : ∀ k l i j, k ≠ l → ‖⟪ψ (k, i), ψ (l, j)⟫_ℂ‖ ≤ ε) :
    ‖∑ x, ψ x‖ ^ 2 ≤ K * b ^ 2 + (K : ℝ) * (K - 1) * b ^ 2 * ε := by
  set S : Fin K → E := fun k => ∑ i, ψ (k, i) with hS
  have hsum : ∑ x, ψ x = ∑ k, S k := Fintype.sum_prod_type _
  have hSn : ∀ k, ‖S k‖ ≤ b := fun k => by
    calc ‖S k‖ ≤ ∑ i, ‖ψ (k, i)‖ := norm_sum_le _ _
      _ = b := by simp [hψ]
  have hpair : ∀ k l, RCLike.re ⟪S k, S l⟫_ℂ ≤
      (if k = l then (b : ℝ) ^ 2 - b ^ 2 * ε else 0) + b ^ 2 * ε := by
    intro k l
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte, sub_add_cancel]; rw [inner_self_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hSn k) 2
    · simp only [hkl, ↓reduceIte, zero_add]
      have h1 : ⟪S k, S l⟫_ℂ = ∑ i, ∑ j, ⟪ψ (k, i), ψ (l, j)⟫_ℂ := by
        simp only [hS, sum_inner, inner_sum]; exact Finset.sum_comm
      calc RCLike.re ⟪S k, S l⟫_ℂ ≤ ‖⟪S k, S l⟫_ℂ‖ := RCLike.re_le_norm _
        _ ≤ ∑ i, ∑ j, ‖⟪ψ (k, i), ψ (l, j)⟫_ℂ‖ := by
          rw [h1]; exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => norm_sum_le _ _)
        _ ≤ ∑ _i : Fin b, ∑ _j : Fin b, ε :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => hcross k l i j hkl
        _ = b ^ 2 * ε := by simp; ring
  have hexp : ‖∑ x, ψ x‖ ^ 2 = ∑ k, ∑ l, RCLike.re ⟪S k, S l⟫_ℂ := by
    rw [hsum, ← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
    simp only [inner_sum, map_sum]
  rw [hexp]
  calc ∑ k, ∑ l, RCLike.re ⟪S k, S l⟫_ℂ
      ≤ ∑ k : Fin K, ∑ l : Fin K,
          ((if k = l then (b : ℝ) ^ 2 - b ^ 2 * ε else 0) + b ^ 2 * ε) :=
        sum_le_sum fun k _ => sum_le_sum fun l _ => hpair k l
    _ = K * b ^ 2 + (K : ℝ) * (K - 1) * b ^ 2 * ε := by
        simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Sharper end condition: `p² = (‖∑ ψ‖ / N)² ≤ 1 / K + (1 - 1 / K) ε`. -/
theorem block_sum_sq_le' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {K b : ℕ}
    (hK : 0 < K) (hb : 0 < b) (ψ : Fin K × Fin b → E) (hψ : ∀ x, ‖ψ x‖ = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hcross : ∀ k l i j, k ≠ l → ‖⟪ψ (k, i), ψ (l, j)⟫_ℂ‖ ≤ ε) :
    (‖∑ x, ψ x‖ / (K * b)) ^ 2 ≤ 1 / K + (1 - 1 / K) * ε := by
  have h := block_sum_norm_sq_le' ψ hψ hε hcross
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_pow, div_le_iff₀ (by positivity)]
  calc ‖∑ x, ψ x‖ ^ 2 ≤ K * b ^ 2 + (K : ℝ) * (K - 1) * b ^ 2 * ε := h
    _ = (1 / K + (1 - 1 / K) * ε) * (K * b) ^ 2 := by field_simp

/-- Theorem 1 (b) with the sharper end condition `p_T² ≤ 1 / K + (1 - 1 / K) · 2 √(δ (1 - δ))`. -/
theorem error_query_bound' {K N δ : ℝ} (hK : 1 ≤ K) (hKN : K ≤ N) {T : ℕ} {p s r : ℕ → ℝ}
    (hnorm : ∀ t < T, p t ^ 2 + (K - 1) * s t ^ 2 + r t ^ 2 = 1) (h0 : p 0 = 1)
    (hstep : ∀ t < T, p t - 2 / √N * gq K N (p t) (s t) (r t) ≤ p (t + 1))
    (hend : p T ^ 2 ≤ 1 / K + (1 - 1 / K) * (2 * √(δ * (1 - δ)))) :
    arccos √(1 / K + (1 - 1 / K) * (2 * √(δ * (1 - δ)))) / (2 * arcsin (1 / √N)) ≤ T := by
  have hN : 0 < N := by linarith
  have hθ : 0 < arcsin (1 / √N) := arcsin_pos.2 (by positivity)
  rw [div_le_iff₀ (by positivity)]
  have hend' : p T ≤ √(1 / K + (1 - 1 / K) * (2 * √(δ * (1 - δ)))) :=
    (le_abs_self _).trans ((sqrt_sq_eq_abs (p T)).symm ▸ sqrt_le_sqrt hend)
  have := query_angle_bound hK hKN hnorm h0 hstep hend'
  linarith

/-- Non-vacuity of `error_query_bound'`: one Grover query for `N = K = 4` with `δ = 0`. -/
theorem error_query_bound'_instance :
    ∃ p s r : ℕ → ℝ, (∀ t < 1, p t ^ 2 + (4 - 1) * s t ^ 2 + r t ^ 2 = 1) ∧ p 0 = 1 ∧
      (∀ t < 1, p t - 2 / √4 * gq 4 4 (p t) (s t) (r t) ≤ p (t + 1)) ∧
      p 1 ^ 2 ≤ 1 / 4 + (1 - 1 / 4) * (2 * √((0 : ℝ) * (1 - 0))) := by
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  refine ⟨fun t => if t = 0 then 1 else 1 / 2, fun _ => 0, fun _ => 0, ?_, by simp, ?_, ?_⟩
  · intro t ht; obtain rfl : t = 0 := by omega
    norm_num
  · intro t ht; obtain rfl : t = 0 := by omega
    simp [gq, h4]; norm_num
  · norm_num

end PartialSearch
