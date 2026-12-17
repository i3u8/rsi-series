import PartialSearch.QueryStep

/-!
# Partial search: Lemma F, one query is one exact box step

Write `X = (‖Π₁Ψ‖, ‖Π₂Ψ‖, ‖Π₃Ψ‖) = (p, √(K - 1) s, r)`, `N = K b`, `sin β = √(K / N)`, and
`a = (√((K - 1) / K), -1 / √K, 0)`. The vector `e = (-a₁ sin β, a₀ sin β, cos β)` is
`(N^{-1/2}, ((K - 1) / N)^{1/2}, (1 - K / N)^{1/2})`.

* `flip_refl_eq_rot`: the reflection in `e⊥` followed by the sign change of the third coordinate is the
  rotation by `2β` about the unit axis `(n₀, n₁, 0)` when `e = (-n₁ sin β, n₀ sin β, cos β)`.
* `refl_component`: with `A_j = Re z_j / (e_j √h)` and `B_j² = X_j² - A_j²`, the identity
  `X'_j² = X_j² - 4 Re z_j + 4 e_j² h` gives `(Refl A)_j² + B_j² = X'_j²`.
* `lemmaF`: one query `Ψ ↦ query E Ψ` is described by vectors `A`, `B` with
  `√(A_j² + B_j²) = X_j` and `√((Rot_a(2β) A)_j² + B_j²) = X'_j`.
* `hasDerivAt_rot0`, `hasDerivAt_rot1`: along `A(t) = Rot_n(ω t) A` one has `A₀' = ω n₁ A₂(t)` and
  `A₁' = -ω n₀ A₂(t)` (the first two components of `ω n × A`).
* `hasDerivAt_modulus`, `modulus_lipschitz`: `m = √(A² + B²)` moves no faster than `A`.
* `box_speed`: along the path of Lemma F, `√K |m₀'| ≤ 2β m₂` and `√K |m₁'| ≤ 2β √(K - 1) m₂`; with the
  time `τ = β t / √K` this is `|p'|, |s'| ≤ 2 r`, and a step lasts `β / √K`.
-/

open Real Finset
open scoped InnerProductSpace

namespace PartialSearch

/-! ## Rotation about a horizontal axis -/

/-- First component of the rotation by `θ` about the unit axis `(n₀, n₁, 0)` (Rodrigues form). -/
noncomputable def rot0 (n0 n1 θ v0 v1 v2 : ℝ) : ℝ :=
  cos θ * v0 + sin θ * (n1 * v2) + (1 - cos θ) * (n0 * v0 + n1 * v1) * n0

/-- Second component of the rotation by `θ` about `(n₀, n₁, 0)`. -/
noncomputable def rot1 (n0 n1 θ v0 v1 v2 : ℝ) : ℝ :=
  cos θ * v1 - sin θ * (n0 * v2) + (1 - cos θ) * (n0 * v0 + n1 * v1) * n1

/-- Third component of the rotation by `θ` about `(n₀, n₁, 0)`. -/
noncomputable def rot2 (n0 n1 θ v0 v1 v2 : ℝ) : ℝ :=
  cos θ * v2 + sin θ * (n0 * v1 - n1 * v0)

/-- `e · v` for `e = (-n₁ sin β, n₀ sin β, cos β)`. -/
noncomputable def dotE (n0 n1 β v0 v1 v2 : ℝ) : ℝ :=
  -n1 * sin β * v0 + n0 * sin β * v1 + cos β * v2

/-- `e = (-n₁ sin β, n₀ sin β, cos β)` is a unit vector. -/
theorem e_unit {n0 n1 : ℝ} (hn : n0 ^ 2 + n1 ^ 2 = 1) (β : ℝ) :
    (-n1 * sin β) ^ 2 + (n0 * sin β) ^ 2 + cos β ^ 2 = 1 := by
  linear_combination sin β ^ 2 * hn + sin_sq_add_cos_sq β

/-- The reflection `v ↦ v - 2 (e · v) e` followed by the sign change of the third coordinate is the
rotation by `2β` about the unit axis `(n₀, n₁, 0)`, for `e = (-n₁ sin β, n₀ sin β, cos β)`. -/
theorem flip_refl_eq_rot {n0 n1 : ℝ} (hn : n0 ^ 2 + n1 ^ 2 = 1) (β v0 v1 v2 : ℝ) :
    v0 - 2 * dotE n0 n1 β v0 v1 v2 * (-n1 * sin β) = rot0 n0 n1 (2 * β) v0 v1 v2 ∧
      v1 - 2 * dotE n0 n1 β v0 v1 v2 * (n0 * sin β) = rot1 n0 n1 (2 * β) v0 v1 v2 ∧
      -(v2 - 2 * dotE n0 n1 β v0 v1 v2 * cos β) = rot2 n0 n1 (2 * β) v0 v1 v2 := by
  have hT := sin_sq_add_cos_sq β
  refine ⟨?_, ?_, ?_⟩ <;> simp only [dotE, rot0, rot1, rot2, cos_two_mul, sin_two_mul]
  · linear_combination (2 * v0 * (cos β ^ 2 - 1)) * hn + (-2 * n1 * (-n0 * v1 + n1 * v0)) * hT
  · linear_combination (-2 * sin β ^ 2 * v1) * hn + (2 * (n0 * n1 * v0 + n1 ^ 2 * v1 - v1)) * hT
  · ring

/-- The axis `a = (√((K - 1) / K), -1 / √K, 0)` is a unit vector. -/
theorem axis_unit {K : ℝ} (hK : 1 ≤ K) : √((K - 1) / K) ^ 2 + (-(1 / √K)) ^ 2 = 1 := by
  have hK0 : 0 < K := by linarith
  rw [sq_sqrt (div_nonneg (by linarith) hK0.le), neg_sq, div_pow, one_pow, sq_sqrt hK0.le,
    ← add_div, sub_add_cancel, div_self hK0.ne']

/-! ## The path and its speed -/

theorem hasDerivAt_rot0 {n0 n1 : ℝ} (hn : n0 ^ 2 + n1 ^ 2 = 1) (ω v0 v1 v2 t : ℝ) :
    HasDerivAt (fun t => rot0 n0 n1 (ω * t) v0 v1 v2)
      (ω * (n1 * rot2 n0 n1 (ω * t) v0 v1 v2)) t := by
  have hl : HasDerivAt (fun t => ω * t) (ω * 1) t := (hasDerivAt_id' t).const_mul ω
  have hc := hl.cos
  have hs := hl.sin
  have h := ((hc.mul_const v0).add (hs.mul_const (n1 * v2))).add
    ((hc.const_sub 1).mul_const ((n0 * v0 + n1 * v1) * n0))
  convert h using 1
  · funext t; simp only [rot0, Pi.add_apply]; ring
  · simp only [rot2]
    linear_combination (-ω * sin (ω * t) * v0) * hn

theorem hasDerivAt_rot1 {n0 n1 : ℝ} (hn : n0 ^ 2 + n1 ^ 2 = 1) (ω v0 v1 v2 t : ℝ) :
    HasDerivAt (fun t => rot1 n0 n1 (ω * t) v0 v1 v2)
      (ω * (-n0 * rot2 n0 n1 (ω * t) v0 v1 v2)) t := by
  have hl : HasDerivAt (fun t => ω * t) (ω * 1) t := (hasDerivAt_id' t).const_mul ω
  have hc := hl.cos
  have hs := hl.sin
  have h := ((hc.mul_const v1).sub (hs.mul_const (n0 * v2))).add
    ((hc.const_sub 1).mul_const ((n0 * v0 + n1 * v1) * n1))
  convert h using 1
  · funext t; simp only [rot1, Pi.add_apply, Pi.sub_apply]; ring
  · simp only [rot2]
    linear_combination (-ω * sin (ω * t) * v1) * hn

/-- The modulus `√(f² + B²)` moves no faster than `f` where it is positive. -/
theorem hasDerivAt_modulus {f : ℝ → ℝ} {f' B t : ℝ} (hf : HasDerivAt f f' t)
    (hpos : 0 < f t ^ 2 + B ^ 2) :
    ∃ m', HasDerivAt (fun t => √(f t ^ 2 + B ^ 2)) m' t ∧ |m'| ≤ |f'| := by
  have hg : HasDerivAt (fun t => f t ^ 2 + B ^ 2) (2 * f t * f') t := by
    have := (hf.mul hf).add_const (B ^ 2)
    convert this using 1
    · funext y; simp only [Pi.mul_apply]; ring
    · ring
  refine ⟨_, hg.sqrt hpos.ne', ?_⟩
  have hS : 0 < √(f t ^ 2 + B ^ 2) := sqrt_pos.2 hpos
  have habs : |f t| ≤ √(f t ^ 2 + B ^ 2) := abs_le_sqrt (by nlinarith [sq_nonneg B])
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * √(f t ^ 2 + B ^ 2)),
    div_le_iff₀ (by positivity), abs_mul, abs_mul, abs_two]
  nlinarith [mul_le_mul_of_nonneg_right habs (abs_nonneg f')]

lemma modulus_le (x y B : ℝ) : √(x ^ 2 + B ^ 2) ≤ √(y ^ 2 + B ^ 2) + |x - y| := by
  have hQ := sqrt_nonneg (y ^ 2 + B ^ 2)
  have hP2 := sq_sqrt (by positivity : (0 : ℝ) ≤ x ^ 2 + B ^ 2)
  have hQ2 := sq_sqrt (by positivity : (0 : ℝ) ≤ y ^ 2 + B ^ 2)
  have hyQ : |y| ≤ √(y ^ 2 + B ^ 2) := abs_le_sqrt (by nlinarith [sq_nonneg B])
  have h1 : y * (x - y) ≤ √(y ^ 2 + B ^ 2) * |x - y| :=
    calc y * (x - y) ≤ |y * (x - y)| := le_abs_self _
      _ = |y| * |x - y| := abs_mul _ _
      _ ≤ √(y ^ 2 + B ^ 2) * |x - y| := mul_le_mul_of_nonneg_right hyQ (abs_nonneg _)
  rw [← pow_le_pow_iff_left₀ (sqrt_nonneg _) (by positivity) two_ne_zero]
  nlinarith [sq_abs (x - y)]

/-- The modulus `√(x² + B²)` is `1`-Lipschitz in `x`. -/
theorem modulus_lipschitz (x y B : ℝ) : |√(x ^ 2 + B ^ 2) - √(y ^ 2 + B ^ 2)| ≤ |x - y| := by
  rw [abs_sub_le_iff]
  constructor
  · linarith [modulus_le x y B]
  · linarith [modulus_le y x B, abs_sub_comm x y]

/-- Speed along the path of Lemma F: with `ω = 2β`, axis `a` and `m_j(t) = √(A_j(t)² + B_j²)`,
`√K |m₀'| ≤ 2β m₂` and `√K |m₁'| ≤ 2β √(K - 1) m₂` wherever `m₀`, `m₁` are positive. In the time
`τ = β t / √K` these read `|p'| ≤ 2 r` and `|s'| ≤ 2 r` (`m₁ = √(K - 1) s`). -/
theorem box_speed {K β : ℝ} (hK : 1 < K) (hβ : 0 ≤ β) (A0 A1 A2 B0 B1 B2 t : ℝ) :
    (0 < rot0 √((K - 1) / K) (-(1 / √K)) (2 * β * t) A0 A1 A2 ^ 2 + B0 ^ 2 →
      ∃ d0, HasDerivAt
        (fun t => √(rot0 √((K - 1) / K) (-(1 / √K)) (2 * β * t) A0 A1 A2 ^ 2 + B0 ^ 2)) d0 t ∧
        √K * |d0| ≤
          2 * β * √(rot2 √((K - 1) / K) (-(1 / √K)) (2 * β * t) A0 A1 A2 ^ 2 + B2 ^ 2)) ∧
    (0 < rot1 √((K - 1) / K) (-(1 / √K)) (2 * β * t) A0 A1 A2 ^ 2 + B1 ^ 2 →
      ∃ d1, HasDerivAt
        (fun t => √(rot1 √((K - 1) / K) (-(1 / √K)) (2 * β * t) A0 A1 A2 ^ 2 + B1 ^ 2)) d1 t ∧
        √K * |d1| ≤ 2 * β * √(K - 1) *
          √(rot2 √((K - 1) / K) (-(1 / √K)) (2 * β * t) A0 A1 A2 ^ 2 + B2 ^ 2)) := by
  have hK0 : 0 < K := by linarith
  have hsK : 0 < √K := sqrt_pos.2 hK0
  have hn := axis_unit hK.le
  set n0 := √((K - 1) / K) with hn0d
  set n1 := -(1 / √K) with hn1d
  set R2 := rot2 n0 n1 (2 * β * t) A0 A1 A2
  have hR2 : |R2| ≤ √(R2 ^ 2 + B2 ^ 2) := abs_le_sqrt (by nlinarith [sq_nonneg B2])
  have hn1 : √K * |n1| = 1 := by
    rw [hn1d, abs_neg, abs_of_pos (by positivity), mul_one_div_cancel hsK.ne']
  have hn0 : √K * |n0| = √(K - 1) := by
    rw [hn0d, abs_of_nonneg (sqrt_nonneg _), ← sqrt_mul hK0.le, mul_div_cancel₀ _ hK0.ne']
  refine ⟨fun hpos => ?_, fun hpos => ?_⟩
  · obtain ⟨d, hd, hdle⟩ := hasDerivAt_modulus (hasDerivAt_rot0 hn (2 * β) A0 A1 A2 t) hpos
    refine ⟨d, hd, ?_⟩
    rw [abs_mul (2 * β), abs_mul n1, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * β)] at hdle
    calc √K * |d| ≤ √K * (2 * β * (|n1| * |R2|)) := mul_le_mul_of_nonneg_left hdle hsK.le
      _ = 2 * β * |R2| * (√K * |n1|) := by ring
      _ ≤ 2 * β * √(R2 ^ 2 + B2 ^ 2) := by
        rw [hn1, mul_one]; exact mul_le_mul_of_nonneg_left hR2 (by positivity)
  · obtain ⟨d, hd, hdle⟩ := hasDerivAt_modulus (hasDerivAt_rot1 hn (2 * β) A0 A1 A2 t) hpos
    refine ⟨d, hd, ?_⟩
    rw [abs_mul (2 * β), abs_mul (-n0), abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * β)]
      at hdle
    calc √K * |d| ≤ √K * (2 * β * (|n0| * |R2|)) := mul_le_mul_of_nonneg_left hdle hsK.le
      _ = 2 * β * |R2| * (√K * |n0|) := by ring
      _ ≤ 2 * β * √(K - 1) * √(R2 ^ 2 + B2 ^ 2) := by
        rw [hn0]
        have := mul_le_mul_of_nonneg_left hR2 (by positivity : (0 : ℝ) ≤ 2 * β * √(K - 1))
        linarith

/-- At `t = 0` the path starts at `A`. -/
theorem rot_zero (n0 n1 v0 v1 v2 : ℝ) :
    rot0 n0 n1 0 v0 v1 v2 = v0 ∧ rot1 n0 n1 0 v0 v1 v2 = v1 ∧ rot2 n0 n1 0 v0 v1 v2 = v2 := by
  simp [rot0, rot1, rot2]

/-! ## One component of the query -/

/-- With `A = z / (c √h)` (`A = 0` when `c √h = 0`) and `|z| ≤ X c √h`:
`c √h A = z`, `|A| ≤ X`, and `X'² = X² - 4 z + 4 c² h` gives `(A - 2 √h c)² + (X² - A²) = X'²`. -/
theorem refl_component {X X' z c sh : ℝ} (hX : 0 ≤ X) (hc : 0 ≤ c) (hsh : 0 ≤ sh)
    (hz : |z| ≤ X * (c * sh)) (hX' : X' ^ 2 = X ^ 2 - 4 * z + 4 * c ^ 2 * sh ^ 2) :
    c * sh * (z / (c * sh)) = z ∧ |z / (c * sh)| ≤ X ∧
      (z / (c * sh) - 2 * sh * c) ^ 2 + (X ^ 2 - (z / (c * sh)) ^ 2) = X' ^ 2 := by
  have hcs : 0 ≤ c * sh := mul_nonneg hc hsh
  have h1 : c * sh * (z / (c * sh)) = z := by
    rcases eq_or_lt_of_le hcs with h0 | hpos
    · rw [← h0] at hz ⊢
      have : |z| ≤ 0 := by simpa using hz
      have hz0 : z = 0 := abs_nonpos_iff.1 this
      simp [hz0]
    · rw [mul_comm]; exact div_mul_cancel₀ z hpos.ne'
  refine ⟨h1, ?_, ?_⟩
  · rcases eq_or_lt_of_le hcs with h0 | hpos
    · rw [← h0, div_zero, abs_zero]; exact hX
    · rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]; exact hz
  · rw [hX']
    linear_combination (-4) * h1

/-! ## Lemma F -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma l2_sub_two_smul_sq {ι : Type*} [Fintype ι] (f g : ι → H) :
    l2 (fun i => f i - (2 : ℂ) • g i) ^ 2 =
      l2 f ^ 2 - 4 * RCLike.re (ip f g) + 4 * l2 g ^ 2 := by
  rw [l2_sq, l2_sq, l2_sq, ip, map_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  have hre : RCLike.re ((2 : ℂ) * ⟪f i, g i⟫_ℂ) = 2 * RCLike.re ⟪f i, g i⟫_ℂ := by
    simpa using re_natCast_mul 2 ⟪f i, g i⟫_ℂ
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, hre, norm_smul, h2]
  ring

lemma abs_re_ip_le {ι : Type*} [Fintype ι] (f g : ι → H) :
    |RCLike.re (ip f g)| ≤ l2 f * l2 g := by
  have h1 := re_ip_le f g
  have h2 := re_ip_le f (fun i => (-1 : ℂ) • g i)
  have e1 : ip f (fun i => (-1 : ℂ) • g i) = -ip f g := by
    simp [ip, inner_smul_right, sum_neg_distrib]
  have e2 : l2 (fun i => (-1 : ℂ) • g i) = l2 g := by rw [l2_smul]; simp
  rw [e1, e2, map_neg] at h2
  exact abs_le.2 ⟨by linarith, h1⟩

variable {K b : ℕ} [NeZero K] [NeZero b] {E : Fin K × Fin b → H →ₗ[ℂ] H}

lemma l2_eq_of_sq {x c sh : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hsh : 0 ≤ sh)
    (h : x ^ 2 = c ^ 2 * sh ^ 2) : x = c * sh := by
  rw [← mul_pow] at h
  exact (pow_left_inj₀ hx (mul_nonneg hc hsh) two_ne_zero).1 h

/-- The real algebra of Lemma F. With `e = (c₀, c₁, c₂) = (-n₁ sin β, n₀ sin β, cos β)`,
`|z_j| ≤ X_j e_j √h`, `Y_j² = X_j² - 4 z_j + 4 e_j² h` and `∑ z_j = h`, the vectors
`A_j = z_j / (e_j √h)` and `B_j = √(X_j² - A_j²)` satisfy `√(A_j² + B_j²) = X_j` and
`√((Rot(2β) A)_j² + B_j²) = Y_j`. -/
theorem lemmaF_core {n0 n1 β sh X0 X1 X2 Y0 Y1 Y2 z0 z1 z2 c0 c1 c2 : ℝ}
    (hn : n0 ^ 2 + n1 ^ 2 = 1) (hc0e : c0 = -n1 * sin β) (hc1e : c1 = n0 * sin β)
    (hc2e : c2 = cos β) (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hsh : 0 ≤ sh)
    (hX0 : 0 ≤ X0) (hX1 : 0 ≤ X1) (hX2 : 0 ≤ X2) (hY0 : 0 ≤ Y0) (hY1 : 0 ≤ Y1) (hY2 : 0 ≤ Y2)
    (hz0 : |z0| ≤ X0 * (c0 * sh)) (hz1 : |z1| ≤ X1 * (c1 * sh)) (hz2 : |z2| ≤ X2 * (c2 * sh))
    (hY0e : Y0 ^ 2 = X0 ^ 2 - 4 * z0 + 4 * c0 ^ 2 * sh ^ 2)
    (hY1e : Y1 ^ 2 = X1 ^ 2 - 4 * z1 + 4 * c1 ^ 2 * sh ^ 2)
    (hY2e : Y2 ^ 2 = X2 ^ 2 - 4 * z2 + 4 * c2 ^ 2 * sh ^ 2)
    (hsum : z0 + z1 + z2 = sh ^ 2) :
    ∃ A0 A1 A2 B0 B1 B2 : ℝ,
      √(A0 ^ 2 + B0 ^ 2) = X0 ∧ √(A1 ^ 2 + B1 ^ 2) = X1 ∧ √(A2 ^ 2 + B2 ^ 2) = X2 ∧
      √(rot0 n0 n1 (2 * β) A0 A1 A2 ^ 2 + B0 ^ 2) = Y0 ∧
      √(rot1 n0 n1 (2 * β) A0 A1 A2 ^ 2 + B1 ^ 2) = Y1 ∧
      √(rot2 n0 n1 (2 * β) A0 A1 A2 ^ 2 + B2 ^ 2) = Y2 := by
  obtain ⟨e0, a0, r0⟩ := refl_component hX0 hc0 hsh hz0 hY0e
  obtain ⟨e1, a1, r1⟩ := refl_component hX1 hc1 hsh hz1 hY1e
  obtain ⟨e2, a2, r2⟩ := refl_component hX2 hc2 hsh hz2 hY2e
  obtain ⟨A0, hA0⟩ : ∃ A, A = z0 / (c0 * sh) := ⟨_, rfl⟩
  obtain ⟨A1, hA1⟩ : ∃ A, A = z1 / (c1 * sh) := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A, A = z2 / (c2 * sh) := ⟨_, rfl⟩
  rw [← hA0] at e0 a0 r0
  rw [← hA1] at e1 a1 r1
  rw [← hA2] at e2 a2 r2
  -- `e · A = √h`
  have hdot : dotE n0 n1 β A0 A1 A2 = sh := by
    have hd : dotE n0 n1 β A0 A1 A2 = c0 * A0 + c1 * A1 + c2 * A2 := by
      rw [dotE, hc0e, hc1e, hc2e]
    rw [hd]
    rcases eq_or_lt_of_le hsh with h0 | hpos
    · rw [hA0, hA1, hA2, ← h0]; simp
    · have : sh * (c0 * A0 + c1 * A1 + c2 * A2) = sh * sh := by
        rw [← sq, ← hsum]; linear_combination e0 + e1 + e2
      exact mul_left_cancel₀ hpos.ne' this
  obtain ⟨f0, f1, f2⟩ := flip_refl_eq_rot hn β A0 A1 A2
  rw [hdot, ← hc0e] at f0
  rw [hdot, ← hc1e] at f1
  rw [hdot, ← hc2e] at f2
  have hB : ∀ {X A : ℝ}, |A| ≤ X → 0 ≤ X ^ 2 - A ^ 2 := fun {X A} hA => by
    have := pow_le_pow_left₀ (abs_nonneg A) hA 2
    rw [sq_abs] at this
    linarith
  have hB' : ∀ {X A : ℝ}, |A| ≤ X → √(A ^ 2 + √(X ^ 2 - A ^ 2) ^ 2) = X := fun {X A} hA => by
    rw [sq_sqrt (hB hA), add_sub_cancel, sqrt_sq ((abs_nonneg A).trans hA)]
  refine ⟨A0, A1, A2, √(X0 ^ 2 - A0 ^ 2), √(X1 ^ 2 - A1 ^ 2), √(X2 ^ 2 - A2 ^ 2),
    hB' a0, hB' a1, hB' a2, ?_, ?_, ?_⟩
  · rw [← f0, sq_sqrt (hB a0), r0, sqrt_sq hY0]
  · rw [← f1, sq_sqrt (hB a1), r1, sqrt_sq hY1]
  · rw [← f2, neg_sq, sq_sqrt (hB a2), r2, sqrt_sq hY2]

/-- Lemma F. For one query `Ψ' = query E Ψ`, with `X = (‖Π₁Ψ‖, ‖Π₂Ψ‖, ‖Π₃Ψ‖)`, `X'` the same for `Ψ'`,
`sin β = √(K / N)` and the axis `a = (√((K - 1) / K), -1 / √K, 0)`, there are `A, B ∈ ℝ³` with
`√(A_j² + B_j²) = X_j` and `√((Rot_a(2β) A)_j² + B_j²) = X'_j`. Together with `rot_zero` and
`box_speed`, the moduli of `Rot_a(2β t) A` and `B` join `X` to `X'` by a box path of duration `β / √K`. -/
theorem lemmaF (hK : 1 < K) (hE : IsQuery E) (Ψ : Fin K × Fin b → H) :
    ∃ A0 A1 A2 B0 B1 B2 : ℝ,
      √(A0 ^ 2 + B0 ^ 2) = l2 (P1 Ψ) ∧ √(A1 ^ 2 + B1 ^ 2) = l2 (P2 Ψ) ∧
      √(A2 ^ 2 + B2 ^ 2) = l2 (P3 Ψ) ∧
      √(rot0 √((K - 1) / K) (-(1 / √K)) (2 * arcsin √(K / ((K : ℝ) * b))) A0 A1 A2 ^ 2 + B0 ^ 2) =
        l2 (P1 (query E Ψ)) ∧
      √(rot1 √((K - 1) / K) (-(1 / √K)) (2 * arcsin √(K / ((K : ℝ) * b))) A0 A1 A2 ^ 2 + B1 ^ 2) =
        l2 (P2 (query E Ψ)) ∧
      √(rot2 √((K - 1) / K) (-(1 / √K)) (2 * arcsin √(K / ((K : ℝ) * b))) A0 A1 A2 ^ 2 + B2 ^ 2) =
        l2 (P3 (query E Ψ)) := by
  have hKr : (1 : ℝ) < K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hb : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  have hN : (0 : ℝ) < K * b := by positivity
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = K / ((K : ℝ) * b) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = arcsin √x := ⟨_, rfl⟩
  obtain ⟨n0, hn0⟩ : ∃ n : ℝ, n = √((K - 1) / K) := ⟨_, rfl⟩
  obtain ⟨n1, hn1⟩ : ∃ n : ℝ, n = -(1 / √K) := ⟨_, rfl⟩
  rw [← hx, ← hβ, ← hn0, ← hn1]
  have hn : n0 ^ 2 + n1 ^ 2 = 1 := by rw [hn0, hn1]; exact axis_unit hKr.le
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one hN]; nlinarith
  have hsinβ : sin β = √x := by
    rw [hβ]
    exact sin_arcsin (by linarith [sqrt_nonneg x]) ((sqrt_le_sqrt hx1).trans_eq sqrt_one)
  have hs0 : 0 ≤ sin β := by rw [hsinβ]; exact sqrt_nonneg _
  have hsin2 : sin β ^ 2 = x := by rw [hsinβ, sq_sqrt hx0]
  have hcosβ : 0 ≤ cos β := by rw [hβ, cos_arcsin]; exact sqrt_nonneg _
  have hcos2 : cos β ^ 2 = 1 - x := by have := sin_sq_add_cos_sq β; linarith
  have hn1sq : n1 ^ 2 = 1 / K := by rw [hn1, neg_sq, div_pow, one_pow, sq_sqrt hK0.le]
  have hn0sq : n0 ^ 2 = (K - 1) / K := by rw [hn0, sq_sqrt (div_nonneg (by linarith) hK0.le)]
  have hc0n : 0 ≤ -n1 * sin β := by
    rw [hn1, neg_neg]; exact mul_nonneg (by positivity) hs0
  have hc1n : 0 ≤ n0 * sin β := by rw [hn0]; exact mul_nonneg (sqrt_nonneg _) hs0
  have hc0sq : (-n1 * sin β) ^ 2 = 1 / ((K : ℝ) * b) := by
    rw [neg_mul, neg_sq, mul_pow, hn1sq, hsin2, hx]; field_simp
  have hc1sq : (n0 * sin β) ^ 2 = ((K : ℝ) - 1) / (K * b) := by
    rw [mul_pow, hn0sq, hsin2, hx]; field_simp
  have hc2sq : cos β ^ 2 = ((K : ℝ) * b - K) / (K * b) := by
    rw [hcos2, hx]; field_simp
  -- the query data
  obtain ⟨q1, q2, q3⟩ := query_part_sq hE Ψ
  have hsum0 := re_ip_piPsi hE Ψ
  rw [ip_decomp, map_add, map_add] at hsum0
  have hh0 : 0 ≤ hq E Ψ := by rw [hq]; positivity
  have hsh2 : √(hq E Ψ) ^ 2 = hq E Ψ := sq_sqrt hh0
  have hpi1 : l2 (P1 (piPsi E Ψ)) = (-n1 * sin β) * √(hq E Ψ) :=
    l2_eq_of_sq (l2_nonneg _) hc0n (sqrt_nonneg _) (by rw [q1, hc0sq, hsh2]; ring)
  have hpi2 : l2 (P2 (piPsi E Ψ)) = (n0 * sin β) * √(hq E Ψ) :=
    l2_eq_of_sq (l2_nonneg _) hc1n (sqrt_nonneg _) (by rw [q2, hc1sq, hsh2]; ring)
  have hpi3 : l2 (P3 (piPsi E Ψ)) = cos β * √(hq E Ψ) :=
    l2_eq_of_sq (l2_nonneg _) hcosβ (sqrt_nonneg _) (by rw [q3, hc2sq, hsh2]; ring)
  have hq_def : query E Ψ = fun x => Ψ x - (2 : ℂ) • piPsi E Ψ x := rfl
  refine lemmaF_core hn rfl rfl rfl hc0n hc1n hcosβ (sqrt_nonneg _) (l2_nonneg _) (l2_nonneg _)
    (l2_nonneg _) (l2_nonneg _) (l2_nonneg _) (l2_nonneg _)
    (by rw [← hpi1]; exact abs_re_ip_le _ _) (by rw [← hpi2]; exact abs_re_ip_le _ _)
    (by rw [← hpi3]; exact abs_re_ip_le _ _) ?_ ?_ ?_
    (by rw [hsh2]; exact hsum0)
  · rw [hq_def, P1_sub_smul, l2_sub_two_smul_sq, hpi1]; ring
  · rw [hq_def, P2_sub_smul, l2_sub_two_smul_sq, hpi2]; ring
  · rw [hq_def, P3_sub_smul, l2_sub_two_smul_sq, hpi3]; ring

/-- Non-vacuity of `box_speed`: the positivity hypotheses hold whenever `B₀, B₁ ≠ 0`, for instance
at `A = 0`, `B = (1, 1, 1)`. -/
theorem box_speed_instance {K β : ℝ} (t : ℝ) :
    0 < rot0 √((K - 1) / K) (-(1 / √K)) (2 * β * t) 0 0 0 ^ 2 + 1 ^ 2 ∧
      0 < rot1 √((K - 1) / K) (-(1 / √K)) (2 * β * t) 0 0 0 ^ 2 + 1 ^ 2 := by
  constructor <;> positivity

/-- Content of `flip_refl_eq_rot`: at `β = π / 2` (that is `b = 1`, `e = (-n₁, n₀, 0)`) the reflection
followed by the sign flip is the half turn about `(n₀, n₁, 0)`, which reverses the third coordinate. -/
theorem flip_refl_half_turn (n0 n1 v0 v1 v2 : ℝ) :
    rot2 n0 n1 (2 * (π / 2)) v0 v1 v2 = -v2 := by
  rw [show 2 * (π / 2) = π by ring]
  simp [rot2]

end PartialSearch
