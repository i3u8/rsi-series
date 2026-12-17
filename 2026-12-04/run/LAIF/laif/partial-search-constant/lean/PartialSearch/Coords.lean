import PartialSearch.ExactStep
import PartialSearch.WallValue

/-!
# Partial search: the coordinates `(u, w)` along one query

With `P = ‖Π₁Ψ‖`, `Q = ‖Π₂Ψ‖ = √(K - 1) s`, `R = ‖Π₃Ψ‖` and `P² + Q² + R² = 1`, put
`u = √((K - 1) / K) P - Q / √K` and `w = √((K - 1) / K) P + Q / √K` (`uC`, `wC`), so `u ≤ w`.

* `Vsq_coords`, `sqrt_Vsq_coords`: with `c = (K - 2) / K`, `V² = 4 (K - 1) R² / K²`, so `V = 2 √(K - 1) R / K`.
* `rot_norm`: the rotation `Rot_a(θ)` preserves the Euclidean norm.
* The query path `θ ↦ X(θ) = |(Rot_a(θ) A, B)|` (`arcP`, `arcQ`, `arcR`, `arcU`, `arcW`) stays on the unit
  sphere (`arc_norm`), and `arc_speed`: for `θ₀ ≤ θ₁`, if `V(X(θ)) ≤ M` on `[θ₀, θ₁]` then
  `|Δu| + |Δw| ≤ M (θ₁ - θ₀)`. This is the speed bound `|u'| + |w'| ≤ V` of `box_speed` in difference form.
-/

open Real Set

namespace PartialSearch

/-- `u = √((K - 1) / K) P - Q / √K`. -/
noncomputable def uC (K P Q : ℝ) : ℝ := √((K - 1) / K) * P - 1 / √K * Q

/-- `w = √((K - 1) / K) P + Q / √K`. -/
noncomputable def wC (K P Q : ℝ) : ℝ := √((K - 1) / K) * P + 1 / √K * Q

lemma uC_le_wC {K P Q : ℝ} (hQ : 0 ≤ Q) : uC K P Q ≤ wC K P Q := by
  unfold uC wC
  have : 0 ≤ 1 / √K * Q := mul_nonneg (by positivity) hQ
  linarith

lemma alpha_e {K : ℝ} (hK : 1 < K) : √((K - 1) / K) * (1 / √K) = √(K - 1) / K := by
  rw [sqrt_div (by linarith : (0 : ℝ) ≤ K - 1), div_mul_div_comm, mul_one,
    mul_self_sqrt (by linarith : (0 : ℝ) ≤ K)]

/-- `V(u, w)² = 4 (K - 1)(1 - P² - Q²) / K²`. -/
theorem Vsq_coords {K : ℝ} (hK : 1 < K) (P Q : ℝ) :
    Vsq (cK K) (uC K P Q) (wC K P Q) = 4 * (K - 1) / K ^ 2 * (1 - P ^ 2 - Q ^ 2) := by
  have hK0 : K ≠ 0 := by linarith
  have ha : √((K - 1) / K) ^ 2 = (K - 1) / K := sq_sqrt (div_nonneg (by linarith) (by linarith))
  have he : (1 / √K) ^ 2 = 1 / K := by rw [div_pow, one_pow, sq_sqrt (by linarith)]
  unfold Vsq uC wC cK
  generalize √((K - 1) / K) = a at ha ⊢
  generalize 1 / √K = e at he ⊢
  linear_combination (norm := (field_simp; ring))
    (-2 * (1 - (K - 2) / K) * P ^ 2) * ha + (-2 * (1 + (K - 2) / K) * Q ^ 2) * he

/-- `V = 2 √(K - 1) R / K` on the unit sphere. -/
theorem sqrt_Vsq_coords {K P Q R : ℝ} (hK : 1 < K) (hR : 0 ≤ R) (h : P ^ 2 + Q ^ 2 + R ^ 2 = 1) :
    √(Vsq (cK K) (uC K P Q) (wC K P Q)) = 2 * √(K - 1) / K * R := by
  rw [Vsq_coords hK, show 1 - P ^ 2 - Q ^ 2 = R ^ 2 by linarith]
  rw [show 4 * (K - 1) / K ^ 2 * R ^ 2 = (2 * √(K - 1) / K * R) ^ 2 by
    rw [mul_pow, div_pow, mul_pow, sq_sqrt (by linarith)]; ring]
  exact sqrt_sq (mul_nonneg (div_nonneg (by positivity) (by linarith)) hR)

/-- The rotation preserves the norm. -/
theorem rot_norm {n0 n1 : ℝ} (hn : n0 ^ 2 + n1 ^ 2 = 1) (θ v0 v1 v2 : ℝ) :
    rot0 n0 n1 θ v0 v1 v2 ^ 2 + rot1 n0 n1 θ v0 v1 v2 ^ 2 + rot2 n0 n1 θ v0 v1 v2 ^ 2 =
      v0 ^ 2 + v1 ^ 2 + v2 ^ 2 := by
  have hs := sin_sq_add_cos_sq θ
  unfold rot0 rot1 rot2
  linear_combination
    (cos θ ^ 2 * n0 ^ 2 * v0 ^ 2 + 2 * cos θ ^ 2 * n0 * n1 * v0 * v1 + cos θ ^ 2 * n1 ^ 2 * v1 ^ 2 -
      cos θ ^ 2 * v0 ^ 2 - 2 * cos θ * n0 ^ 2 * v0 ^ 2 - 4 * cos θ * n0 * n1 * v0 * v1 -
      2 * cos θ * n1 ^ 2 * v1 ^ 2 + n0 ^ 2 * v0 ^ 2 + 2 * n0 * n1 * v0 * v1 + n1 ^ 2 * v1 ^ 2 +
      sin θ ^ 2 * v1 ^ 2 + sin θ ^ 2 * v2 ^ 2 + v0 ^ 2) * hn +
    (-2 * n0 * n1 * v0 * v1 + n1 ^ 2 * v0 ^ 2 - n1 ^ 2 * v1 ^ 2 + v1 ^ 2 + v2 ^ 2) * hs

/-- The data of one query: the Lemma F witness `(A, B)`. -/
structure QArc where
  A0 : ℝ
  A1 : ℝ
  A2 : ℝ
  B0 : ℝ
  B1 : ℝ
  B2 : ℝ

/-- Components of `Rot_a(θ) A` with `a = (√((K - 1) / K), -1 / √K, 0)`. -/
noncomputable def arcA0 (K : ℝ) (q : QArc) (θ : ℝ) : ℝ :=
  rot0 √((K - 1) / K) (-(1 / √K)) θ q.A0 q.A1 q.A2
noncomputable def arcA1 (K : ℝ) (q : QArc) (θ : ℝ) : ℝ :=
  rot1 √((K - 1) / K) (-(1 / √K)) θ q.A0 q.A1 q.A2
noncomputable def arcA2 (K : ℝ) (q : QArc) (θ : ℝ) : ℝ :=
  rot2 √((K - 1) / K) (-(1 / √K)) θ q.A0 q.A1 q.A2

/-- The moduli `X(θ) = (P, Q, R)` along the query path. -/
noncomputable def arcP (K : ℝ) (q : QArc) (θ : ℝ) : ℝ := √(arcA0 K q θ ^ 2 + q.B0 ^ 2)
noncomputable def arcQ (K : ℝ) (q : QArc) (θ : ℝ) : ℝ := √(arcA1 K q θ ^ 2 + q.B1 ^ 2)
noncomputable def arcR (K : ℝ) (q : QArc) (θ : ℝ) : ℝ := √(arcA2 K q θ ^ 2 + q.B2 ^ 2)

/-- `u` and `w` along the query path. -/
noncomputable def arcU (K : ℝ) (q : QArc) (θ : ℝ) : ℝ := uC K (arcP K q θ) (arcQ K q θ)
noncomputable def arcW (K : ℝ) (q : QArc) (θ : ℝ) : ℝ := wC K (arcP K q θ) (arcQ K q θ)

/-- Squared norm of the witness. -/
def QArc.nsq (q : QArc) : ℝ := q.A0 ^ 2 + q.A1 ^ 2 + q.A2 ^ 2 + q.B0 ^ 2 + q.B1 ^ 2 + q.B2 ^ 2

/-- The query path keeps the norm: `P² + Q² + R² = |A|² + |B|²`. -/
theorem arc_norm {K : ℝ} (hK : 1 < K) (q : QArc) (θ : ℝ) :
    arcP K q θ ^ 2 + arcQ K q θ ^ 2 + arcR K q θ ^ 2 = q.nsq := by
  unfold arcP arcQ arcR
  rw [sq_sqrt (by positivity), sq_sqrt (by positivity), sq_sqrt (by positivity)]
  have := rot_norm (axis_unit hK.le) θ q.A0 q.A1 q.A2
  unfold arcA0 arcA1 arcA2 QArc.nsq
  linarith

lemma arcU_le_arcW (K : ℝ) (q : QArc) (θ : ℝ) : arcU K q θ ≤ arcW K q θ :=
  uC_le_wC (sqrt_nonneg _)

/-- `V = 2 √(K - 1) R / K` along a query path with `|A|² + |B|² = 1`. -/
theorem arc_V {K : ℝ} (hK : 1 < K) {q : QArc} (hq : q.nsq = 1) (θ : ℝ) :
    √(Vsq (cK K) (arcU K q θ) (arcW K q θ)) = 2 * √(K - 1) / K * arcR K q θ :=
  sqrt_Vsq_coords hK (sqrt_nonneg _) (by rw [arc_norm hK]; exact hq)

/-- `|x - y| + |x + y| ≤ 2 m` when `|x|, |y| ≤ m`. -/
lemma abs_sub_add_abs_add_le {x y m : ℝ} (hx : |x| ≤ m) (hy : |y| ≤ m) : |x - y| + |x + y| ≤ 2 * m := by
  rcases abs_le.1 hx with ⟨hx1, hx2⟩
  rcases abs_le.1 hy with ⟨hy1, hy2⟩
  rcases abs_cases (x - y) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases abs_cases (x + y) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    linarith

/-- Mean value bound for one moving component: if `|A₂| ≤ M` on `[θ₀, θ]`, the component with
derivative `k A₂` moves by at most `|k| M (θ - θ₀)`. -/
lemma rot_comp_step {f : ℝ → ℝ} {k : ℝ} {g : ℝ → ℝ} {θ0 θ1 M : ℝ} (h01 : θ0 ≤ θ1)
    (hd : ∀ θ, HasDerivAt f (k * g θ) θ) (hM : ∀ θ ∈ Icc θ0 θ1, |g θ| ≤ M) :
    |f θ1 - f θ0| ≤ |k| * M * (θ1 - θ0) := by
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := f) (f' := fun θ => k * g θ)
    (C := |k| * M) (fun θ _ => (hd θ).hasDerivWithinAt)
    (fun θ hθ => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hM θ (Ico_subset_Icc_self hθ)) (abs_nonneg _))
    θ1 (right_mem_Icc.2 h01)
  simpa [Real.norm_eq_abs] using this

/-- Speed bound in difference form: if `V(X(θ)) = 2 √(K - 1) R(θ) / K ≤ M` on `[θ₀, θ₁]`, then
`|u(θ₁) - u(θ₀)| + |w(θ₁) - w(θ₀)| ≤ M (θ₁ - θ₀)`. -/
theorem arc_speed {K : ℝ} (hK : 1 < K) (q : QArc) {θ0 θ1 M : ℝ} (h01 : θ0 ≤ θ1)
    (hM : ∀ θ ∈ Icc θ0 θ1, 2 * √(K - 1) / K * arcR K q θ ≤ M) :
    |arcU K q θ1 - arcU K q θ0| + |arcW K q θ1 - arcW K q θ0| ≤ M * (θ1 - θ0) := by
  have hK0 : 0 < K := by linarith
  have hn := axis_unit hK.le
  have hc : 0 < 2 * √(K - 1) / K := div_pos (mul_pos two_pos (sqrt_pos.2 (by linarith))) hK0
  set M2 := M / (2 * √(K - 1) / K) with hM2
  have hA2 : ∀ θ ∈ Icc θ0 θ1, |arcA2 K q θ| ≤ M2 := fun θ hθ => by
    rw [hM2, le_div_iff₀ hc]
    calc |arcA2 K q θ| * (2 * √(K - 1) / K) ≤ arcR K q θ * (2 * √(K - 1) / K) :=
          mul_le_mul_of_nonneg_right (abs_le_sqrt (by nlinarith [sq_nonneg q.B2])) hc.le
      _ ≤ M := by linarith [hM θ hθ]
  have d0 : ∀ θ, HasDerivAt (arcA0 K q) (-(1 / √K) * arcA2 K q θ) θ := fun θ => by
    have := hasDerivAt_rot0 hn 1 q.A0 q.A1 q.A2 θ
    simp only [one_mul] at this
    exact this
  have d1 : ∀ θ, HasDerivAt (arcA1 K q) (-√((K - 1) / K) * arcA2 K q θ) θ := fun θ => by
    have := hasDerivAt_rot1 hn 1 q.A0 q.A1 q.A2 θ
    simp only [one_mul] at this
    exact this
  have s0 := rot_comp_step h01 d0 hA2
  have s1 := rot_comp_step h01 d1 hA2
  have hP : |arcP K q θ1 - arcP K q θ0| ≤ 1 / √K * M2 * (θ1 - θ0) := by
    have := modulus_lipschitz (arcA0 K q θ1) (arcA0 K q θ0) q.B0
    rw [abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / √K)] at s0
    exact this.trans s0
  have hQ : |arcQ K q θ1 - arcQ K q θ0| ≤ √((K - 1) / K) * M2 * (θ1 - θ0) := by
    have := modulus_lipschitz (arcA1 K q θ1) (arcA1 K q θ0) q.B1
    rw [abs_neg, abs_of_nonneg (sqrt_nonneg _)] at s1
    exact this.trans s1
  have hx : |√((K - 1) / K) * (arcP K q θ1 - arcP K q θ0)| ≤
      √((K - 1) / K) * (1 / √K) * M2 * (θ1 - θ0) := by
    rw [abs_mul, abs_of_nonneg (sqrt_nonneg _), mul_assoc, mul_assoc, ← mul_assoc (1 / √K)]
    exact mul_le_mul_of_nonneg_left hP (sqrt_nonneg _)
  have hy : |1 / √K * (arcQ K q θ1 - arcQ K q θ0)| ≤
      √((K - 1) / K) * (1 / √K) * M2 * (θ1 - θ0) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / √K)]
    calc 1 / √K * |arcQ K q θ1 - arcQ K q θ0| ≤ 1 / √K * (√((K - 1) / K) * M2 * (θ1 - θ0)) :=
          mul_le_mul_of_nonneg_left hQ (by positivity)
      _ = _ := by ring
  have key := abs_sub_add_abs_add_le hx hy
  have e1 : arcU K q θ1 - arcU K q θ0 = √((K - 1) / K) * (arcP K q θ1 - arcP K q θ0) -
      1 / √K * (arcQ K q θ1 - arcQ K q θ0) := by unfold arcU uC; ring
  have e2 : arcW K q θ1 - arcW K q θ0 = √((K - 1) / K) * (arcP K q θ1 - arcP K q θ0) +
      1 / √K * (arcQ K q θ1 - arcQ K q θ0) := by unfold arcW wC; ring
  rw [e1, e2]
  calc _ ≤ 2 * (√((K - 1) / K) * (1 / √K) * M2 * (θ1 - θ0)) := key
    _ = M * (θ1 - θ0) := by
        rw [alpha_e hK, hM2]
        field_simp

/-- Non-vacuity of `arc_speed` and `arc_V`: the start query `A = (1, 0, 0)`, `B = 0` has
`|A|² + |B|² = 1`, and its path leaves `X(0) = (1, 0, 0)`: `R(θ) = |sin θ| / √K`. -/
theorem arc_start_instance {K : ℝ} (hK : 1 < K) (θ : ℝ) :
    (⟨1, 0, 0, 0, 0, 0⟩ : QArc).nsq = 1 ∧ arcR K ⟨1, 0, 0, 0, 0, 0⟩ θ = |sin θ| / √K := by
  refine ⟨by simp [QArc.nsq], ?_⟩
  have h2 : arcA2 K ⟨1, 0, 0, 0, 0, 0⟩ θ = sin θ * (1 / √K) := by
    unfold arcA2 rot2; dsimp only; ring
  unfold arcR
  rw [h2, show (QArc.B2 ⟨1, 0, 0, 0, 0, 0⟩) = 0 from rfl, zero_pow two_ne_zero, add_zero,
    sqrt_sq_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / √K)]
  ring

end PartialSearch
