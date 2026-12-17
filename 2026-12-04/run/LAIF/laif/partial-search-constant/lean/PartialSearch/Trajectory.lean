import PartialSearch.ExactStep

/-!
# Partial search: the discrete trajectory of an exact algorithm

An exact `T`-query algorithm (unitaries `U_t` on `H` between queries, as in `exact_search_lower_bound`)
gives the triples `X_t = (‖Π₁Ψ_t‖, ‖Π₂Ψ_t‖, ‖Π₃Ψ_t‖) = (p_t, √(K - 1) s_t, r_t)` (`Xtrip`).

* `trajectory`: `X_0 = (1, 0, 0)`, `|X_t| = 1` for `t ≤ T`, the end lies on `s = p`
  (`X_T.2 = √(K - 1) X_T.1`, Lemma B), and every step `X_t → X_{t+1}` is a Lemma F step
  (`BoxStep`): `X_t` and `X_{t+1}` are the moduli of `(A, B)` and of `(Rot_a(2β) A, B)`.
* `boxDuration`: each step is a box path of duration `β / √K` (`box_speed`), so the total is
  `T β / √K` (`boxDuration_eq_sum`).
-/

open Real Finset
open scoped InnerProductSpace

namespace PartialSearch

/-- `sin β = √(K / N)`, `N = K b`. -/
noncomputable def betaK (K b : ℕ) : ℝ := arcsin √((K : ℝ) / ((K : ℝ) * b))

/-- The moduli `(√(A₀² + B₀²), √(A₁² + B₁²), √(A₂² + B₂²))`. -/
noncomputable def moduli (A0 A1 A2 B0 B1 B2 : ℝ) : ℝ × ℝ × ℝ :=
  (√(A0 ^ 2 + B0 ^ 2), √(A1 ^ 2 + B1 ^ 2), √(A2 ^ 2 + B2 ^ 2))

/-- One exact box step of Lemma F: `X` and `Y` are the moduli of `(A, B)` and of
`(Rot_a(2β) A, B)` with `a = (√((K - 1) / K), -1 / √K, 0)`. -/
def BoxStep (K b : ℕ) (X Y : ℝ × ℝ × ℝ) : Prop :=
  ∃ A0 A1 A2 B0 B1 B2 : ℝ, X = moduli A0 A1 A2 B0 B1 B2 ∧
    Y = moduli (rot0 √(((K : ℝ) - 1) / K) (-(1 / √(K : ℝ))) (2 * betaK K b) A0 A1 A2)
      (rot1 √(((K : ℝ) - 1) / K) (-(1 / √(K : ℝ))) (2 * betaK K b) A0 A1 A2)
      (rot2 √(((K : ℝ) - 1) / K) (-(1 / √(K : ℝ))) (2 * betaK K b) A0 A1 A2) B0 B1 B2

/-- Total box duration of `T` steps, each of duration `β / √K`. -/
noncomputable def boxDuration (K b T : ℕ) : ℝ := T * (betaK K b / √(K : ℝ))

theorem boxDuration_eq_sum (K b T : ℕ) :
    ∑ _t ∈ range T, betaK K b / √(K : ℝ) = boxDuration K b T := by
  simp [boxDuration]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `X = (‖Π₁Ψ‖, ‖Π₂Ψ‖, ‖Π₃Ψ‖) = (p, √(K - 1) s, r)`. -/
noncomputable def Xtrip {K b : ℕ} (Ψ : Fin K × Fin b → H) : ℝ × ℝ × ℝ :=
  (l2 (P1 Ψ), l2 (P2 Ψ), l2 (P3 Ψ))

/-- Every query step is a Lemma F box step; a unitary on `H` before the query does not move `X`. -/
theorem boxStep_of_query {K b : ℕ} [NeZero K] [NeZero b] (hK : 1 < K)
    {E : Fin K × Fin b → H →ₗ[ℂ] H} (hE : IsQuery E) (U : H →ₗᵢ[ℂ] H) (Ψ : Fin K × Fin b → H) :
    BoxStep K b (Xtrip Ψ) (Xtrip (query E fun x => U (Ψ x))) := by
  obtain ⟨A0, A1, A2, B0, B1, B2, x0, x1, x2, y0, y1, y2⟩ := lemmaF hK hE (fun x => U (Ψ x))
  rw [P1_applyU, l2_applyU] at x0
  rw [P2_applyU, l2_applyU] at x1
  rw [P3_applyU, l2_applyU] at x2
  refine ⟨A0, A1, A2, B0, B1, B2, ?_, ?_⟩
  · simp only [Xtrip, moduli, x0, x1, x2]
  · simp only [Xtrip, moduli, betaK]
    rw [y0, y1, y2]

/-- The trajectory of an exact `T`-query algorithm: start `(1, 0, 0)`, unit norm, end on `s = p`,
and `T` Lemma F steps, of total box duration `boxDuration K b T = T β / √K`. -/
theorem trajectory {K b T : ℕ} (hK : 1 < K) (hb : 0 < b)
    {E : Fin K × Fin b → H →ₗ[ℂ] H} (hE : IsQuery E) (U : ℕ → H →ₗᵢ[ℂ] H) {v : H}
    (hv : ‖v‖ = 1) (Ψ : ℕ → Fin K × Fin b → H)
    (h0 : ∀ x, Ψ 0 x = (((1 / √((K : ℝ) * b) : ℝ)) : ℂ) • v)
    (hstep : ∀ t < T, Ψ (t + 1) = query E (fun x => U t (Ψ t x)))
    (hexact : ∀ k l i j, k ≠ l → ⟪Ψ T (k, i), Ψ T (l, j)⟫_ℂ = 0) :
    Xtrip (Ψ 0) = (1, 0, 0) ∧
      (∀ t ≤ T, (Xtrip (Ψ t)).1 ^ 2 + (Xtrip (Ψ t)).2.1 ^ 2 + (Xtrip (Ψ t)).2.2 ^ 2 = 1) ∧
      (Xtrip (Ψ T)).2.1 = √((K : ℝ) - 1) * (Xtrip (Ψ T)).1 ∧
      ∀ t < T, BoxStep K b (Xtrip (Ψ t)) (Xtrip (Ψ (t + 1))) := by
  have : NeZero K := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  have hN : (0 : ℝ) < K * b := by positivity
  have hc : Ψ 0 = fun _ => (((1 / √((K : ℝ) * b) : ℝ)) : ℂ) • v := funext h0
  have hl0 : l2 (Ψ 0) = 1 := by
    rw [hc, l2]
    simp only [norm_smul, hv, mul_one, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), div_pow, one_pow,
      sq_sqrt hN.le]
    push_cast
    rw [mul_one_div_cancel hN.ne', sqrt_one]
  have hl : ∀ t ≤ T, l2 (Ψ t) = 1 := by
    intro t ht
    induction t with
    | zero => exact hl0
    | succ n ih =>
      rw [hstep n (by omega), l2_query hE, l2_applyU]
      exact ih (by omega)
  refine ⟨?_, fun t ht => ?_, ?_, fun t ht => ?_⟩
  · obtain ⟨sp, sq, sr⟩ := start_values (K := K) (b := b) ((((1 / √((K : ℝ) * b) : ℝ)) : ℂ) • v)
    rw [← hc] at sp sq sr
    have h2 : l2 (P2 (Ψ 0)) = 0 := by rw [l2_P2_eq hK, sq, mul_zero]
    have h1 : l2 (P1 (Ψ 0)) = 1 := by rw [← hl0]; exact sp
    have h3 : l2 (P3 (Ψ 0)) = 0 := sr
    simp only [Xtrip, h1, h2, h3]
  · simp only [Xtrip]
    rw [← l2_sq_decomp_raw, hl t ht, one_pow]
  · obtain ⟨he, _⟩ := exact_end hK (Ψ T) hexact
    simp only [Xtrip]
    rw [l2_P2_eq hK, he]
    rfl
  · rw [hstep t ht]
    exact boxStep_of_query hK hE (U t) (Ψ t)

/-- Non-vacuity of `trajectory`: one Grover query with `N = K = 4` is an exact algorithm, so its
hypotheses hold with `T = 1` (`exact_search_instance`), and then `X_0 = (1, 0, 0)` steps to a point
on `s = p` in one box step. -/
theorem trajectory_instance :
    ∃ (E : Fin 4 × Fin 1 → EuclideanSpace ℂ (Fin 4 × Fin 1) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4 × Fin 1))
      (v : EuclideanSpace ℂ (Fin 4 × Fin 1)) (Ψ : ℕ → Fin 4 × Fin 1 → EuclideanSpace ℂ (Fin 4 × Fin 1)),
      IsQuery E ∧ ‖v‖ = 1 ∧
      (∀ x, Ψ 0 x = (((1 / √(((4 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) : ℝ)) : ℂ) • v) ∧
      (∀ t < 1, Ψ (t + 1) = query E (fun x => (LinearIsometry.id :
        EuclideanSpace ℂ (Fin 4 × Fin 1) →ₗᵢ[ℂ] _) (Ψ t x))) ∧
      (∀ k l i j, k ≠ l → ⟪Ψ 1 (k, i), Ψ 1 (l, j)⟫_ℂ = 0) :=
  exact_search_instance

end PartialSearch
