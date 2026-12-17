import PartialSearch.QueryIneq
import PartialSearch.Trajectory

/-!
# Partial search: Theorem 5

With `W(X) = W(u, w)`, `u = √((K - 1)/K) p - q/√K`, `w = √((K - 1)/K) p + q/√K`:

* `step_ineq`: every Lemma F box step `X → Y` (`BoxStep`) with `|X| = 1` has `W(X) ≤ W(Y) + 2β`
  (`query_ineq` with `θ = 2β ≤ π`);
* `telescope`: along `T` steps, `W(X₀) ≤ W(X_T) + T · 2β`;
* `theorem5`: for an exact `T`-query algorithm, `X₀ = (1, 0, 0)` gives `W(X₀) = W(u₀, u₀) = 2√K τ*`
  (`Wv_start_tau`) and the end on `s = p` gives `u = 0`, `W(X_T) = 0`; hence
  `T β / √K ≥ τ* = π/4 - c*/√K` for `K > 2`.
* `theorem5_two`: for `K = 2`, `W(u₀, u₀) = π / 2` (`Wv_start_two`), hence `T β / √2 ≥ π / (4 √2)`.
-/

open Real Finset
open scoped InnerProductSpace

namespace PartialSearch

/-- `W` at a triple `X = (p, q, r)`. -/
noncomputable def Wx (K : ℝ) (X : ℝ × ℝ × ℝ) : ℝ := Wv K (uC K X.1 X.2.1) (wC K X.1 X.2.1)

lemma betaK_mem (K b : ℕ) : 0 ≤ betaK K b ∧ betaK K b ≤ π / 2 :=
  ⟨arcsin_nonneg.2 (sqrt_nonneg _), arcsin_le_pi_div_two _⟩

/-- One box step costs at most `2β`. -/
theorem step_ineq {K b : ℕ} (hK : 2 ≤ K) {X Y : ℝ × ℝ × ℝ}
    (hX : X.1 ^ 2 + X.2.1 ^ 2 + X.2.2 ^ 2 = 1) (hs : BoxStep K b X Y) :
    Wx K X ≤ Wx K Y + 2 * betaK K b := by
  obtain ⟨A0, A1, A2, B0, B1, B2, rfl, rfl⟩ := hs
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hq : (⟨A0, A1, A2, B0, B1, B2⟩ : QArc).nsq = 1 := by
    simp only [moduli] at hX
    rw [sq_sqrt (by positivity), sq_sqrt (by positivity), sq_sqrt (by positivity)] at hX
    show A0 ^ 2 + A1 ^ 2 + A2 ^ 2 + B0 ^ 2 + B1 ^ 2 + B2 ^ 2 = 1
    linarith
  obtain ⟨hb0, hbπ⟩ := betaK_mem K b
  have key := query_ineq hK' hq (θ := 2 * betaK K b) (by linarith) (by linarith)
  have e0 : arcWv K ⟨A0, A1, A2, B0, B1, B2⟩ 0 = Wx K (moduli A0 A1 A2 B0 B1 B2) := by
    simp [arcWv, Wx, arcU, arcW, arcP, arcQ, arcA0, arcA1, rot0, rot1, moduli]
  rw [e0] at key
  exact key

/-- Telescoping over `T` steps. -/
theorem telescope {K b T : ℕ} (hK : 2 ≤ K) (X : ℕ → ℝ × ℝ × ℝ)
    (hn : ∀ t ≤ T, (X t).1 ^ 2 + (X t).2.1 ^ 2 + (X t).2.2 ^ 2 = 1)
    (hs : ∀ t < T, BoxStep K b (X t) (X (t + 1))) :
    Wx K (X 0) ≤ Wx K (X T) + T * (2 * betaK K b) := by
  have claim : ∀ n ≤ T, Wx K (X 0) ≤ Wx K (X n) + n * (2 * betaK K b) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn'
      have h1 := ih (by omega)
      have h2 := step_ineq hK (hn n (by omega)) (hs n (by omega))
      push_cast
      linarith
  exact claim T le_rfl

/-- The bound is not empty: `τ* = π/4 - c*/√K > 0` for `K > 2`. -/
theorem tau_pos {K : ℝ} (hK : 2 < K) : 0 < π / 4 - cStar K / √K := by
  have hK1 : 1 < K := by linarith
  rw [← Wv_start_tau hK, Wv_start hK]
  apply div_pos _ (by positivity)
  unfold wallCl
  have hu := u0K_pos hK1
  have ht := tStar_lt_u0 hK
  have ht0 := tStar_pos hK
  have h1 : arcsin (tStar K / u0K K) < π / 2 :=
    arcsin_lt_pi_div_two.2 ((div_lt_one hu).2 ht)
  have h2 : Cleg (cK K) (tStar K) 0 ≤ Cleg (cK K) (tStar K) (tStar K) :=
    Cleg_mono_snd (cK_sq_lt hK1) (by nlinarith [u0K_lt_one hK1]) ht0.le
  have : 0 < √K * (π / 2 - arcsin (tStar K / u0K K)) :=
    mul_pos (sqrt_pos.2 (by linarith)) (by linarith)
  linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Theorem 5 (`K > 2`): an exact `T`-query partial search algorithm has box duration at least
`τ* = π/4 - c*/√K`, i.e. `T β / √K ≥ τ*` with `sin β = √(K / N)`. -/
theorem theorem5 {K b T : ℕ} (hK : 2 < K) (hb : 0 < b)
    {E : Fin K × Fin b → H →ₗ[ℂ] H} (hE : IsQuery E) (U : ℕ → H →ₗᵢ[ℂ] H) {v : H}
    (hv : ‖v‖ = 1) (Ψ : ℕ → Fin K × Fin b → H)
    (h0 : ∀ x, Ψ 0 x = (((1 / √((K : ℝ) * b) : ℝ)) : ℂ) • v)
    (hstep : ∀ t < T, Ψ (t + 1) = query E (fun x => U t (Ψ t x)))
    (hexact : ∀ k l i j, k ≠ l → ⟪Ψ T (k, i), Ψ T (l, j)⟫_ℂ = 0) :
    π / 4 - cStar K / √(K : ℝ) ≤ boxDuration K b T := by
  obtain ⟨hX0, hn, hend, hs⟩ := trajectory (by omega) hb hE U hv Ψ h0 hstep hexact
  have hK' : (2 : ℝ) < K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  have tel := telescope hK.le (fun t => Xtrip (Ψ t)) hn hs
  have w0 : Wx K (Xtrip (Ψ 0)) = Wv K (u0K K) (u0K K) := by
    rw [hX0]; simp [Wx, uC, wC, u0K]
  have wT : Wx K (Xtrip (Ψ T)) = 0 := by
    unfold Wx
    apply Wv_of_nonpos
    rw [hend]
    unfold uC
    rw [sqrt_div' _ hK0.le]
    apply le_of_eq
    ring
  rw [w0, wT] at tel
  have hτ := Wv_start_tau hK'
  have hs0 : 0 < √(K : ℝ) := sqrt_pos.2 hK0
  unfold boxDuration
  rw [← hτ, div_le_iff₀ (by positivity)]
  calc Wv K (u0K K) (u0K K) ≤ T * (2 * betaK K b) := by linarith
    _ = T * (betaK K b / √(K : ℝ)) * (2 * √(K : ℝ)) := by field_simp

/-- Theorem 5 for `K = 2`: `T β / √2 ≥ π / (4 √2)`, i.e. `T β ≥ π / 4`. -/
theorem theorem5_two {b T : ℕ} (hb : 0 < b)
    {E : Fin 2 × Fin b → H →ₗ[ℂ] H} (hE : IsQuery E) (U : ℕ → H →ₗᵢ[ℂ] H) {v : H}
    (hv : ‖v‖ = 1) (Ψ : ℕ → Fin 2 × Fin b → H)
    (h0 : ∀ x, Ψ 0 x = (((1 / √(((2 : ℕ) : ℝ) * b) : ℝ)) : ℂ) • v)
    (hstep : ∀ t < T, Ψ (t + 1) = query E (fun x => U t (Ψ t x)))
    (hexact : ∀ k l i j, k ≠ l → ⟪Ψ T (k, i), Ψ T (l, j)⟫_ℂ = 0) :
    π / (4 * √2) ≤ boxDuration 2 b T := by
  obtain ⟨hX0, hn, hend, hs⟩ := trajectory (by omega) hb hE U hv Ψ h0 hstep hexact
  have tel := telescope le_rfl (fun t => Xtrip (Ψ t)) hn hs
  have w0 : Wx ((2 : ℕ) : ℝ) (Xtrip (Ψ 0)) = π / 2 := by
    rw [hX0]
    have : Wx ((2 : ℕ) : ℝ) (1, 0, 0) = Wv 2 (u0K 2) (u0K 2) := by simp [Wx, uC, wC, u0K]
    rw [this, Wv_start_two]
  have wT : Wx ((2 : ℕ) : ℝ) (Xtrip (Ψ T)) = 0 := by
    unfold Wx
    apply Wv_of_nonpos
    rw [hend]
    unfold uC
    rw [sqrt_div' _ (by norm_num)]
    apply le_of_eq
    ring
  rw [w0, wT] at tel
  have hs0 : 0 < √(2 : ℝ) := sqrt_pos.2 (by norm_num)
  unfold boxDuration
  push_cast
  rw [div_le_iff₀ (by positivity)]
  calc π ≤ T * (2 * betaK 2 b) * 2 := by linarith
    _ = T * (betaK 2 b / √2) * (4 * √2) := by
      field_simp
      ring

/-- Non-vacuity of `theorem5`: the exact one-query algorithm for `K = 4`, `b = 1` satisfies all hypotheses,
and the bound it gives is positive (`tau_pos`). -/
theorem theorem5_instance :
    0 < π / 4 - cStar ((4 : ℕ) : ℝ) / √((4 : ℕ) : ℝ) ∧
      π / 4 - cStar ((4 : ℕ) : ℝ) / √((4 : ℕ) : ℝ) ≤ boxDuration 4 1 1 := by
  obtain ⟨E, v, Ψ, hE, hv, h0, hstep, hexact⟩ := trajectory_instance
  refine ⟨tau_pos (by norm_num), ?_⟩
  exact theorem5 (by norm_num) (by norm_num) hE (fun _ => LinearIsometry.id) hv Ψ h0 hstep hexact

end PartialSearch
