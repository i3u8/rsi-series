import Mathlib

/-!
# Browsing trap: the feedback of satiating browser groups on the sapling layer

With `H` satiating browser groups, the feedback matrix of the sapling layer is `W h k = q h * M h k` with
`M h k = Σ_c u k c * g h c`, where `u k ≥ 0` is the browsable stock of group `k` per stage and `g h c` is the
probability that a sapling in stage `c` is eventually killed by group `h`, weighted by `1/Ψ h`. Since the kill
probabilities over all groups sum to at most one, `Σ_h Ψ h * g h c ≤ 1`. With the positive weights `y h = Ψ h / q h`
this gives `yᵀ W ≤ θ yᵀ`, and then every eigenvalue of `W` has modulus at most `θ`.
-/

namespace BrowsingTrap

open Finset

/-- The kill probabilities over all groups sum to at most one, so the browse-weighted feedback into group `k` is at
most its browsable stock `Σ_c u k c`. -/
theorem feedback_le_stock {H K : ℕ} (Ψ : Fin H → ℝ) (u : Fin H → Fin K → ℝ) (g : Fin H → Fin K → ℝ)
    (hu : ∀ k c, 0 ≤ u k c) (hg : ∀ c, ∑ h, Ψ h * g h c ≤ 1) (k : Fin H) :
    ∑ h, Ψ h * ∑ c, u k c * g h c ≤ ∑ c, u k c := by
  calc ∑ h, Ψ h * ∑ c, u k c * g h c = ∑ c, u k c * ∑ h, Ψ h * g h c := by
        simp_rw [mul_sum]; rw [sum_comm]; congr 1; ext c; congr 1; ext h; ring
    _ ≤ ∑ c, u k c * 1 := by
        gcongr with c; exact hu k c; exact hg c
    _ = ∑ c, u k c := by simp

/-- Collatz-Wielandt bound: if a nonnegative matrix has a positive left vector `y` with `yᵀ W ≤ θ yᵀ`, then
every (complex) eigenvalue of `W` has modulus at most `θ`. -/
theorem eig_le {H : ℕ} (W : Matrix (Fin H) (Fin H) ℝ) (hW : ∀ i j, 0 ≤ W i j) (y : Fin H → ℝ)
    (hy : ∀ i, 0 < y i) (θ : ℝ) (hyW : ∀ k, ∑ h, y h * W h k ≤ θ * y k) (μ : ℂ) (v : Fin H → ℂ)
    (hv : v ≠ 0) (heig : ∀ h, ∑ k, (W h k : ℂ) * v k = μ * v h) : ‖μ‖ ≤ θ := by
  have hrow : ∀ h, ‖μ‖ * ‖v h‖ ≤ ∑ k, W h k * ‖v k‖ := by
    intro h
    rw [← norm_mul, ← heig h]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    congr 1; ext k
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW h k)]
  have hpos : 0 < ∑ h, y h * ‖v h‖ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have hi' : 0 < ‖v i‖ := norm_pos_iff.mpr hi
    have : y i * ‖v i‖ ≤ ∑ h, y h * ‖v h‖ :=
      single_le_sum (f := fun h => y h * ‖v h‖) (fun h _ => mul_nonneg (hy h).le (norm_nonneg _))
        (mem_univ i)
    nlinarith [mul_pos (hy i) hi']
  have key : ‖μ‖ * ∑ h, y h * ‖v h‖ ≤ θ * ∑ h, y h * ‖v h‖ := by
    calc ‖μ‖ * ∑ h, y h * ‖v h‖ = ∑ h, y h * (‖μ‖ * ‖v h‖) := by
          rw [mul_sum]; congr 1; ext h; ring
      _ ≤ ∑ h, y h * ∑ k, W h k * ‖v k‖ := by
          gcongr with h; exact (hy h).le; exact hrow h
      _ = ∑ k, (∑ h, y h * W h k) * ‖v k‖ := by
          simp_rw [mul_sum, sum_mul]; rw [sum_comm]; congr 1; ext k; congr 1; ext h; ring
      _ ≤ ∑ k, (θ * y k) * ‖v k‖ := by
          gcongr with k; exact hyW k
      _ = θ * ∑ h, y h * ‖v h‖ := by
          rw [mul_sum]; congr 1; ext h; ring
  exact le_of_mul_le_mul_right key hpos

/-- The sapling-layer bound: with `W h k = q h * M h k`, `M h k = Σ_c u k c * g h c`, weights `y h = Ψ h / q h`
and `Σ_c u k c = θ k * y k ≤ θ * y k`, every eigenvalue of `W` has modulus at most `θ`. -/
theorem sapling_feedback {H K : ℕ} (Ψ q θk : Fin H → ℝ) (θ : ℝ) (u g : Fin H → Fin K → ℝ)
    (hΨ : ∀ h, 0 < Ψ h) (hq : ∀ h, 0 < q h) (hu : ∀ k c, 0 ≤ u k c) (hg0 : ∀ h c, 0 ≤ g h c)
    (hg : ∀ c, ∑ h, Ψ h * g h c ≤ 1) (hB : ∀ k, ∑ c, u k c = θk k * (Ψ k / q k)) (hθ : ∀ k, θk k ≤ θ)
    (μ : ℂ) (v : Fin H → ℂ) (hv : v ≠ 0)
    (heig : ∀ h, ∑ k, ((q h * ∑ c, u k c * g h c : ℝ) : ℂ) * v k = μ * v h) : ‖μ‖ ≤ θ := by
  refine eig_le (fun h k => q h * ∑ c, u k c * g h c) ?_ (fun h => Ψ h / q h) (fun h => div_pos (hΨ h) (hq h))
    θ ?_ μ v hv heig
  · intro h k
    exact mul_nonneg (hq h).le (sum_nonneg fun c _ => mul_nonneg (hu k c) (hg0 h c))
  · intro k
    have hyk : 0 < Ψ k / q k := div_pos (hΨ k) (hq k)
    calc ∑ h, Ψ h / q h * (q h * ∑ c, u k c * g h c) = ∑ h, Ψ h * ∑ c, u k c * g h c := by
          congr 1; ext h; field_simp [(hq h).ne']
      _ ≤ ∑ c, u k c := feedback_le_stock Ψ u g hu hg k
      _ = θk k * (Ψ k / q k) := hB k
      _ ≤ θ * (Ψ k / q k) := by gcongr; exact hθ k

/-- Non-vacuity: for one group the bound is attained by the only eigenvalue, `q * Σ_c u c * g c`. -/
example : ∃ (W : Matrix (Fin 1) (Fin 1) ℝ) (y : Fin 1 → ℝ), (∀ i j, 0 ≤ W i j) ∧ (∀ i, 0 < y i) ∧
    (∀ k, ∑ h, y h * W h k ≤ (1/2 : ℝ) * y k) ∧ W 0 0 = 1/2 := by
  refine ⟨fun _ _ => 1/2, fun _ => 1, fun _ _ => by norm_num, fun _ => by norm_num, fun k => by simp, rfl⟩

/-- Non-vacuity: the hypotheses of `sapling_feedback` hold for concrete values with two groups. -/
example : ∃ (Ψ q θk : Fin 2 → ℝ) (u g : Fin 2 → Fin 2 → ℝ), (∀ h, 0 < Ψ h) ∧ (∀ h, 0 < q h) ∧
    (∀ k c, 0 ≤ u k c) ∧ (∀ h c, 0 ≤ g h c) ∧ (∀ c, ∑ h, Ψ h * g h c ≤ 1) ∧
    (∀ k, ∑ c, u k c = θk k * (Ψ k / q k)) ∧ (∀ k, θk k ≤ 1/2) := by
  refine ⟨fun _ => 1, fun _ => 2, fun _ => 1/2, fun _ _ => 1/8, fun _ _ => 1/4, fun _ => by norm_num,
    fun _ => by norm_num, fun _ _ => by norm_num, fun _ _ => by norm_num, fun _ => ?_, fun _ => ?_,
    fun _ => le_rfl⟩
  · simp [Fin.sum_univ_two]; norm_num
  · simp [Fin.sum_univ_two]; norm_num

end BrowsingTrap
