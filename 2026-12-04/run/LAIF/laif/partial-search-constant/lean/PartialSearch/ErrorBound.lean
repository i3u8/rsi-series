import PartialSearch.Theorem5
import PartialSearch.BoundedError

/-!
# Partial search: Theorem 5 with bounded error

* `Wv_small`: `W ≤ ε` on `Ω` near `u = 0` (uniform continuity of `W` and `W(0, w) = 0`).
* `trajectory_steps`: the trajectory facts of `trajectory` that do not use exactness.
* `end_u_le`: Lemma D for the final state: if the final measurement (Kraus operators `A_i`) errs with
  average probability at most `δ` over the `N = K b` inputs, the end point has `u_T ≤ √δ`.
* `theorem5_error`: for every `ε > 0` there is `δ₀ > 0` such that every `T`-query algorithm with average
  error at most `δ₀` has box duration `T β / √K ≥ τ* - ε` (`K > 2`); `theorem5_error_two` is the case
  `K = 2`, with `τ* = π / (4 √2)`.
-/

open Real Finset
open scoped InnerProductSpace

namespace PartialSearch

/-- Near `u = 0`, `W` is small on `Ω`. -/
theorem Wv_small {K ε : ℝ} (hK : 2 ≤ K) (hε : 0 < ε) :
    ∃ δ > 0, ∀ u w, u < δ → u ≤ w → 0 ≤ Vsq (cK K) u w → Wv K u w ≤ ε := by
  obtain ⟨δ, hδ, hW⟩ := Wv_cont_ge hK hε
  refine ⟨δ, hδ, fun u w hu huw hV => ?_⟩
  rcases le_or_gt u 0 with h | h
  · rw [Wv_of_nonpos h]; exact hε.le
  have hK1 : 1 < K := by linarith
  have hm := mK_pos hK1
  have hm2 := mK_sq hK1
  have hc0 := cK_nonneg hK
  have hc1 := cK_le_one (show 0 < K by linarith)
  have hwm : w - min w (mK K) ≤ u := by
    rcases le_total w (mK K) with h1 | h1
    · rw [min_eq_left h1]; linarith
    · rw [min_eq_right h1]
      rw [Vsq_eq] at hV
      have h2 : (w - cK K * u) ^ 2 ≤ mK K ^ 2 := by
        rw [hm2]; nlinarith [sq_nonneg u, sq_nonneg (cK K)]
      have h3 : w - cK K * u ≤ mK K := by
        by_contra h4; push_neg at h4; nlinarith
      nlinarith
  have hw0 : 0 ≤ min w (mK K) := le_min (h.le.trans huw) hm.le
  have h0V : 0 ≤ Vsq (cK K) 0 (min w (mK K)) := by
    rw [Vsq_comm, Vsq_wall_zero, ← hm2]
    have := min_le_right w (mK K)
    nlinarith
  have hw1 : 0 ≤ w - min w (mK K) := by linarith [min_le_left w (mK K)]
  have key := hW u w 0 (min w (mK K)) h.le huw hV le_rfl hw0 h0V
    (by rw [sub_zero, abs_of_pos h]; exact hu) (by rw [abs_of_nonneg hw1]; linarith)
  rw [Wv_of_nonpos le_rfl] at key
  linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The trajectory facts that hold without exactness. -/
theorem trajectory_steps {K b T : ℕ} (hK : 1 < K) (hb : 0 < b)
    {E : Fin K × Fin b → H →ₗ[ℂ] H} (hE : IsQuery E) (U : ℕ → H →ₗᵢ[ℂ] H) {v : H}
    (hv : ‖v‖ = 1) (Ψ : ℕ → Fin K × Fin b → H)
    (h0 : ∀ x, Ψ 0 x = (((1 / √((K : ℝ) * b) : ℝ)) : ℂ) • v)
    (hstep : ∀ t < T, Ψ (t + 1) = query E (fun x => U t (Ψ t x))) :
    Xtrip (Ψ 0) = (1, 0, 0) ∧
      (∀ t ≤ T, (Xtrip (Ψ t)).1 ^ 2 + (Xtrip (Ψ t)).2.1 ^ 2 + (Xtrip (Ψ t)).2.2 ^ 2 = 1) ∧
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
  refine ⟨?_, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨sp, sq, sr⟩ := start_values (K := K) (b := b) ((((1 / √((K : ℝ) * b) : ℝ)) : ℂ) • v)
    rw [← hc] at sp sq sr
    have h2 : l2 (P2 (Ψ 0)) = 0 := by rw [l2_P2_eq hK, sq, mul_zero]
    have h1 : l2 (P1 (Ψ 0)) = 1 := by rw [← hl0]; exact sp
    have h3 : l2 (P3 (Ψ 0)) = 0 := sr
    simp only [Xtrip, h1, h2, h3]
  · simp only [Xtrip]
    rw [← l2_sq_decomp_raw, hl t ht, one_pow]
  · rw [hstep t ht]
    exact boxStep_of_query hK hE (U t) (Ψ t)

lemma mean_smul {ι : Type*} [Fintype ι] (v : ι → H) (c : ℂ) :
    mean (fun i => c • v i) = c • mean v := by
  unfold mean; rw [← smul_sum, smul_comm]

lemma l2_P2_sq_sum {K b : ℕ} (Φ : Fin K × Fin b → H) :
    l2 (P2 Φ) ^ 2 = b * ∑ k, ‖bavg Φ k - gavg Φ‖ ^ 2 := by
  rw [l2, sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [P2, Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_sum]

/-- Lemma D at the end of the trajectory: `u_T ≤ √δ`. -/
theorem end_u_le {K b : ℕ} (hK : 1 < K) (hb : 0 < b) (A : Fin K → H →ₗ[ℂ] H)
    (hA : ∀ v, ∑ i, ‖A i v‖ ^ 2 = ‖v‖ ^ 2) (Φ : Fin K × Fin b → H) {δ : ℝ}
    (herr : 1 / ((K : ℝ) * b) *
      ∑ x, ∑ i ∈ univ.erase x.1, ‖A i (((√((K : ℝ) * b) : ℝ) : ℂ) • Φ x)‖ ^ 2 ≤ δ) :
    uC K (Xtrip Φ).1 (Xtrip Φ).2.1 ≤ √δ := by
  have : NeZero K := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  have hN : (0 : ℝ) < K * b := by positivity
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (1 : ℝ) < K := by exact_mod_cast hK
    linarith
  set c : ℂ := ((√((K : ℝ) * b) : ℝ) : ℂ) with hcdef
  have hc : ‖c‖ = √((K : ℝ) * b) := by
    rw [hcdef, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)]
  have h1 := lemmaD_herr (by omega) hb A (fun x => c • Φ x) herr
  have hbav : ∀ j, (mean fun k => c • Φ (j, k)) = c • bavg Φ j := fun j => mean_smul _ c
  have hmean : mean (fun j => mean fun k => c • Φ (j, k)) = c • gavg Φ := by
    have := mean_bavg (K := K) (b := b) (fun x => c • Φ x)
    unfold bavg gavg at this
    rw [this]; exact mean_smul Φ c
  have hss0 : 0 ≤ ss Φ := div_nonneg (l2_nonneg _) (sqrt_nonneg _)
  have hs : (K : ℝ) * (K - 1) * ss Φ ^ 2 =
      ∑ j, ‖(mean fun k => c • Φ (j, k)) - mean (fun j => mean fun k => c • Φ (j, k))‖ ^ 2 := by
    rw [hmean]
    simp only [hbav, ← smul_sub, norm_smul, mul_pow, hc, sq_sqrt hN.le, ← mul_sum]
    rw [mul_assoc, ss_sq hK, l2_P2_sq_sum]
    ring
  have h2 := lemmaD hK A hA (fun j => mean fun k => c • Φ (j, k)) hss0 hs h1
  rw [hmean, norm_smul, hc] at h2
  have hp : l2 (P1 Φ) = √((K : ℝ) * b) * ‖gavg Φ‖ := by
    rw [← sqrt_sq (l2_nonneg _), l2_P1_sq, sqrt_mul hN.le, sqrt_sq (norm_nonneg _)]
  have hK0 : (0 : ℝ) < K := by
    have : (1 : ℝ) < K := by exact_mod_cast hK
    linarith
  simp only [Xtrip]
  rw [l2_P2_eq hK]
  unfold uC
  have e : √(((K : ℝ) - 1) / K) * l2 (P1 Φ) - 1 / √(K : ℝ) * (√((K : ℝ) - 1) * ss Φ) =
      √(((K : ℝ) - 1) / K) * (l2 (P1 Φ) - ss Φ) := by
    rw [sqrt_div' _ hK0.le]; ring
  rw [e, hp]
  exact h2

/-- The telescoped bound with bounded error, for every `K ≥ 2`: `W(u₀, u₀) - 2√K ε ≤ T · 2β`. -/
theorem error_core {K b : ℕ} (hK : 2 ≤ K) (hb : 0 < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ (T : ℕ) {E : Fin K × Fin b → H →ₗ[ℂ] H}, IsQuery E → ∀ (U : ℕ → H →ₗᵢ[ℂ] H) {v : H},
      ‖v‖ = 1 → ∀ (Ψ : ℕ → Fin K × Fin b → H),
      (∀ x, Ψ 0 x = (((1 / √((K : ℝ) * b) : ℝ)) : ℂ) • v) →
      (∀ t < T, Ψ (t + 1) = query E (fun x => U t (Ψ t x))) →
      ∀ (A : Fin K → H →ₗ[ℂ] H), (∀ v, ∑ i, ‖A i v‖ ^ 2 = ‖v‖ ^ 2) → ∀ {δ : ℝ}, δ ≤ δ₀ →
      1 / ((K : ℝ) * b) *
        ∑ x, ∑ i ∈ univ.erase x.1, ‖A i (((√((K : ℝ) * b) : ℝ) : ℂ) • Ψ T x)‖ ^ 2 ≤ δ →
      Wv K (u0K K) (u0K K) - 2 * √(K : ℝ) * ε ≤ T * (2 * betaK K b) := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hs0 : 0 < √(K : ℝ) := sqrt_pos.2 hK0
  obtain ⟨δ1, hδ1, hsmall⟩ := Wv_small hK' (mul_pos (mul_pos two_pos hs0) hε)
  refine ⟨(δ1 / 2) ^ 2, by positivity, fun T E hE U v hv Ψ h0 hstep A hA δ hδ herr => ?_⟩
  obtain ⟨hX0, hn, hs⟩ := trajectory_steps (by omega) hb hE U hv Ψ h0 hstep
  have tel := telescope hK (fun t => Xtrip (Ψ t)) hn hs
  have w0 : Wx K (Xtrip (Ψ 0)) = Wv K (u0K K) (u0K K) := by
    rw [hX0]; simp [Wx, uC, wC, u0K]
  have hu := end_u_le (by omega) hb A hA (Ψ T) herr
  have hδ0 : 0 ≤ δ := le_trans (mul_nonneg (by positivity)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)) herr
  have hsq : √δ ≤ δ1 / 2 := by
    rw [show δ1 / 2 = √((δ1 / 2) ^ 2) by rw [sqrt_sq (by positivity)]]
    exact sqrt_le_sqrt hδ
  have hT := hn T le_rfl
  set P := (Xtrip (Ψ T)).1
  set Q := (Xtrip (Ψ T)).2.1
  have hQ : 0 ≤ Q := l2_nonneg _
  have hV : 0 ≤ Vsq (cK K) (uC K P Q) (wC K P Q) := by
    rw [Vsq_coords (by linarith)]
    have : 0 ≤ 1 - P ^ 2 - Q ^ 2 := by nlinarith [sq_nonneg (Xtrip (Ψ T)).2.2]
    have : 0 < 4 * ((K : ℝ) - 1) / (K : ℝ) ^ 2 := by
      have : (0 : ℝ) < (K : ℝ) - 1 := by linarith
      positivity
    positivity
  have hWT := hsmall (uC K P Q) (wC K P Q) (by linarith) (uC_le_wC hQ) hV
  have hWT' : Wx K (Xtrip (Ψ T)) ≤ 2 * √(K : ℝ) * ε := hWT
  rw [w0] at tel
  linarith

/-- Theorem 5 with bounded error (`K > 2`): for every `ε > 0` there is `δ₀ > 0` such that every
`T`-query algorithm with average error at most `δ₀` has `T β / √K ≥ τ* - ε`. -/
theorem theorem5_error {K b : ℕ} (hK : 2 < K) (hb : 0 < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ (T : ℕ) {E : Fin K × Fin b → H →ₗ[ℂ] H}, IsQuery E → ∀ (U : ℕ → H →ₗᵢ[ℂ] H) {v : H},
      ‖v‖ = 1 → ∀ (Ψ : ℕ → Fin K × Fin b → H),
      (∀ x, Ψ 0 x = (((1 / √((K : ℝ) * b) : ℝ)) : ℂ) • v) →
      (∀ t < T, Ψ (t + 1) = query E (fun x => U t (Ψ t x))) →
      ∀ (A : Fin K → H →ₗ[ℂ] H), (∀ v, ∑ i, ‖A i v‖ ^ 2 = ‖v‖ ^ 2) → ∀ {δ : ℝ}, δ ≤ δ₀ →
      1 / ((K : ℝ) * b) *
        ∑ x, ∑ i ∈ univ.erase x.1, ‖A i (((√((K : ℝ) * b) : ℝ) : ℂ) • Ψ T x)‖ ^ 2 ≤ δ →
      π / 4 - cStar K / √(K : ℝ) - ε ≤ boxDuration K b T := by
  obtain ⟨δ₀, hδ₀, hc⟩ := error_core (H := H) hK.le hb hε
  refine ⟨δ₀, hδ₀, fun T E hE U v hv Ψ h0 hstep A hA δ hδ herr => ?_⟩
  have key := hc T hE U hv Ψ h0 hstep A hA hδ herr
  have hK' : (2 : ℝ) < K := by exact_mod_cast hK
  have hs0 : 0 < √(K : ℝ) := sqrt_pos.2 (by linarith)
  have hτ := Wv_start_tau hK'
  unfold boxDuration
  have e : π / 4 - cStar K / √(K : ℝ) - ε =
      (Wv K (u0K K) (u0K K) - 2 * √(K : ℝ) * ε) / (2 * √(K : ℝ)) := by
    rw [← hτ]; field_simp
  rw [e, div_le_iff₀ (by positivity)]
  calc Wv K (u0K K) (u0K K) - 2 * √(K : ℝ) * ε ≤ T * (2 * betaK K b) := key
    _ = T * (betaK K b / √(K : ℝ)) * (2 * √(K : ℝ)) := by field_simp

/-- Theorem 5 with bounded error for `K = 2`: `T β / √2 ≥ π / (4 √2) - ε` for average error at most `δ₀`. -/
theorem theorem5_error_two {b : ℕ} (hb : 0 < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ (T : ℕ) {E : Fin 2 × Fin b → H →ₗ[ℂ] H}, IsQuery E → ∀ (U : ℕ → H →ₗᵢ[ℂ] H) {v : H},
      ‖v‖ = 1 → ∀ (Ψ : ℕ → Fin 2 × Fin b → H),
      (∀ x, Ψ 0 x = (((1 / √(((2 : ℕ) : ℝ) * b) : ℝ)) : ℂ) • v) →
      (∀ t < T, Ψ (t + 1) = query E (fun x => U t (Ψ t x))) →
      ∀ (A : Fin 2 → H →ₗ[ℂ] H), (∀ v, ∑ i, ‖A i v‖ ^ 2 = ‖v‖ ^ 2) → ∀ {δ : ℝ}, δ ≤ δ₀ →
      1 / (((2 : ℕ) : ℝ) * b) *
        ∑ x, ∑ i ∈ univ.erase x.1, ‖A i (((√(((2 : ℕ) : ℝ) * b) : ℝ) : ℂ) • Ψ T x)‖ ^ 2 ≤ δ →
      π / (4 * √2) - ε ≤ boxDuration 2 b T := by
  obtain ⟨δ₀, hδ₀, hc⟩ := error_core (H := H) le_rfl hb hε
  refine ⟨δ₀, hδ₀, fun T E hE U v hv Ψ h0 hstep A hA δ hδ herr => ?_⟩
  have key := hc T hE U hv Ψ h0 hstep A hA hδ herr
  have h2 : Wv ((2 : ℕ) : ℝ) (u0K ((2 : ℕ) : ℝ)) (u0K ((2 : ℕ) : ℝ)) = π / 2 := by
    push_cast; exact Wv_start_two
  rw [h2] at key
  push_cast at key
  have hs0 : 0 < √(2 : ℝ) := sqrt_pos.2 (by norm_num)
  unfold boxDuration
  push_cast
  have e : π / (4 * √2) - ε = (π / 2 - 2 * √2 * ε) / (2 * √2) := by field_simp; ring
  rw [e, div_le_iff₀ (by positivity)]
  calc π / 2 - 2 * √2 * ε ≤ T * (2 * betaK 2 b) := key
    _ = T * (betaK 2 b / √2) * (2 * √2) := by field_simp

/-- Content of `Wv_small`: `W` is positive at the start `(u₀, u₀)` (`K = 4`), so `W ≤ ε` fails away from
`u = 0`. The hypotheses of `theorem5_error` with error `0` are realized in `error_instance_zero`. -/
theorem error_instance : 0 < Wv 4 (u0K 4) (u0K 4) := by
  have h := tau_pos (K := 4) (by norm_num)
  rw [← Wv_start_tau (K := 4) (by norm_num)] at h
  have : 0 < 2 * √(4 : ℝ) := by positivity
  exact (div_pos_iff_of_pos_right this).1 h

end PartialSearch
