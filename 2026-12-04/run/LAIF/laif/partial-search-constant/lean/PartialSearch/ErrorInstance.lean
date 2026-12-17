import PartialSearch.ErrorBound

/-!
# Partial search: an instance of Theorem 5 with bounded error

For the exact one-query algorithm at `K = 4`, `b = 1`, the four final states `2 Ψ₁(k, 0)` form an
orthonormal basis, and the measurement onto this basis errs with probability `0`. So all hypotheses of
`theorem5_error` hold with `δ = 0`. For `K = 2`, `b = 2` the exact one-query algorithm attains the bound
of `theorem5_two`.
-/

open Real Finset
open scoped InnerProductSpace

namespace PartialSearch

/-- The hypotheses of `theorem5_error` are satisfiable with error `0`. -/
theorem error_instance_zero :
    ∃ (E : Fin 4 × Fin 1 → EuclideanSpace ℂ (Fin 4 × Fin 1) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4 × Fin 1))
      (v : EuclideanSpace ℂ (Fin 4 × Fin 1)) (Ψ : ℕ → Fin 4 × Fin 1 → EuclideanSpace ℂ (Fin 4 × Fin 1))
      (A : Fin 4 → EuclideanSpace ℂ (Fin 4 × Fin 1) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4 × Fin 1)),
      IsQuery E ∧ ‖v‖ = 1 ∧
      (∀ x, Ψ 0 x = (((1 / √(((4 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) : ℝ)) : ℂ) • v) ∧
      (∀ t < 1, Ψ (t + 1) = query E (fun x => (LinearIsometry.id :
        EuclideanSpace ℂ (Fin 4 × Fin 1) →ₗᵢ[ℂ] _) (Ψ t x))) ∧
      (∀ w, ∑ i, ‖A i w‖ ^ 2 = ‖w‖ ^ 2) ∧
      1 / (((4 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) *
        ∑ x, ∑ i ∈ univ.erase x.1,
          ‖A i (((√(((4 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) : ℝ) : ℂ) • Ψ 1 x)‖ ^ 2 = 0 := by
  obtain ⟨E, v, Ψ, hE, hv, h0, hstep, hexact⟩ := exact_search_instance
  have h2 : √(((4 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) = 2 := by
    rw [show ((4 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have hn : ∀ x, ‖Ψ 1 x‖ = 1 / 2 := fun x => by
    rw [hstep 0 one_pos]
    simp only [query, LinearIsometry.id_apply]
    rw [hE.norm_query, h0, norm_smul, hv, h2, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  set g : Fin 4 → EuclideanSpace ℂ (Fin 4 × Fin 1) := fun k => (2 : ℂ) • Ψ 1 (k, 0) with hg
  have hgo : Orthonormal ℂ g := by
    rw [orthonormal_iff_ite]
    intro k l
    split_ifs with h
    · subst h
      rw [hg, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hn, map_ofNat]
      norm_num
    · rw [hg, inner_smul_left, inner_smul_right, hexact k l 0 0 h]
      simp
  have hcard : Fintype.card (Fin 4) = Module.finrank ℂ (EuclideanSpace ℂ (Fin 4 × Fin 1)) := by
    simp
  set OB := OrthonormalBasis.mk hgo
    (hgo.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge with hOB
  have hOBg : ∀ i, OB i = g i := fun i => by rw [hOB, OrthonormalBasis.coe_mk]
  set A : Fin 4 → EuclideanSpace ℂ (Fin 4 × Fin 1) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4 × Fin 1) :=
    fun i => (innerₛₗ ℂ (g i)).smulRight (g i) with hAdef
  have hAn : ∀ i w, ‖A i w‖ = ‖⟪g i, w⟫_ℂ‖ := fun i w => by
    simp only [hAdef, LinearMap.smulRight_apply, innerₛₗ_apply_apply, norm_smul, hgo.1 i, mul_one]
  refine ⟨E, v, Ψ, A, hE, hv, h0, hstep, fun w => ?_, ?_⟩
  · simp only [hAn, ← hOBg]
    exact OB.sum_sq_norm_inner_right w
  · have hz : ∀ x : Fin 4 × Fin 1, ∀ i ∈ univ.erase x.1,
        ‖A i (((√(((4 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) : ℝ) : ℂ) • Ψ 1 x)‖ ^ 2 = 0 := fun x i hi => by
      have hx : x = (x.1, 0) := Prod.ext rfl (Subsingleton.elim _ _)
      have hix : i ≠ x.1 := ne_of_mem_erase hi
      rw [hAn, h2, hx]
      have : (((2 : ℝ) : ℂ)) • Ψ 1 (x.1, 0) = g x.1 := by rw [hg]; norm_num
      rw [this, orthonormal_iff_ite.1 hgo, if_neg hix]
      simp
    rw [sum_eq_zero fun x _ => sum_eq_zero (hz x), mul_zero]

/-- With error `0`, `theorem5_error` applies to this instance for every `ε > 0`. -/
theorem error_instance_bound {ε : ℝ} (hε : 0 < ε) :
    π / 4 - cStar ((4 : ℕ) : ℝ) / √((4 : ℕ) : ℝ) - ε ≤ boxDuration 4 1 1 := by
  obtain ⟨E, v, Ψ, A, hE, hv, h0, hstep, hA, herr⟩ := error_instance_zero
  obtain ⟨δ₀, hδ₀, hc⟩ := theorem5_error (H := EuclideanSpace ℂ (Fin 4 × Fin 1))
    (K := 4) (b := 1) (by norm_num) (by norm_num) hε
  exact hc 1 hE (fun _ => LinearIsometry.id) hv Ψ h0 hstep A hA hδ₀.le herr.le

/-- An exact one-query algorithm for `K = 2`, `b = 2` (search among four items). -/
theorem exact_two_instance :
    ∃ (E : Fin 2 × Fin 2 → EuclideanSpace ℂ (Fin 2 × Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2 × Fin 2))
      (v : EuclideanSpace ℂ (Fin 2 × Fin 2)) (Ψ : ℕ → Fin 2 × Fin 2 → EuclideanSpace ℂ (Fin 2 × Fin 2)),
      IsQuery E ∧ ‖v‖ = 1 ∧
      (∀ x, Ψ 0 x = (((1 / √(((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) : ℝ)) : ℂ) • v) ∧
      (∀ t < 1, Ψ (t + 1) = query E (fun x => (LinearIsometry.id :
        EuclideanSpace ℂ (Fin 2 × Fin 2) →ₗᵢ[ℂ] _) (Ψ t x))) ∧
      (∀ k l i j, k ≠ l → ⟪Ψ 1 (k, i), Ψ 1 (l, j)⟫_ℂ = 0) := by
  classical
  set e : Fin 2 × Fin 2 → EuclideanSpace ℂ (Fin 2 × Fin 2) := fun i => EuclideanSpace.single i 1
  have he : Orthonormal ℂ e := EuclideanSpace.orthonormal_single
  have hii : ∀ i j, ⟪e i, e j⟫_ℂ = if i = j then 1 else 0 := orthonormal_iff_ite.1 he
  set E : Fin 2 × Fin 2 → EuclideanSpace ℂ (Fin 2 × Fin 2) →ₗ[ℂ] _ :=
    fun x => (innerₛₗ ℂ (e x)).smulRight (e x)
  have hE : IsQuery E := isQuery_rankOne e he
  set v : EuclideanSpace ℂ (Fin 2 × Fin 2) := ∑ y, (1 / 2 : ℂ) • e y
  have hev : ∀ z, ⟪e z, v⟫_ℂ = 1 / 2 := fun z => by
    simp [v, inner_sum, inner_smul_right, hii]
  have hEv : ∀ z, E z v = (1 / 2 : ℂ) • e z := fun z => by
    simp only [E, LinearMap.smulRight_apply, innerₛₗ_apply_apply, hev]
  have hvv : ⟪v, v⟫_ℂ = 1 := by
    calc ⟪v, v⟫_ℂ = ⟪∑ y, (1 / 2 : ℂ) • e y, v⟫_ℂ := rfl
      _ = ∑ y, (starRingEnd ℂ) (1 / 2) * ⟪e y, v⟫_ℂ := by
        rw [sum_inner]; simp only [inner_smul_left]
      _ = 1 := by
        simp only [hev, map_div₀, map_one, map_ofNat, sum_const, card_univ, Fintype.card_prod,
          Fintype.card_fin, nsmul_eq_mul]
        norm_num
  have hv : ‖v‖ = 1 := by
    have h := inner_self_eq_norm_sq (𝕜 := ℂ) v
    rw [hvv, RCLike.one_re] at h
    nlinarith [norm_nonneg v]
  have hq4 : ∀ z, ⟪E z v, E z v⟫_ℂ = 1 / 4 := fun z => by
    rw [hEv, inner_smul_left, inner_smul_right, hii, if_pos rfl, map_div₀, map_one, map_ofNat]
    norm_num
  set c : ℂ := (((1 / √(((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) : ℝ)) : ℂ)
  refine ⟨E, v, fun t x => if t = 0 then c • v else c • v - (2 : ℂ) • E x (c • v), hE, hv,
    fun x => by simp, fun t ht => ?_, fun k l i j hkl => ?_⟩
  · obtain rfl : t = 0 := by omega
    funext x; simp [query]
  · have hx : (k, i) ≠ (l, j) := fun h => hkl (Prod.ext_iff.1 h).1
    simp only [one_ne_zero, ite_false, map_smul]
    rw [show c • v - (2 : ℂ) • c • E (k, i) v = c • (v - (2 : ℂ) • E (k, i) v) by
          rw [smul_sub, smul_comm],
        show c • v - (2 : ℂ) • c • E (l, j) v = c • (v - (2 : ℂ) • E (l, j) v) by
          rw [smul_sub, smul_comm],
        inner_smul_left, inner_smul_right, grover_orth hE hvv hq4 hx]
    ring

/-- Non-vacuity of `theorem5_two`: the exact one-query algorithm for `K = 2`, `b = 2` satisfies its
hypotheses, and the bound `π / (4 √2)` is attained (`β = π / 4`). -/
theorem theorem5_two_instance : π / (4 * √2) ≤ boxDuration 2 2 1 ∧ boxDuration 2 2 1 = π / (4 * √2) := by
  obtain ⟨E, v, Ψ, hE, hv, h0, hstep, hexact⟩ := exact_two_instance
  refine ⟨theorem5_two (by norm_num) hE (fun _ => LinearIsometry.id) hv Ψ h0 hstep hexact, ?_⟩
  unfold boxDuration betaK
  have : √(((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ))) = √2 / 2 := by
    rw [show ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) = 2 / 2 ^ 2 by norm_num,
      sqrt_div' _ (by norm_num), sqrt_sq (by norm_num)]
  rw [this, ← sin_pi_div_four, arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]
  push_cast
  field_simp

end PartialSearch
