import Mathlib

/-!
# Cull sign rule for stage-structured herbivores: the algebraic core

At fixed saplings, a cull on a cut stage of species `s₀` scales the downstream residence times by `λ`.
Per unit change of `log λ`, the changes `b` of the log birth rates and `z` of the log regulators satisfy
`z ℓ = η ℓ * ((Θ *ᵥ b) ℓ + Θ ℓ s₀ * (1 - U ℓ))` and `δ_{s s₀} + (ε *ᵥ z) s = 0`.
The browsing pressure changes by `ω ⬝ᵥ b + ω s₀ * (1 - Uβ)`.
-/

open Matrix

namespace StageCascade

variable {m r : Type*} [Fintype m] [Fintype r] [DecidableEq m] [DecidableEq r]

/-- Unit vector of the culled species. -/
def e (s₀ : m) : m → ℝ := Pi.single s₀ 1

/-- Species–regulator matrix `K = -ε diag η`. -/
def K (ε : Matrix m r ℝ) (η : r → ℝ) : Matrix m r ℝ := -(ε * diagonal η)

/-- Species–species regulation matrix `M = K Θ`. -/
def M (ε : Matrix m r ℝ) (η : r → ℝ) (Θ : Matrix r m ℝ) : Matrix m m ℝ := K ε η * Θ

/-- Linearized equilibrium conditions at fixed saplings. -/
def Linearized (ε : Matrix m r ℝ) (η : r → ℝ) (Θ : Matrix r m ℝ) (U : r → ℝ) (s₀ : m)
    (b : m → ℝ) (z : r → ℝ) : Prop :=
  (∀ ℓ, z ℓ = η ℓ * ((Θ *ᵥ b) ℓ + Θ ℓ s₀ * (1 - U ℓ))) ∧ (∀ s, e s₀ s + (ε *ᵥ z) s = 0)

/-- Browsing response per unit change of `log λ`. -/
def response (ω : m → ℝ) (s₀ : m) (Uβ : ℝ) (b : m → ℝ) : ℝ := ω ⬝ᵥ b + ω s₀ * (1 - Uβ)

lemma M_mulVec (ε : Matrix m r ℝ) (η : r → ℝ) (Θ : Matrix r m ℝ) (U : r → ℝ) (s₀ : m)
    (b : m → ℝ) (z : r → ℝ) (h : Linearized ε η Θ U s₀ b z) :
    M ε η Θ *ᵥ b = e s₀ - K ε η *ᵥ (fun ℓ => Θ ℓ s₀ * (1 - U ℓ)) := by
  obtain ⟨hz, hR⟩ := h
  have hz' : z = diagonal η *ᵥ (Θ *ᵥ b + fun ℓ => Θ ℓ s₀ * (1 - U ℓ)) := by
    funext ℓ; rw [hz ℓ, mulVec_diagonal]; rfl
  have hR' : e s₀ + ε *ᵥ z = 0 := funext hR
  rw [hz', mulVec_mulVec] at hR'
  have : K ε η *ᵥ (Θ *ᵥ b + fun ℓ => Θ ℓ s₀ * (1 - U ℓ)) = e s₀ := by
    rw [K, neg_mulVec]; rw [add_comm] at hR'; exact neg_eq_of_add_eq_zero_right hR'
  show (K ε η * Θ) *ᵥ b = _
  rw [← mulVec_mulVec, ← this, mulVec_add]; abel

/-- **Theorem 2 (algebraic core).** The browsing response is the unstructured press response plus two stage
terms. -/
theorem web_response (ε : Matrix m r ℝ) (η : r → ℝ) (Θ : Matrix r m ℝ) (U : r → ℝ) (s₀ : m)
    (ω : m → ℝ) (Uβ : ℝ) (b : m → ℝ) (z : r → ℝ) (hM : IsUnit (M ε η Θ).det)
    (h : Linearized ε η Θ U s₀ b z) :
    response ω s₀ Uβ b = ω ⬝ᵥ ((M ε η Θ)⁻¹ *ᵥ e s₀)
      + ω ⬝ᵥ ((M ε η Θ)⁻¹ *ᵥ (K ε η *ᵥ fun ℓ => Θ ℓ s₀ * U ℓ)) - ω s₀ * Uβ := by
  have hb : b = (M ε η Θ)⁻¹ *ᵥ (e s₀ - K ε η *ᵥ (fun ℓ => Θ ℓ s₀ * (1 - U ℓ))) := by
    rw [← M_mulVec ε η Θ U s₀ b z h, mulVec_mulVec, nonsing_inv_mul _ hM, one_mulVec]
  have hc : (fun ℓ => Θ ℓ s₀ * (1 - U ℓ)) = Θ *ᵥ e s₀ - fun ℓ => Θ ℓ s₀ * U ℓ := by
    funext ℓ; simp [e, mulVec_single, mul_sub]
  have hMe : (M ε η Θ)⁻¹ *ᵥ (K ε η *ᵥ (Θ *ᵥ e s₀)) = e s₀ := by
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, show K ε η * Θ = M ε η Θ from rfl,
      nonsing_inv_mul _ hM, one_mulVec]
  rw [response, hb, hc]
  simp only [mulVec_sub, dotProduct_sub]
  rw [hMe]
  simp only [e, dotProduct_single, mul_one]
  ring

/-- A cull (`δ < 0`) raises the browsing pressure iff the response is negative. -/
theorem browsing_rises_iff {R δ : ℝ} (hδ : δ < 0) : 0 < R * δ ↔ R < 0 :=
  ⟨fun h => by
    by_contra hR; push_neg at hR; linarith [mul_nonpos_of_nonneg_of_nonpos hR hδ.le],
   fun h => mul_pos_of_neg_of_neg h hδ⟩

/-- **Theorem 1 (algebraic core), one species.** With `E = -∑ ε η` and weights `w = ε η / ∑ ε η`,
the browsing response is `1/E + ∑ w U - Uβ`. -/
theorem one_species_response (ε η U z : r → ℝ) (b Uβ : ℝ) (hE : ∑ ℓ, ε ℓ * η ℓ ≠ 0)
    (hz : ∀ ℓ, z ℓ = η ℓ * (b + (1 - U ℓ))) (hR : 1 + ∑ ℓ, ε ℓ * z ℓ = 0) :
    b + (1 - Uβ) = 1 / (-∑ ℓ, ε ℓ * η ℓ)
      + ∑ ℓ, (ε ℓ * η ℓ / ∑ k, ε k * η k) * U ℓ - Uβ := by
  have h1 : ∑ ℓ, ε ℓ * z ℓ = (b + 1) * ∑ ℓ, ε ℓ * η ℓ - ∑ ℓ, ε ℓ * η ℓ * U ℓ := by
    simp only [hz, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ℓ _ => by ring
  have h2 : ∑ ℓ, (ε ℓ * η ℓ / ∑ k, ε k * η k) * U ℓ = (∑ ℓ, ε ℓ * η ℓ * U ℓ) / ∑ k, ε k * η k := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun ℓ _ => by ring
  rw [h2, one_div_neg_eq_neg_one_div]
  rw [h1] at hR
  field_simp
  linarith

/-- **Determinant factorization.** With `J = H + (σ' H_s) βᵀ`, `det J = det H · Φ_s`, where
`Φ_s = 1 + β ⬝ᵥ H⁻¹ (σ' H_s)` is the slope of the scalar equilibrium function. -/
theorem det_factor {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℝ) (hH : IsUnit H.det)
    (u β : n → ℝ) :
    (H + replicateCol Unit u * replicateRow Unit β).det = H.det * (1 + β ⬝ᵥ (H⁻¹ *ᵥ u)) := by
  rw [det_add_replicateCol_mul_replicateRow hH]
  congr 1
  rw [Matrix.det_unique, ← replicateRow_vecMul, Matrix.add_apply, replicateRow_mul_replicateCol_apply,
    one_apply_eq, dotProduct_mulVec]

/-- **Transversality from stability.** If `det (-J) > 0` and `det (-H) > 0` (both hold when `J` and `H` are
stable), then `Φ_s > 0`. -/
theorem slope_pos {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℝ) (u β : n → ℝ)
    (hJ : 0 < (-(H + replicateCol Unit u * replicateRow Unit β)).det) (hH : 0 < (-H).det) :
    0 < 1 + β ⬝ᵥ (H⁻¹ *ᵥ u) := by
  have hH0 : H.det ≠ 0 := by
    intro h0; rw [det_neg, h0, mul_zero] at hH; exact lt_irrefl _ hH
  rw [det_neg, det_factor H (isUnit_iff_ne_zero.mpr hH0)] at hJ
  rw [det_neg] at hH
  have : 0 < (-1 : ℝ) ^ Fintype.card n * H.det * (1 + β ⬝ᵥ (H⁻¹ *ᵥ u)) := by linarith
  exact pos_of_mul_pos_right this hH.le

/-! ## Non-vacuity -/

/-- The linearized conditions have solutions (one species, one regulator, `ε = 1`, `η = -2`, `U = 1/2`,
`b = 0`, `z = -1`). -/
example : Linearized (m := Unit) (r := Unit) (fun _ _ => 1) (fun _ => -2) (fun _ _ => 1) (fun _ => 1/2) ()
    (fun _ => 0) (fun _ => -1) := by
  refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> simp [mulVec, dotProduct, e] <;> norm_num

/-- The criterion can go either way: the response `1/E + ∑ w U - Uβ` is negative for one choice of shares and
positive for another. -/
example : (1 / (-(1 * (-4 : ℝ))) + (1 * (-4) / (1 * (-4))) * 0 - 1 < 0) ∧
    (0 < 1 / (-(1 * (-4 : ℝ))) + (1 * (-4) / (1 * (-4))) * 1 - 1) := by norm_num

/-- `slope_pos` has satisfiable hypotheses: `H = -1`, `u = 0`, `β = 0` in dimension one. -/
example : 0 < (-((-1 : Matrix Unit Unit ℝ) + replicateCol Unit 0 * replicateRow Unit 0)).det ∧
    0 < (-(-1 : Matrix Unit Unit ℝ)).det := by simp

end StageCascade
