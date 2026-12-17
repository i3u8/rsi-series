import Mathlib

/-!
# Dispersal-induced growth: the itinerary count for system (41) at small dispersal

In system (41) season `k` has rate `a` at patch `k` and a single migration edge `k → k + 1`. Along a lineage let
`φ q ∈ {0, 1, 2}` be the offset of its patch from the season at step `q`. A step earns `a` iff `φ q = 0`; a jump is
possible only at `φ q = 0` and keeps `φ = 0`; without a jump `φ` runs `0 → 2 → 1 → 0`. On a closed itinerary of `n`
steps with `J` jumps, the number `N` of steps at offset `0` satisfies `3 N = n + 2 J`. With `n = 3 ℓ` steps of weight
`a / 3` or `b / 3`, the total weight minus `κ J` equals `ℓ (a + 2 b) / 3 + J (2 (a − b) / 9 − κ)`, which gives the
critical exponent `κ* = a / 3` when `a + 2 b < 0 < a`.
-/

namespace DispersalGrowth

open Finset

theorem sum_shift {n : ℕ} [NeZero n] (f : Fin n → ℤ) : ∑ q, f (q + 1) = ∑ q, f q :=
  Fintype.sum_equiv (Equiv.addRight (1 : Fin n)) _ _ (fun _ => rfl)

/-- The count `3 N = n + 2 J` for closed itineraries of system (41). -/
theorem count_41 {n : ℕ} [NeZero n] (φ : Fin n → ℤ) (jump : Fin n → Bool)
    (hj : ∀ q, jump q = true → φ q = 0 ∧ φ (q + 1) = 0)
    (hn : ∀ q, jump q = false → φ (q + 1) = if φ q = 0 then 2 else φ q - 1) :
    3 * (univ.filter (fun q => φ q = 0)).card = n + 2 * (univ.filter (fun q => jump q = true)).card := by
  have key : ∀ q, φ (q + 1) - φ q =
      2 * (if φ q = 0 ∧ jump q = false then (1 : ℤ) else 0) - (if φ q ≠ 0 then (1 : ℤ) else 0) := by
    intro q
    cases hq : jump q
    · rw [hn q hq]
      by_cases h0 : φ q = 0 <;> simp [h0]
    · obtain ⟨h0, h1⟩ := hj q hq
      simp [h0, h1]
  have hsum : ∑ q, (φ (q + 1) - φ q) = 0 := by
    rw [Finset.sum_sub_distrib, sum_shift, sub_self]
  simp_rw [key] at hsum
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole] at hsum
  -- the jump steps are exactly the offset-zero steps that jump
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := univ.filter (fun q => φ q = 0)) (fun q => jump q = false)
  have hA : (univ.filter (fun q => φ q = 0)).filter (fun q => jump q = false)
      = univ.filter (fun q => φ q = 0 ∧ jump q = false) := by
    rw [Finset.filter_filter]
  have hB : (univ.filter (fun q => φ q = 0)).filter (fun q => ¬ jump q = false)
      = univ.filter (fun q => jump q = true) := by
    ext q; simp only [mem_filter, mem_univ, true_and, Bool.not_eq_false]
    exact ⟨fun h => h.2, fun h => ⟨(hj q h).1, h⟩⟩
  rw [hA, hB] at hsplit
  have hcompl := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin n))) (fun q => φ q = 0)
  simp only [card_univ, Fintype.card_fin] at hcompl
  simp only [ne_eq] at hsum
  omega

/-- The cycle value of system (41): with `n = 3 ℓ` steps of weight `a / 3` at offset `0` and `b / 3` elsewhere,
the total weight minus `κ J` is `ℓ (a + 2 b) / 3 + J (2 (a − b) / 9 − κ)`. -/
theorem value_41 {ℓ : ℕ} [NeZero (3 * ℓ)] (φ : Fin (3 * ℓ) → ℤ) (jump : Fin (3 * ℓ) → Bool)
    (hj : ∀ q, jump q = true → φ q = 0 ∧ φ (q + 1) = 0)
    (hn : ∀ q, jump q = false → φ (q + 1) = if φ q = 0 then 2 else φ q - 1) (a b κ : ℝ) :
    ∑ q, (if φ q = 0 then a / 3 else b / 3) - κ * (univ.filter (fun q => jump q = true)).card
      = ℓ * (a + 2 * b) / 3 + (univ.filter (fun q => jump q = true)).card * (2 * (a - b) / 9 - κ) := by
  have hc := count_41 φ jump hj hn
  have hcompl := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin (3 * ℓ)))) (fun q => φ q = 0)
  simp only [card_univ, Fintype.card_fin] at hcompl
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  set N := (univ.filter (fun q => φ q = 0)).card
  set M := (univ.filter (fun q => ¬ φ q = 0)).card
  set J := (univ.filter (fun q => jump q = true)).card
  have h1 : (3 : ℝ) * N = 3 * ℓ + 2 * J := by exact_mod_cast hc
  have h2 : (N : ℝ) + M = 3 * ℓ := by exact_mod_cast hcompl
  linear_combination (a - b) / 9 * h1 + b / 3 * h2

/-- Non-vacuity: the loop that jumps at every step (`J = n`) and the itinerary without jumps (`J = 0`) both satisfy
the hypotheses, and the count is attained at both ends. -/
example : 3 * ((univ : Finset (Fin 3)).filter (fun q => (![0, 2, 1] : Fin 3 → ℤ) q = 0)).card = 3 + 2 * 0 := by
  decide

example : ∀ q : Fin 3, (![0, 2, 1] : Fin 3 → ℤ) (q + 1) =
    if (![0, 2, 1] : Fin 3 → ℤ) q = 0 then 2 else (![0, 2, 1] : Fin 3 → ℤ) q - 1 := by
  decide

example : 3 * ((univ : Finset (Fin 3)).filter (fun q => (fun _ => (0 : ℤ)) q = 0)).card
    = 3 + 2 * ((univ : Finset (Fin 3)).filter (fun q => (fun _ => true) q = true)).card := by
  decide

end DispersalGrowth
