import Mathlib

/-!
# Deterministic steps of the bandits-with-knapsacks analysis

* `round_step`, `rounding_invariant`, `deficit_upper`: the greedy rounding rule (play an arm of
  largest deficit after adding the current distribution) keeps every deficit above `-1`, the
  deficits sum to zero, and so every deficit is below `n - 1 = m` for `n = m + 1` arms.
* `width_sum`: `∑_{u<T} min(1, c/(u + 1)) ≤ c (1 + log T)`.
* `budget_ok`: `B(1 - γ) + W + m + 1 < B` for `γ = (W̄ + m + 2)/B` and `W ≤ W̄`.
* `regret_bound`: `γ OPT + W + m + 1 ≤ (W̄ + m + 2)(1 + OPT/B)`.
-/

open Real Finset

namespace QBwK

variable {n : ℕ}

/-- One step of the greedy rounding: if the deficits `D` sum to zero and exceed `-1`, and `x` is a
distribution, then after adding `x` and subtracting one at an arm `k` of largest `D + x`, the
deficits still sum to zero and exceed `-1`. -/
theorem round_step [NeZero n] (D x : Fin n → ℝ) (k : Fin n) (hsum : ∑ i, D i = 0)
    (hD : ∀ i, -1 < D i) (hx : ∀ i, 0 ≤ x i) (hx1 : ∑ i, x i = 1)
    (hk : ∀ i, D i + x i ≤ D k + x k) :
    ∑ i, (D i + x i - if i = k then 1 else 0) = 0 ∧
      ∀ i, -1 < D i + x i - if i = k then 1 else 0 := by
  constructor
  · rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum, hx1]
    simp
  · intro i
    by_cases hi : i = k
    · subst hi
      simp only [if_pos rfl, if_true]
      -- the largest of `D + x` is at least the mean `1/n > 0`
      have hsum' : ∑ j, (D j + x j) = 1 := by rw [Finset.sum_add_distrib, hsum, hx1, zero_add]
      have hle : ∑ j, (D j + x j) ≤ ∑ _j : Fin n, (D i + x i) := Finset.sum_le_sum (fun j _ => hk j)
      rw [hsum', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
      have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
      have : 0 < D i + x i := by
        by_contra h
        push Not at h
        nlinarith
      linarith
    · simp only [if_neg hi]
      linarith [hD i, hx i]

/-- The deficits of the greedy rule over time: `D 0 = 0`,
`D (t + 1) = D t + x t - e_{k t}`. -/
def deficits (x : ℕ → Fin n → ℝ) (k : ℕ → Fin n) : ℕ → Fin n → ℝ
  | 0 => 0
  | t + 1 => fun i => deficits x k t i + x t i - if i = k t then 1 else 0

/-- Every deficit stays above `-1`, and the deficits sum to zero, at every time. -/
theorem rounding_invariant [NeZero n] (x : ℕ → Fin n → ℝ) (k : ℕ → Fin n)
    (hx : ∀ t i, 0 ≤ x t i) (hx1 : ∀ t, ∑ i, x t i = 1)
    (hk : ∀ t i, deficits x k t i + x t i ≤ deficits x k t (k t) + x t (k t)) :
    ∀ t, ∑ i, deficits x k t i = 0 ∧ ∀ i, -1 < deficits x k t i := by
  intro t
  induction t with
  | zero => simp [deficits]
  | succ t ih =>
    exact round_step _ (x t) (k t) ih.1 ih.2 (hx t) (hx1 t) (hk t)

/-- Deficits summing to zero and exceeding `-1` are below `n - 1`. -/
theorem deficit_upper (D : Fin n → ℝ) (hsum : ∑ i, D i = 0) (hD : ∀ i, -1 < D i) (i : Fin n) :
    D i < n - 1 ∨ n = 1 := by
  by_cases h1 : n = 1
  · exact Or.inr h1
  left
  have hrest : ∑ j ∈ univ.erase i, D j = -D i := by
    have := Finset.sum_erase_add univ D (mem_univ i)
    linarith
  have h1le : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (by rintro rfl; exact Fin.elim0 i)
  have hcard : ((univ.erase i).card : ℝ) = n - 1 := by
    rw [Finset.card_erase_of_mem (mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub h1le, Nat.cast_one]
  have hne : (univ.erase i).Nonempty := by
    apply Finset.card_pos.1
    rw [Finset.card_erase_of_mem (mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  have hlt : ∑ j ∈ univ.erase i, (-1 : ℝ) < ∑ j ∈ univ.erase i, D j :=
    Finset.sum_lt_sum_of_nonempty hne (fun j _ => hD j)
  rw [Finset.sum_const, nsmul_eq_mul, hcard, hrest] at hlt
  linarith

/-- `∑_{u<T} min(1, c/(u + 1)) ≤ c(1 + log T)` for `c ≥ 0`. -/
theorem width_sum (c : ℝ) (hc : 0 ≤ c) (T : ℕ) :
    ∑ u ∈ range T, min 1 (c / (u + 1)) ≤ c * (1 + log T) := by
  calc ∑ u ∈ range T, min 1 (c / (u + 1)) ≤ ∑ u ∈ range T, c / (u + 1) :=
        Finset.sum_le_sum (fun u _ => min_le_right _ _)
    _ = c * (harmonic T : ℝ) := by
        rw [harmonic, Rat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        push_cast
        rw [div_eq_mul_inv]
    _ ≤ c * (1 + log T) := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log T) hc

/-- The budget is not exceeded: `B(1 - γ) + W + m + 1 < B` with `Bγ = W̄ + m + 2`, `W ≤ W̄`. -/
theorem budget_ok {B W Wb m : ℝ} (hB : 0 < B) (hW : W ≤ Wb) :
    B * (1 - (Wb + m + 2) / B) + W + m + 1 < B := by
  have : B * (1 - (Wb + m + 2) / B) = B - (Wb + m + 2) := by field_simp
  rw [this]; linarith

/-- The regret bound: `γ OPT + W + m + 1 ≤ (W̄ + m + 2)(1 + OPT/B)`. -/
theorem regret_bound {B W Wb m OPT : ℝ} (hB : 0 < B) (hW : W ≤ Wb) (hm : 0 ≤ m) (hWb : 0 ≤ Wb) :
    (Wb + m + 2) / B * OPT + W + m + 1 ≤ (Wb + m + 2) * (1 + OPT / B) := by
  have : (Wb + m + 2) * (1 + OPT / B) = (Wb + m + 2) / B * OPT + (Wb + m + 2) := by
    field_simp; ring
  rw [this]; linarith

/-! ## Non-vacuity -/

/-- `rounding_invariant` applies: two arms, the uniform distribution every round and the arm
`t mod 2` satisfy all hypotheses. -/
theorem rounding_hyps_sat :
    ∃ (x : ℕ → Fin 2 → ℝ) (k : ℕ → Fin 2), (∀ t i, 0 ≤ x t i) ∧ (∀ t, ∑ i, x t i = 1) ∧
      ∀ t i, deficits x k t i + x t i ≤ deficits x k t (k t) + x t (k t) := by
  refine ⟨fun _ _ => 1 / 2, fun t => if t % 2 = 0 then 0 else 1, fun _ _ => by norm_num,
    fun _ => by norm_num [Fin.sum_univ_two], ?_⟩
  -- deficits alternate between `0` and `(-1/2, 1/2)`
  have hD : ∀ t, deficits (fun _ _ => (1 / 2 : ℝ)) (fun t => if t % 2 = 0 then 0 else 1) t =
      if t % 2 = 0 then 0 else ![-1 / 2, 1 / 2] := by
    intro t
    induction t with
    | zero => simp [deficits]
    | succ t ih =>
      funext i
      simp only [deficits]
      rw [ih]
      rcases Nat.mod_two_eq_zero_or_one t with h | h
      · have h' : (t + 1) % 2 = 1 := by omega
        fin_cases i <;> simp [h, h'] <;> norm_num
      · have h' : (t + 1) % 2 = 0 := by omega
        fin_cases i <;> simp [h, h'] <;> norm_num
  intro t i
  rw [hD t]
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · fin_cases i <;> simp [h]
  · fin_cases i <;> simp [h] <;> norm_num

/-- The rounding bound fails without the greedy rule: always playing arm `0` of two arms with the
uniform distribution drives the deficit of arm `0` to `-1` after two rounds. -/
theorem greedy_needed :
    deficits (n := 2) (fun _ _ => 1 / 2) (fun _ => 0) 2 0 = -1 := by
  simp [deficits]; norm_num

end QBwK
