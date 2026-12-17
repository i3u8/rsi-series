import Mathlib

/-!
# Integer lemmas for quantum assignment in the cost matrix model

The cutting plane method keeps an integer lower bound `l` on each cost. A NO answer of a block
search at a threshold `τ` with `l < τ < C` proves `c ≥ τ`, hence `c ≥ ⌈τ⌉`, and the new bound
`⌈τ⌉` lies in `[l + 1, C]` (`raise_step`). A pair is therefore raised at most `C` times
(`raises_le`). The dual is rounded by `y'_u = ⌊p_u + θ⌋`, `y'_v = ⌈p_v - θ⌉`, which keeps every
integer constraint (`round_feasible`). Bit scaling: the costs of consecutive scales satisfy
`2 c' ≤ c ≤ 2 c' + 1` (`scale_lower`, `scale_upper`), so reduced costs are non-negative and the
optimum of the reduced problem is at most `n` (`reduced_nonneg`, `reduced_opt_le`). A perfect
matching of truncated cost at most `n` has at most `n / C` capped pairs (`capped_card_le`).
Finally the two cost terms balance at `C = n^{2/3}` (`balance_cp`, `balance_completion`).
-/

namespace AssignQ

open Finset

/-- One raise: from `l < τ < C` and `τ ≤ c`, the new integer bound `⌈τ⌉` satisfies
`l + 1 ≤ ⌈τ⌉ ≤ C` and `⌈τ⌉ ≤ c`. -/
theorem raise_step (l c C : ℤ) (τ : ℝ) (hl : (l : ℝ) < τ) (hC : τ < C) (hc : τ ≤ c) :
    l + 1 ≤ ⌈τ⌉ ∧ ⌈τ⌉ ≤ C ∧ ⌈τ⌉ ≤ c := by
  refine ⟨?_, ?_, ?_⟩
  · have : l < ⌈τ⌉ := by
      rw [← Int.cast_lt (R := ℝ)]; exact lt_of_lt_of_le hl (Int.le_ceil τ)
    omega
  · exact Int.ceil_le.mpr hC.le
  · exact Int.ceil_le.mpr hc

/-- A sequence of integer bounds that rises by at least one at each of `m` raises and stays in
`[0, C]` has `m ≤ C`. -/
theorem raises_le (l : ℕ → ℤ) (m : ℕ) (C : ℤ) (h0 : 0 ≤ l 0) (hC : l m ≤ C)
    (hstep : ∀ i < m, l i + 1 ≤ l (i + 1)) : (m : ℤ) ≤ C := by
  have key : ∀ i ≤ m, l 0 + i ≤ l i := by
    intro i hi
    induction i with
    | zero => simp
    | succ k ih =>
      have h1 := ih (by omega)
      have h2 := hstep k (by omega)
      push_cast; linarith
  have := key m le_rfl
  linarith

/-- Rounding keeps integer constraints: if `p_u + p_v ≤ c` with `c` an integer, then
`⌊p_u + θ⌋ + ⌈p_v - θ⌉ ≤ c` for every `θ`. -/
theorem round_feasible (pu pv θ : ℝ) (c : ℤ) (h : pu + pv ≤ c) :
    ⌊pu + θ⌋ + ⌈pv - θ⌉ ≤ c := by
  have h1 : ⌈pv - θ⌉ ≤ c - ⌊pu + θ⌋ := by
    apply Int.ceil_le.mpr
    push_cast
    have := Int.floor_le (pu + θ)
    linarith
  omega

/-- Bit scaling, lower side: `2 ⌊c / 2m⌋ ≤ ⌊c / m⌋`. -/
theorem scale_lower (c m : ℕ) : 2 * (c / (2 * m)) ≤ c / m := by
  have e : c / (2 * m) = c / m / 2 := by rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
  rw [e]; omega

/-- Bit scaling, upper side: `⌊c / m⌋ ≤ 2 ⌊c / 2m⌋ + 1`. -/
theorem scale_upper (c m : ℕ) : c / m ≤ 2 * (c / (2 * m)) + 1 := by
  have e : c / (2 * m) = c / m / 2 := by rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
  rw [e]; omega

/-- Reduced costs of the next scale are non-negative: if `y_u + y_v ≤ c'` and `2 c' ≤ c`, then
`c - 2 y_u - 2 y_v ≥ 0`. -/
theorem reduced_nonneg (c c' yu yv : ℤ) (hy : yu + yv ≤ c') (hs : 2 * c' ≤ c) :
    0 ≤ c - 2 * yu - 2 * yv := by linarith

/-- The reduced optimum is at most `n`: for a perfect matching `σ` that is optimal at the previous
scale with dual value `D = Σ c'(u, σ u)`, the reduced cost of `σ` at the next scale is at most `n`. -/
theorem reduced_opt_le {n : ℕ} (c c' : Fin n → Fin n → ℤ) (σ : Equiv.Perm (Fin n))
    (hs : ∀ u v, c u v ≤ 2 * c' u v + 1) :
    ∑ u, c u (σ u) - 2 * ∑ u, c' u (σ u) ≤ n := by
  have : ∑ u, c u (σ u) ≤ ∑ u, (2 * c' u (σ u) + 1) := Finset.sum_le_sum (fun u _ => hs u (σ u))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at this
  simp at this
  linarith

/-- A perfect matching whose truncated costs are non-negative and sum to at most `n` has at most
`n / C` pairs of truncated cost `C`: `C · #capped ≤ n`. -/
theorem capped_card_le {n : ℕ} (r : Fin n → ℤ) (C : ℤ) (hnn : ∀ u, 0 ≤ r u)
    (hsum : ∑ u, r u ≤ n) : C * ((univ.filter (fun u => r u = C)).card : ℤ) ≤ n := by
  have h1 : ∑ u ∈ univ.filter (fun u => r u = C), r u ≤ ∑ u, r u :=
    Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun u _ _ => hnn u)
  have h2 : ∑ u ∈ univ.filter (fun u => r u = C), r u =
      C * ((univ.filter (fun u => r u = C)).card : ℤ) := by
    rw [Finset.sum_congr rfl (fun u hu => (Finset.mem_filter.mp hu).2)]
    simp [mul_comm]
  linarith

/-- Balance of the cutting plane term: `n^{3/2} · √(n^{2/3}) = n^{11/6}`. -/
theorem balance_cp (n : ℝ) (hn : 0 ≤ n) :
    n ^ ((3 : ℝ) / 2) * Real.sqrt (n ^ ((2 : ℝ) / 3)) = n ^ ((11 : ℝ) / 6) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn, ← Real.rpow_add' hn (by norm_num)]
  norm_num

/-- Balance of the completion term: `(n / n^{2/3}) · n^{3/2} = n^{11/6}` for `n > 0`. -/
theorem balance_completion (n : ℝ) (hn : 0 < n) :
    n / n ^ ((2 : ℝ) / 3) * n ^ ((3 : ℝ) / 2) = n ^ ((11 : ℝ) / 6) := by
  rw [div_eq_mul_inv, ← Real.rpow_neg hn.le, mul_assoc, ← Real.rpow_add hn,
    ← Real.rpow_one_add' hn.le (by norm_num)]
  norm_num

end AssignQ
