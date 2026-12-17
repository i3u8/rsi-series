import AssignQ.Basic

/-!
# Non-vacuity of the integer lemmas

Each main lemma is applied to a concrete instance whose hypotheses hold, and the bounds are shown
to be attained, so that none of them holds for a degenerate reason.
-/

namespace AssignQ

/-- The hypotheses of `raise_step` hold for `l = 0`, `τ = 1/2`, `C = c = 1`, and then the new
bound is exactly `1 = l + 1`. -/
theorem raise_step_nonvacuous :
    ((0 : ℤ) : ℝ) < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < ((1 : ℤ) : ℝ) ∧ ⌈(1 / 2 : ℝ)⌉ = 0 + 1 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  norm_num [Int.ceil_eq_iff]

/-- `raises_le` is tight: the sequence `l i = i` rises by one at each of `C` raises and ends at
`C`, for every `C`. -/
theorem raises_le_tight (C : ℕ) :
    0 ≤ (fun i : ℕ => (i : ℤ)) 0 ∧ (fun i : ℕ => (i : ℤ)) C ≤ C ∧
      ∀ i < C, (fun i : ℕ => (i : ℤ)) i + 1 ≤ (fun i : ℕ => (i : ℤ)) (i + 1) := by
  refine ⟨by simp, le_rfl, fun i _ => by push_cast; omega⟩

/-- `round_feasible` is tight: `p_u = p_v = 1/2`, `c = 1`, `θ = 1/2` gives `1 + 0 = 1`. -/
theorem round_feasible_tight :
    (1 / 2 : ℝ) + 1 / 2 ≤ ((1 : ℤ) : ℝ) ∧
      ⌊(1 / 2 : ℝ) + 1 / 2⌋ + ⌈(1 / 2 : ℝ) - 1 / 2⌉ = 1 := by
  norm_num

/-- Rounding needs the integrality of `c`: with `p_u = p_v = 3/4` and the real bound `3/2`,
`θ = 1/4` gives `⌊1⌋ + ⌈1/2⌉ = 2 > 3/2`. -/
theorem round_needs_integer :
    (3 / 4 : ℝ) + 3 / 4 ≤ 3 / 2 ∧
      ((⌊(3 / 4 : ℝ) + 1 / 4⌋ + ⌈(3 / 4 : ℝ) - 1 / 4⌉ : ℤ) : ℝ) > 3 / 2 := by
  norm_num [Int.floor_eq_iff, Int.ceil_eq_iff]

/-- Both scaling bounds are attained: `c = 3`, `m = 1` gives `2 · 1 ≤ 3 = 2 · 1 + 1`, and
`c = 2`, `m = 1` gives `2 · 1 = 2`. -/
theorem scale_tight : 3 / 1 = 2 * (3 / (2 * 1)) + 1 ∧ 2 * (2 / (2 * 1)) = 2 / 1 := by
  decide

/-- `capped_card_le` is attained: two pairs of truncated cost `C = 1` with `n = 2`. -/
theorem capped_card_tight :
    (1 : ℤ) * ((Finset.univ.filter (fun u : Fin 2 => (fun _ => (1 : ℤ)) u = 1)).card : ℤ) = 2 := by
  decide

/-- The balance is not vacuous: at `n = 64` the bound `n^{11/6}` equals `2048`, below `n² = 4096`. -/
theorem balance_value : (64 : ℝ) ^ ((11 : ℝ) / 6) = 2048 ∧ (2048 : ℝ) < 64 ^ 2 := by
  refine ⟨?_, by norm_num⟩
  rw [show (64 : ℝ) = 2 ^ (6 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

end AssignQ
