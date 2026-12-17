import PMatch.Basic

/-!
# Non-vacuity of the parameterized matching lemmas

Pattern `abab` (array `0,0,2,2`) in the text `xabababa…` (array `0,0,0,2,2,2,2,…`). It occurs at starts
`1` and `3` but not at `0`, and `2` is a p-period; `1` is not a p-period of `aab`. The hypotheses of `closure` and
`occ_diff_period` hold here, and their conclusions are not trivially true.
-/

namespace PMatch

/-- Array of the pattern `abab`. -/
def exP (k : ℕ) : ℕ := if k = 2 ∨ k = 3 then 2 else 0

/-- Array of a text `x a b a b a b …` (entries `2` from index `3` on). -/
def exT (y : ℕ) : ℕ := if 3 ≤ y then 2 else 0

lemma exP_le (k : ℕ) : exP k ≤ k := by unfold exP; split_ifs <;> omega

lemma ex_occ1 : Occ exP 4 exT 1 := by
  intro k hk; interval_cases k <;> simp [cap, exP, exT]

lemma ex_occ3 : Occ exP 4 exT 3 := by
  intro k hk; interval_cases k <;> simp [cap, exP, exT]

lemma ex_not_occ0 : ¬ Occ exP 4 exT 0 := by
  intro h; have := h 2 (by norm_num); simp [cap, exP, exT] at this

lemma ex_period2 : IsPPeriod exP 4 2 := by
  refine ⟨by norm_num, by norm_num, fun k hk hkm => ?_⟩
  interval_cases k <;> simp [cap, exP]

/-- Array of the pattern `aab`. -/
def exQ (k : ℕ) : ℕ := if k = 1 then 1 else 0

/-- `1` is not a p-period of `aab`, so `IsPPeriod` can fail. -/
lemma exQ_not_period1 : ¬ IsPPeriod exQ 3 1 := by
  intro h; have := h.2.2 2 (by norm_num) (by norm_num); simp [cap, exQ] at this

/-- The hypotheses of `closure` hold on the example, and it gives the occurrence at `3`. -/
theorem closure_sat : Occ exP 4 exT 1 ∧ IsPPeriod exP 4 2 ∧
    (∀ i, i < 2 → exT (1 + 4 + i) = exT (1 + 4 + i - 2)) ∧ ¬ Occ exP 4 exT 0 :=
  ⟨ex_occ1, ex_period2, fun i hi => by interval_cases i <;> simp [exT], ex_not_occ0⟩

/-- The hypotheses of `occ_diff_period` hold on the example (occurrences at `1` and `1 + 2`). -/
theorem occ_diff_period_sat : Occ exP 4 exT 1 ∧ Occ exP 4 exT (1 + 2) ∧ ¬ IsPPeriod exQ 3 1 :=
  ⟨ex_occ1, ex_occ3, exQ_not_period1⟩

/-- A fresh index with a p-period (the pattern `abcd`, all fresh, has p-period `1`). -/
theorem fresh_down_sat : IsPPeriod (fun _ => 0) 4 1 ∧ (fun _ : ℕ => (0 : ℕ)) 2 = 0 :=
  ⟨⟨by norm_num, by norm_num, fun k _ _ => by simp [cap]⟩, rfl⟩

/-- The fresh test can fail and can pass. -/
theorem fresh_fail_content : cap (exT 3) (3 - 1) ≠ 0 ∧ cap (exT 3) (3 - 2) = 0 := by
  simp [cap, exT]

end PMatch
