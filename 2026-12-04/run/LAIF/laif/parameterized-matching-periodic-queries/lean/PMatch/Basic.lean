import Mathlib.Tactic

/-!
# Parameterized matching through previous-occurrence arrays

A string is represented by its previous-occurrence array: entry `y` is the distance back to the previous
occurrence of the symbol at `y`, or `0` if there is none. A pattern with array `pP` of length `m` occurs at
start `j` of a text with array `pT` iff for every `k < m` the text entry at `j + k`, capped at `k`, equals
`pP k` (the standard characterization of parameterized matching by previous encodings).

* `occ_diff_period`: two occurrences at distance `d < m` make `d` a p-period, so a window of fewer than
  `ρ` consecutive starts holds at most one occurrence (`occ_unique`) when `ρ` is the least p-period.
* `fresh_down`, `value_copy`, `first_value_far`, `fresh_chain`, `row_const`: the row shape of a pattern
  with p-period `s` (fresh indices form a prefix of each row, after which the row has one value).
* `closure`, `closure_iter`: an occurrence at `j` and a text that repeats with shift `s` just past the
  window give an occurrence at `j + s` (and at `j + t s`).
* `fresh_fail_iff`, `value_iff`, `uncovered_iff_sup`, `sup_mono_u`: the interval description of the
  starts that one text position rules out, and the maximum test for a point not covered by intervals.
-/

namespace PMatch

/-- Cap of a previous-occurrence distance at index `k` of a window. -/
def cap (x k : ℕ) : ℕ := if 1 ≤ x ∧ x ≤ k then x else 0

/-- The pattern with array `pP` and length `m` occurs at start `j` of the text with array `pT`. -/
def Occ (pP : ℕ → ℕ) (m : ℕ) (pT : ℕ → ℕ) (j : ℕ) : Prop :=
  ∀ k, k < m → cap (pT (j + k)) k = pP k

/-- `s` is a p-period of the pattern: the window `P[s, m)` has the array `pP` on its indices. -/
def IsPPeriod (pP : ℕ → ℕ) (m s : ℕ) : Prop :=
  0 < s ∧ s < m ∧ ∀ k, s ≤ k → k < m → cap (pP k) (k - s) = pP (k - s)

lemma cap_cap {x k l : ℕ} (h : k ≤ l) : cap (cap x l) k = cap x k := by
  unfold cap; split_ifs <;> omega

lemma cap_zero (k : ℕ) : cap 0 k = 0 := by simp [cap]

lemma cap_of_le {x k : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ k) : cap x k = x := by simp [cap, h1, h2]

lemma eq_of_cap_pos {x k : ℕ} (h : 0 < cap x k) : cap x k = x ∧ 1 ≤ x ∧ x ≤ k := by
  unfold cap at *; split_ifs at * with hh <;> omega

/-- Two occurrences at distance `d` with `0 < d < m` make `d` a p-period. -/
theorem occ_diff_period {pP pT : ℕ → ℕ} {m j d : ℕ} (h1 : Occ pP m pT j) (h2 : Occ pP m pT (j + d))
    (hd : 0 < d) (hdm : d < m) : IsPPeriod pP m d := by
  refine ⟨hd, hdm, fun k hk hkm => ?_⟩
  rw [← h1 k hkm, cap_cap (by omega), ← h2 (k - d) (by omega)]
  congr 2; omega

/-- With least p-period `ρ ≤ m`, two starts closer than `ρ` cannot both be occurrences. -/
theorem occ_unique {pP pT : ℕ → ℕ} {m j d ρ : ℕ} (hρ : ∀ e, 0 < e → e < ρ → ¬ IsPPeriod pP m e)
    (hρm : ρ ≤ m) (h1 : Occ pP m pT j) (h2 : Occ pP m pT (j + d)) (hd : 0 < d) (hdρ : d < ρ) : False :=
  hρ d hd hdρ (occ_diff_period h1 h2 hd (by omega))

/-- Fresh indices go down along a row: if `k ≥ s` is fresh, so is `k - s`. -/
theorem fresh_down {pP : ℕ → ℕ} {m s k : ℕ} (h : IsPPeriod pP m s) (hk : s ≤ k) (hkm : k < m)
    (h0 : pP k = 0) : pP (k - s) = 0 := by
  have := h.2.2 k hk hkm; rw [h0, cap_zero] at this; exact this.symm

/-- Once a row is not fresh, the next entry of the row copies its value. -/
theorem value_copy {pP : ℕ → ℕ} {m s k : ℕ} (h : IsPPeriod pP m s) (hk : s ≤ k) (hkm : k < m)
    (hpos : 0 < pP (k - s)) : pP k = pP (k - s) := by
  have h1 := h.2.2 k hk hkm
  have h2 := eq_of_cap_pos (h1 ▸ hpos)
  rw [← h1, h2.1]

/-- The first value of a row after its fresh part points back less than `s`. -/
theorem first_value_far {pP : ℕ → ℕ} {m s k : ℕ} (h : IsPPeriod pP m s) (hk : s ≤ k) (hkm : k < m)
    (h0 : pP (k - s) = 0) (hpos : 0 < pP k) : k - s < pP k := by
  have h1 := h.2.2 k hk hkm; rw [h0] at h1; unfold cap at h1; split_ifs at h1 with hh <;> omega

/-- Row constancy: a non-fresh entry is copied to the next entry of its row (so the first value after
the fresh part equals all later values of the row). -/
theorem row_const {pP : ℕ → ℕ} {m s k : ℕ} (h : IsPPeriod pP m s) (hkm : k + s < m)
    (hpos : 0 < pP k) : pP (k + s) = pP k := by
  have := value_copy h (by omega) hkm (by simpa using hpos); simpa using this

/-- The fresh chain: if index `a` is fresh then so are `a - s, a - 2s, …`. -/
theorem fresh_chain {pP : ℕ → ℕ} {m s a : ℕ} (h : IsPPeriod pP m s) (ha : a < m) (h0 : pP a = 0) :
    ∀ i, i * s ≤ a → pP (a - i * s) = 0 := by
  intro i
  induction i with
  | zero => intro _; simpa using h0
  | succ i ih =>
    intro hi
    have hi' : i * s ≤ a := le_trans (Nat.mul_le_mul_right s (Nat.le_succ i)) hi
    have := fresh_down h (k := a - i * s) (by rw [Nat.succ_mul] at hi; omega) (by omega) (ih hi')
    rw [Nat.succ_mul, ← Nat.sub_sub]; exact this

/-- Closure: an occurrence at `j`, a p-period `s`, and a text whose array repeats with shift `s` on
`[j + m, j + m + s)` give an occurrence at `j + s`. -/
theorem closure {pP pT : ℕ → ℕ} {m s j : ℕ} (hocc : Occ pP m pT j) (hs : IsPPeriod pP m s)
    (hT : ∀ i, i < s → pT (j + m + i) = pT (j + m + i - s)) : Occ pP m pT (j + s) := by
  intro k hk
  by_cases hks : k + s < m
  · have h1 := hocc (k + s) hks
    have h2 := hs.2.2 (k + s) (by omega) hks
    rw [Nat.add_sub_cancel] at h2
    rw [show j + s + k = j + (k + s) by ring, ← cap_cap (show k ≤ k + s by omega), h1, h2]
  · have := hT (k + s - m) (by omega)
    rw [show j + m + (k + s - m) = j + s + k by omega, show j + s + k - s = j + k by omega] at this
    rw [this]; exact hocc k hk

/-- Iterated closure along a text that repeats with shift `s` on `[j + m, j + m + t s)`. -/
theorem closure_iter {pP pT : ℕ → ℕ} {m s j : ℕ} (hocc : Occ pP m pT j) (hs : IsPPeriod pP m s) :
    ∀ t, (∀ y, j + m ≤ y → y < j + m + t * s → pT y = pT (y - s)) → Occ pP m pT (j + t * s) := by
  intro t
  induction t with
  | zero => intro _; simpa using hocc
  | succ t ih =>
    intro hT
    have hT' : ∀ y, j + m ≤ y → y < j + m + t * s → pT y = pT (y - s) := fun y h1 h2 =>
      hT y h1 (by rw [Nat.succ_mul]; omega)
    have := closure (j := j + t * s) (ih hT') hs (fun i hi => by
      have := hT (j + t * s + m + i) (by omega) (by rw [Nat.succ_mul]; omega)
      simpa using this)
    rwa [Nat.succ_mul, ← Nat.add_assoc]

/-- A text position `y ≥ j` fails a fresh index `y - j` exactly when its previous occurrence lies at or
after `j`: the failing starts form the initial segment `j ≤ y - pT y`. -/
theorem fresh_fail_iff {pT : ℕ → ℕ} {y j : ℕ} (hjy : j ≤ y) :
    cap (pT y) (y - j) ≠ 0 ↔ (0 < pT y ∧ j + pT y ≤ y) := by
  unfold cap; split_ifs with hh <;> omega

/-- At a non-fresh index `k` with value `d` (`0 < d ≤ k`), the test does not depend on the start. -/
theorem value_iff {x k d : ℕ} (hd : 0 < d) (hdk : d ≤ k) : cap x k = d ↔ x = d := by
  unfold cap; split_ifs with hh <;> omega

/-- A point `u > 0` is covered by no interval `[L i, R i]` with `L i ≤ u` reaching it iff the largest
right end among the intervals that start at or before `u` is below `u`. -/
theorem uncovered_iff_sup {ι : Type*} (I : Finset ι) (L R : ι → ℕ) {u : ℕ} (hu : 0 < u) :
    (∀ i ∈ I, L i ≤ u → R i < u) ↔ (I.filter (fun i => L i ≤ u)).sup R < u := by
  rw [Finset.sup_lt_iff hu]; simp [Finset.mem_filter]

/-- The maximum of the right ends over intervals starting at or before `u` is non-decreasing in `u`. -/
theorem sup_mono_u {ι : Type*} (I : Finset ι) (L R : ι → ℕ) {u u' : ℕ} (h : u ≤ u') :
    (I.filter (fun i => L i ≤ u)).sup R ≤ (I.filter (fun i => L i ≤ u')).sup R :=
  Finset.sup_mono (fun i hi => by
    simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, le_trans hi.2 h⟩)

end PMatch
