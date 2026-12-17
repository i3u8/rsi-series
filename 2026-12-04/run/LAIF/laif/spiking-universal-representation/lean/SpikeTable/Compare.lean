import Mathlib

/-!
# Table comparison with threshold units

The arithmetic core of the network that represents a Boolean function with `r` ones by
`O(sqrt r + n log (2 r))` spiking units: the total of a threshold unit, the row count, the
telescoping form of a table row, and the comparison of the input number with a table entry.
-/

namespace SpikeTable

open Finset

/-- A threshold unit with weights `2 a_i` and clock weight `-2 (θ - 1)` receives the total
`2 (v - θ) + 2`, where `v` is the weighted sum of its inputs. It is at least 2 if `θ ≤ v`
and at most 0 otherwise, so the potential never lies strictly between 0 and 2. -/
theorem unit_total (v θ : ℤ) :
    (θ ≤ v → 2 ≤ 2 * (v - θ) + 2) ∧ (v < θ → 2 * (v - θ) + 2 ≤ 0) := by
  constructor <;> intro h <;> omega

/-- Row units: the number of `k` in `1, ..., K - 1` with `k * B ≤ z` is `z / B`. -/
theorem rows_count (B K z : ℕ) (hB : 0 < B) (hz : z < K * B) :
    ((range K).filter (fun k => 0 < k ∧ k * B ≤ z)).card = z / B := by
  have h : (range K).filter (fun k => 0 < k ∧ k * B ≤ z) = Finset.Icc 1 (z / B) := by
    ext k
    simp only [mem_filter, mem_range, mem_Icc]
    constructor
    · rintro ⟨_, hk, hkz⟩
      exact ⟨hk, (Nat.le_div_iff_mul_le hB).mpr hkz⟩
    · rintro ⟨hk, hkz⟩
      have h1 := (Nat.le_div_iff_mul_le hB).mp hkz
      refine ⟨?_, hk, h1⟩
      by_contra hcon
      have h2 : K * B ≤ k * B := Nat.mul_le_mul_right B (not_lt.mp hcon)
      omega
  rw [h]
  simp

/-- Telescoping sum of the differences of a row. -/
theorem telescope_aux (N : ℕ → ℤ) (ρ : ℕ) :
    N 0 + ∑ l ∈ Finset.Ico 1 (ρ + 1), (N l - N (l - 1)) = N ρ := by
  induction ρ with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ← add_assoc, ih]
    simp

/-- Column units: with `c_l = 1` exactly for `l ≤ ρ`, the integer combination
`N 0 + ∑ (N l - N (l - 1)) c_l` over `1 ≤ l < B` equals the entry `N ρ`. -/
theorem telescope (N : ℕ → ℤ) (B ρ : ℕ) (hρ : ρ < B) :
    N 0 + ∑ l ∈ Finset.Ico 1 B, (if l ≤ ρ then N l - N (l - 1) else 0) = N ρ := by
  have h1 : ∑ l ∈ Finset.Ico 1 B, (if l ≤ ρ then N l - N (l - 1) else 0)
      = ∑ l ∈ Finset.Ico 1 (ρ + 1), (N l - N (l - 1)) := by
    rw [← Finset.sum_filter]
    congr 1
    ext l
    simp only [mem_filter, mem_Ico]
    omega
  rw [h1, telescope_aux]

/-- One row `k` of the comparison: the two threshold units of row `k` differ exactly when
`k` is the row `q` of the hash value and the input number `X` equals the entry `Nv`. -/
theorem compare_row (W H : ℤ) (hW : H + 1 ≤ W) (B : ℕ) (hB : 0 < B) (q k : ℕ) (X Nv : ℤ)
    (hX0 : 0 ≤ X) (hX : X < H) (hN0 : 0 ≤ Nv) (hN : Nv ≤ H) :
    ((if W * ((k : ℤ) * (B : ℤ)) ≤ W * ((q : ℤ) * (B : ℤ)) + X - Nv then (1 : ℤ) else 0)
      - (if W * ((k : ℤ) * (B : ℤ)) + 1 ≤ W * ((q : ℤ) * (B : ℤ)) + X - Nv then (1 : ℤ) else 0))
      = if k = q ∧ X = Nv then 1 else 0 := by
  have hWpos : (0 : ℤ) ≤ W := by linarith
  have hB1 : (1 : ℤ) ≤ (B : ℤ) := by exact_mod_cast hB
  have hWB : W * 1 ≤ W * (B : ℤ) := mul_le_mul_of_nonneg_left hB1 hWpos
  rcases lt_trichotomy k q with h | h | h
  · have h1 : ((k : ℤ) + 1) * (B : ℤ) ≤ (q : ℤ) * (B : ℤ) := by
      have : (k + 1) * B ≤ q * B := Nat.mul_le_mul_right B h
      exact_mod_cast this
    have h2 := mul_le_mul_of_nonneg_left h1 hWpos
    have key : W * ((k : ℤ) * (B : ℤ)) + W ≤ W * ((q : ℤ) * (B : ℤ)) := by
      have e : W * (((k : ℤ) + 1) * (B : ℤ)) = W * ((k : ℤ) * (B : ℤ)) + W * (B : ℤ) := by ring
      linarith
    rw [if_pos (by linarith), if_pos (by linarith), if_neg (by rintro ⟨hc, _⟩; omega)]
    simp
  · subst h
    rcases lt_trichotomy X Nv with hx | hx | hx
    · rw [if_neg (by linarith), if_neg (by linarith), if_neg (by rintro ⟨_, hc⟩; omega)]
      simp
    · rw [if_pos (by linarith), if_neg (by linarith), if_pos ⟨rfl, hx⟩]
      simp
    · rw [if_pos (by linarith), if_pos (by linarith), if_neg (by rintro ⟨_, hc⟩; omega)]
      simp
  · have h1 : ((q : ℤ) + 1) * (B : ℤ) ≤ (k : ℤ) * (B : ℤ) := by
      have : (q + 1) * B ≤ k * B := Nat.mul_le_mul_right B h
      exact_mod_cast this
    have h2 := mul_le_mul_of_nonneg_left h1 hWpos
    have key : W * ((q : ℤ) * (B : ℤ)) + W ≤ W * ((k : ℤ) * (B : ℤ)) := by
      have e : W * (((q : ℤ) + 1) * (B : ℤ)) = W * ((q : ℤ) * (B : ℤ)) + W * (B : ℤ) := by ring
      linarith
    rw [if_neg (by linarith), if_neg (by linarith), if_neg (by rintro ⟨hc, _⟩; omega)]
    simp

/-- Table comparison: summed over the rows, the differences of the two families of threshold
units give 1 exactly when the input number `X` equals the entry `N q` of the row `q` of the
hash value (`N k` is the entry of row `k` in the column of the hash value). -/
theorem table_compare (W H : ℤ) (hW : H + 1 ≤ W) (B K : ℕ) (hB : 0 < B) (N : ℕ → ℤ)
    (hN : ∀ k, 0 ≤ N k ∧ N k ≤ H) (q : ℕ) (hq : q < K) (X : ℤ) (hX0 : 0 ≤ X) (hX : X < H) :
    ∑ k ∈ range K,
      ((if W * ((k : ℤ) * (B : ℤ)) ≤ W * ((q : ℤ) * (B : ℤ)) + X - N k then (1 : ℤ) else 0)
        - (if W * ((k : ℤ) * (B : ℤ)) + 1 ≤ W * ((q : ℤ) * (B : ℤ)) + X - N k then (1 : ℤ) else 0))
      = if X = N q then 1 else 0 := by
  rw [Finset.sum_congr rfl
    (fun k _ => compare_row W H hW B hB q k X (N k) hX0 hX (hN k).1 (hN k).2)]
  rw [Finset.sum_eq_single q]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (mem_range.mpr hq) h

/-- The comparison has content: an entry equal to the input gives 1, a different entry 0. -/
theorem table_compare_hit (W H : ℤ) (hW : H + 1 ≤ W) (B K : ℕ) (hB : 0 < B) (N : ℕ → ℤ)
    (hN : ∀ k, 0 ≤ N k ∧ N k ≤ H) (q : ℕ) (hq : q < K) (hH : N q < H) :
    ∑ k ∈ range K,
      ((if W * ((k : ℤ) * (B : ℤ)) ≤ W * ((q : ℤ) * (B : ℤ)) + N q - N k then (1 : ℤ) else 0)
        - (if W * ((k : ℤ) * (B : ℤ)) + 1 ≤ W * ((q : ℤ) * (B : ℤ)) + N q - N k then (1 : ℤ) else 0))
      = 1 := by
  rw [table_compare W H hW B K hB N hN q hq (N q) (hN q).1 hH]
  simp

end SpikeTable
