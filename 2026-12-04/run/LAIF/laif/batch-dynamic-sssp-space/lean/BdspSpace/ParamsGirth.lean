import Mathlib

/-!
# The parameter choice of Theorem 7 (incidence graph of an affine plane, stretch below 5)

The bits sit on the edges of the incidence graph between the `N = q ^ 2` points of the affine plane over a field
with `q` elements and the `p = r q` lines with `r` chosen slopes; every point lies on `r` of these lines, so the
graph has `m₀ = q ^ 2 r` edges. With `B ≥ 1`, `λ ≥ 1`, `β = 2 λ (B + 2)`, `κ ≥ max β (8 (S + 1))`, `Y = ℓ + 1 = 2 ^ h` with `1 ≤ h ≤ λ`,
`8 κ β Y ^ 3 ≤ n`, `16 κ ^ 2 Y ^ 2 ≤ n`, `κ Y ≤ q ≤ 2 κ Y` and `r = β Y`:

* `r ≤ q`, so `r` slopes exist;
* the instance has at most `n` nodes: `1 + N + p + |P| ≤ n` with `|P| + 1 = (p + 2) Y`;
* the advice is at most half of the private information: `2 (S + 1) (p + 2) Y ≤ m₀`;
* the counting inequality `m₀ ≤ (S + 1)(p + 2) Y + N T h (B + 2)` forces `Y ≤ T`;
* `K ≥ 4 (ℓ + 2) / ε` separates `K + ℓ + 2` and `5 K + ℓ + 2` by more than the factor `5 - ε`, and the largest
  weight `5 K + ℓ + 3` is at most `n` when `20 (ℓ + 2) / ε + ℓ + 8 ≤ n`.

`param_choice_girth_nonvacuous` shows that all hypotheses hold for `n = 2 ^ 60`, `S = 0`, `B = 60`, `λ = 60`,
with `Y = 2 ^ 10`.
-/

namespace BdspSpace

theorem param_choice_girth (n S lam B h Y q r T κ β : ℕ)
    (hβ : β = 2 * lam * (B + 2)) (hlam : 1 ≤ lam) (hB : 1 ≤ B)
    (hκ1 : β ≤ κ) (hκ2 : 8 * (S + 1) ≤ κ)
    (hY : Y = 2 ^ h) (h1 : 1 ≤ h) (hhl : h ≤ lam)
    (hc1 : 8 * κ * β * Y ^ 3 ≤ n) (hc2 : 16 * κ ^ 2 * Y ^ 2 ≤ n)
    (hq1 : κ * Y ≤ q) (hq2 : q ≤ 2 * κ * Y) (hr : r = β * Y) :
    r ≤ q ∧
    1 + q ^ 2 + r * q + (r * q + 2) * Y ≤ n + 1 ∧
    2 * ((S + 1) * ((r * q + 2) * Y)) ≤ q ^ 2 * r ∧
    (q ^ 2 * r ≤ (S + 1) * ((r * q + 2) * Y) + q ^ 2 * (T * h * (B + 2)) → Y ≤ T) := by
  have hY2 : 2 ≤ Y := by
    rw [hY]; calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) h1
  have hβ6 : 6 ≤ β := by
    rw [hβ]; calc 6 = 2 * 1 * (1 + 2) := by norm_num
      _ ≤ 2 * lam * (B + 2) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hlam) (by omega)
  have hκ6 : 6 ≤ κ := le_trans hβ6 hκ1
  have hrq : r ≤ q := by rw [hr]; exact le_trans (Nat.mul_le_mul_right Y hκ1) hq1
  have hr2 : 2 ≤ r := by
    rw [hr]; calc 2 ≤ 6 * 2 := by norm_num
      _ ≤ β * Y := Nat.mul_le_mul hβ6 hY2
  have hq1' : 1 ≤ q := by nlinarith
  refine ⟨hrq, ?_, ?_, ?_⟩
  · -- node count
    have e1 : q ^ 2 ≤ 4 * κ ^ 2 * Y ^ 2 := by
      calc q ^ 2 ≤ (2 * κ * Y) ^ 2 := Nat.pow_le_pow_left hq2 2
        _ = 4 * κ ^ 2 * Y ^ 2 := by ring
    have e2 : r * q ≤ 2 * κ * β * Y ^ 2 := by
      rw [hr]; calc β * Y * q ≤ β * Y * (2 * κ * Y) := Nat.mul_le_mul_left _ hq2
        _ = 2 * κ * β * Y ^ 2 := by ring
    have e3 : (r * q + 2) * Y ≤ 2 * κ * β * Y ^ 3 + 2 * Y := by
      calc (r * q + 2) * Y ≤ (2 * κ * β * Y ^ 2 + 2) * Y := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * κ * β * Y ^ 3 + 2 * Y := by ring
    have e4 : 2 * (2 * κ * β * Y ^ 2) ≤ 2 * κ * β * Y ^ 3 := by
      have : 2 * (2 * κ * β * Y ^ 2) = (2 * κ * β * Y ^ 2) * 2 := by ring
      rw [this]; calc (2 * κ * β * Y ^ 2) * 2 ≤ (2 * κ * β * Y ^ 2) * Y := Nat.mul_le_mul_left _ hY2
        _ = 2 * κ * β * Y ^ 3 := by ring
    have e5 : 8 * Y ≤ 2 * κ * β * Y ^ 3 := by
      have hk : 72 ≤ 2 * κ * β := by nlinarith
      have hy : Y ≤ Y ^ 3 := by
        calc Y = Y ^ 1 := (pow_one Y).symm
          _ ≤ Y ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      calc 8 * Y ≤ 72 * Y ^ 3 := by nlinarith
        _ ≤ 2 * κ * β * Y ^ 3 := Nat.mul_le_mul_right _ hk
    nlinarith
  · -- half of the information
    have hP : 2 * ((S + 1) * ((r * q + 2) * Y)) ≤ 2 * ((S + 1) * (2 * (r * q) * Y)) := by
      have : r * q + 2 ≤ 2 * (r * q) := by nlinarith
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ this))
    have hq8 : 4 * (S + 1) * Y ≤ q :=
      le_trans (Nat.mul_le_mul_right Y (by omega : 4 * (S + 1) ≤ 8 * (S + 1)))
        (le_trans (Nat.mul_le_mul_right Y hκ2) hq1)
    calc 2 * ((S + 1) * ((r * q + 2) * Y)) ≤ 2 * ((S + 1) * (2 * (r * q) * Y)) := hP
      _ = (4 * (S + 1) * Y) * (r * q) := by ring
      _ ≤ q * (r * q) := Nat.mul_le_mul_right _ hq8
      _ = q ^ 2 * r := by ring
  · -- counting forces T ≥ Y
    intro hcount
    have hq8 : 4 * (S + 1) * Y ≤ q :=
      le_trans (Nat.mul_le_mul_right Y (by omega : 4 * (S + 1) ≤ 8 * (S + 1)))
        (le_trans (Nat.mul_le_mul_right Y hκ2) hq1)
    have hhalf : 2 * ((S + 1) * ((r * q + 2) * Y)) ≤ q ^ 2 * r := by
      have : r * q + 2 ≤ 2 * (r * q) := by nlinarith
      calc 2 * ((S + 1) * ((r * q + 2) * Y)) ≤ 2 * ((S + 1) * (2 * (r * q) * Y)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ this))
        _ = (4 * (S + 1) * Y) * (r * q) := by ring
        _ ≤ q * (r * q) := Nat.mul_le_mul_right _ hq8
        _ = q ^ 2 * r := by ring
    have hm : q ^ 2 * r ≤ 2 * (q ^ 2 * (T * h * (B + 2))) := by omega
    have hq2pos : 0 < q ^ 2 := by positivity
    have hr' : r ≤ 2 * (T * h * (B + 2)) := by
      have : q ^ 2 * r ≤ q ^ 2 * (2 * (T * h * (B + 2))) := by
        calc q ^ 2 * r ≤ 2 * (q ^ 2 * (T * h * (B + 2))) := hm
          _ = q ^ 2 * (2 * (T * h * (B + 2))) := by ring
      exact Nat.le_of_mul_le_mul_left this hq2pos
    rw [hr, hβ] at hr'
    have hT : 2 * lam * (B + 2) * Y ≤ 2 * lam * (B + 2) * T := by
      calc 2 * lam * (B + 2) * Y ≤ 2 * (T * h * (B + 2)) := hr'
        _ ≤ 2 * (T * lam * (B + 2)) := by
            apply Nat.mul_le_mul_left; apply Nat.mul_le_mul_right; exact Nat.mul_le_mul_left _ hhl
        _ = 2 * lam * (B + 2) * T := by ring
    have hpos : 0 < 2 * lam * (B + 2) := by positivity
    exact Nat.le_of_mul_le_mul_left hT hpos

/-- Separation of the two distances and the weight bound of Theorem 7 (`c = ℓ + 2`). -/
theorem girth_separation (c : ℝ) (hc : 0 < c) (ε K : ℝ) (hε : 0 < ε) (hK : 4 * c / ε ≤ K) :
    (5 - ε) * (K + c) < 5 * K + c := by
  have h1 : 4 * c ≤ ε * K := by
    have := (div_le_iff₀ hε).mp hK; linarith
  nlinarith

theorem girth_weight (c n ε K : ℝ) (_hε : 0 < ε) (hK : K < 4 * c / ε + 1)
    (hn : 20 * c / ε + c + 6 ≤ n) : 5 * K + c + 1 ≤ n := by
  have : 5 * K < 20 * c / ε + 5 := by
    have : 5 * (4 * c / ε) = 20 * c / ε := by ring
    linarith
  linarith

/-- All hypotheses of `param_choice_girth` hold for `n = 2 ^ 60`, `S = 0`, `B = λ = 60`, `Y = 2 ^ 10`,
`κ = β = 7440`, `q = κ Y`, `r = β Y`, and the conclusion `Y ≤ T` is then a bound of `1024` rounds. -/
theorem param_choice_girth_nonvacuous :
    ∃ n S lam B h Y q r κ β : ℕ, β = 2 * lam * (B + 2) ∧ 1 ≤ lam ∧ 1 ≤ B ∧ β ≤ κ ∧ 8 * (S + 1) ≤ κ ∧ Y = 2 ^ h ∧
      1 ≤ h ∧ h ≤ lam ∧ 8 * κ * β * Y ^ 3 ≤ n ∧ 16 * κ ^ 2 * Y ^ 2 ≤ n ∧ κ * Y ≤ q ∧ q ≤ 2 * κ * Y ∧
      r = β * Y ∧ Y = 1024 :=
  ⟨2 ^ 60, 0, 60, 60, 10, 1024, 7440 * 1024, 7440 * 1024, 7440, 7440,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩

end BdspSpace
