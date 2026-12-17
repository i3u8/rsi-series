import Mathlib

/-!
# Browsing trap with several tree species: invasion lines

A rare species with reproduction potential `R = e f g^k / mC` on free space `s` has reproduction number
`R s / O^k`, with exit rate `O = g + m + μ π Ψ` at the satiated browse level `Ψ`. Write `ρ` for the positive
`k`-th root of `R s`; with `t = s^(1/k)`, `ρ = A π t` for `A = R^(1/k) / π`.
-/

namespace BrowsingTrap

/-- A rare species grows exactly when its exit rate is below the `k`-th root of `R s`. -/
theorem grows_iff {k : ℕ} (hk : k ≠ 0) {R s O ρ : ℝ} (hO : 0 < O) (hρ : 0 < ρ) (hroot : ρ ^ k = R * s) :
    1 < R * s / O ^ k ↔ O < ρ := by
  rw [one_lt_div (pow_pos hO k), ← hroot, pow_lt_pow_iff_left₀ hO.le hρ.le hk]

/-- **Invasion line.** With `O = g + m + μ π Ψ` and `π > 0`, `O < ρ` iff `μ Ψ < (ρ - g - m) / π`. -/
theorem grows_iff_line {g m μ π Ψ ρ : ℝ} (hπ : 0 < π) :
    g + m + μ * π * Ψ < ρ ↔ μ * Ψ < (ρ - g - m) / π := by
  rw [lt_div_iff₀ hπ]; constructor <;> intro h <;> linarith

/-- **Invasion of a monoculture.** If the resident `i` sits on its line, `μ Ψ = A_i t - B_i`, then species `j`
grows from rare iff `(A_j - A_i) t > B_j - B_i`. -/
theorem invades_iff {Ai Bi Aj Bj t μΨ : ℝ} (hres : μΨ = Ai * t - Bi) :
    μΨ < Aj * t - Bj ↔ Bj - Bi < (Aj - Ai) * t := by
  subst hres; constructor <;> intro h <;> linarith

/-- **Regimes.** With `A_j > A_i` and `t* = (B_j - B_i)/(A_j - A_i)`, species `j` invades a monoculture of `i`
iff `t_i > t*`, and `i` invades a monoculture of `j` iff `t_j < t*`. -/
theorem regimes {Ai Bi Aj Bj ti tj : ℝ} (hA : Ai < Aj) :
    (Bj - Bi < (Aj - Ai) * ti ↔ (Bj - Bi) / (Aj - Ai) < ti) ∧
    (Bi - Bj < (Ai - Aj) * tj ↔ tj < (Bj - Bi) / (Aj - Ai)) := by
  have h : 0 < Aj - Ai := sub_pos.mpr hA
  constructor
  · rw [div_lt_iff₀ h, mul_comm]
  · rw [lt_div_iff₀ h]; constructor <;> intro H <;> nlinarith

/-- Two invasion lines with different slopes meet at most once. -/
theorem crossing_unique {Ai Bi Aj Bj t t' : ℝ} (hA : Ai ≠ Aj)
    (h : Ai * t - Bi = Aj * t - Bj) (h' : Ai * t' - Bi = Aj * t' - Bj) : t = t' := by
  have : (Ai - Aj) * (t - t') = 0 := by linear_combination h - h'
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd (sub_eq_zero.mp h0) hA
  · exact sub_eq_zero.mp h0

/-! ## Non-vacuity -/

/-- Both regimes occur: with `A_i = 1`, `B_i = 0`, `A_j = 2`, `B_j = 1/2` (so `t* = 1/2`), `j` invades at
`t_i = 3/4` and not at `t_i = 1/4`. -/
example : ((1 : ℝ)/2 - 0 < (2 - 1) * (3/4)) ∧ ¬ ((1 : ℝ)/2 - 0 < (2 - 1) * (1/4)) := by norm_num

/-- `grows_iff` has satisfiable hypotheses: `k = 2`, `R s = 4`, `ρ = 2`, `O = 1`. -/
example : (2 : ℝ) ^ 2 = 4 * 1 ∧ 1 < (4 : ℝ) * 1 / 1 ^ 2 := by norm_num

end BrowsingTrap
