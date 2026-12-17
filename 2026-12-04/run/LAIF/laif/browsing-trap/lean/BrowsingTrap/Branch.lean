import Mathlib

/-!
# Browsing trap: the equilibrium branch and the recovery density

A tree species with canopy share `C` and saplings in `k` height classes `n 0, …, n (k-1)`. Seeds `f C (1 - C)` enter
class 0, saplings advance at rate `g`, and every class has the exit rate `O = g + m + μ φ`, with the per-sapling
browse rate `φ = a D / (1 + a h N)` of browsers at density `D` and `N` the browsable saplings. Escape from the top
class recruits to the canopy with efficiency `e`, and the canopy dies at rate `mC`.
-/

namespace BrowsingTrap

/-- Equilibrium conditions of the sapling classes and the canopy. -/
structure Equilibrium (k : ℕ) (f g e mC C O : ℝ) (n : ℕ → ℝ) : Prop where
  first : n 0 * O = f * C * (1 - C)
  step : ∀ c, c + 1 < k → n (c + 1) * O = g * n c
  recruit : e * g * n (k - 1) = mC * C

lemma class_formula {k : ℕ} {f g e mC C O : ℝ} {n : ℕ → ℝ} (h : Equilibrium k f g e mC C O n) (hO : O ≠ 0) :
    ∀ c, c < k → n c = f * C * (1 - C) * g ^ c / O ^ (c + 1) := by
  intro c
  induction c with
  | zero => intro _; field_simp; simpa [mul_comm] using h.first
  | succ c ih =>
    intro hc
    have h1 := h.step c hc
    rw [ih (by omega)] at h1
    rw [eq_div_iff (pow_ne_zero _ hO)]
    have h2 : n (c + 1) * O ^ (c + 1 + 1) = (n (c + 1) * O) * O ^ (c + 1) := by ring
    rw [h2, h1]
    field_simp
    ring

/-- **Branch equation.** At an equilibrium with `C > 0`, `e f g^k (1 - C) = mC O^k`, so the exit rate is
`O*(C) = ((1 - C)/κ)^(1/k)` with `κ = mC / (e f g^k)`. -/
theorem branch_exit_rate {k : ℕ} (hk : 0 < k) {f g e mC C O : ℝ} {n : ℕ → ℝ}
    (h : Equilibrium k f g e mC C O n) (hO : O ≠ 0) (hC : C ≠ 0) :
    e * f * g ^ k * (1 - C) = mC * O ^ k := by
  have hn := class_formula h hO (k - 1) (by omega)
  have hr := h.recruit
  rw [hn, Nat.sub_add_cancel hk] at hr
  have hgk : g * g ^ (k - 1) = g ^ k := by
    rw [← pow_succ', Nat.sub_add_cancel hk]
  field_simp at hr
  rw [← hgk]; linear_combination hr

/-- **Browsable saplings on the branch.** `N = f C (1 - C) / O · ∑_{c<k} (g/O)^c`. -/
theorem branch_saplings {k : ℕ} {f g e mC C O : ℝ} {n : ℕ → ℝ} (h : Equilibrium k f g e mC C O n)
    (hO : O ≠ 0) :
    ∑ c ∈ Finset.range k, n c = f * C * (1 - C) / O * ∑ c ∈ Finset.range k, (g / O) ^ c := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [class_formula h hO c (Finset.mem_range.mp hc), div_pow, pow_succ', div_mul_div_comm]

/-- **Browser density on the branch.** From `O = g + m + μ φ` and `φ (1 + a h N) = a D`,
`D = φ (1 + a h N) / a` with `φ = (O - g - m) / μ`. -/
theorem branch_density {g m μ a h N D O φ : ℝ} (hμ : μ ≠ 0) (ha : a ≠ 0) (hO : O = g + m + μ * φ)
    (hφ : φ * (1 + a * h * N) = a * D) :
    φ = (O - g - m) / μ ∧ D = φ * (1 + a * h * N) / a := by
  constructor
  · rw [hO]; field_simp; ring
  · rw [hφ]; field_simp

/-- **Recovery density.** The invasion rate `e f g^k / (g + m + μ a D)^k - mC` of the empty state is negative
exactly when `D > D_r = (O_r - g - m) / (μ a)`, where `O_r > 0` is the `k`-th root of `e f g^k / mC`.
The satiation `h` does not enter. -/
theorem recovery_threshold {k : ℕ} (hk : k ≠ 0) {f g e mC m μ a D Or : ℝ} (hmC : 0 < mC)
    (hμa : 0 < μ * a) (hpos : 0 < g + m + μ * a * D) (hOr : 0 < Or)
    (hroot : Or ^ k = e * f * g ^ k / mC) :
    e * f * g ^ k / (g + m + μ * a * D) ^ k - mC < 0 ↔ (Or - g - m) / (μ * a) < D := by
  have hP : 0 < (g + m + μ * a * D) ^ k := pow_pos hpos k
  rw [sub_neg, div_lt_iff₀ hP, div_lt_iff₀ hμa]
  have : e * f * g ^ k = mC * Or ^ k := by rw [hroot]; field_simp
  rw [this, mul_lt_mul_iff_right₀ hmC, pow_lt_pow_iff_left₀ hOr.le hpos.le hk]
  constructor <;> intro H <;> nlinarith

/-! ## Non-vacuity -/

/-- One height class, `f = 2`, `g = e = mC = 1`, `C = 1/2`, `O = 1`: an equilibrium exists. -/
example : Equilibrium 1 2 1 1 1 (1/2) 1 (fun _ => 1/2) :=
  ⟨by norm_num, fun c hc => by omega, by norm_num⟩

/-- The recovery threshold is crossed in both directions: with `e f g / mC = 4` and `O_r = 4`, `g = m = 1`,
`μ a = 1`, the threshold is `D_r = 2`; `D = 3` gives decline and `D = 1` growth of the empty state. -/
example : (4 : ℝ) / (1 + 1 + 1 * 3) ^ 1 - 1 < 0 ∧ ¬ ((4 : ℝ) / (1 + 1 + 1 * 1) ^ 1 - 1 < 0) := by norm_num

end BrowsingTrap
