import Mathlib

/-!
# Steps of the dimension lower bound for quantum linear bandits

* `regret_geom`: for `‖x‖ ≤ 1`, a unit vector `n` and `θ = s n` with `s ≥ 0`,
  `(s - ⟨x, θ⟩)/2 ≥ (s/4) ‖x - n‖²`, in any real inner product space.
* `mean_range`: `‖x‖ ≤ 1` and `‖θ‖ ≤ 1/2` give `(1 + ⟨x, θ⟩)/2 ∈ [1/4, 3/4]`.
* `slope`: for `μ ∈ [1/4, 3/4]`, `μ(1 - μ) ≥ 3/16`, so `1/(2√(μ(1 - μ))) ≤ 2/√3`, the slope of
  `arcsin √μ`.
* `pou`, `pou_grad`: `cos²u + cos²(u - π/2) = 1` and `sin²u + sin²(u - π/2) = 1`, the two
  overlapping cells of the partition of unity and of its gradient.
* `first_coord`: `y² ≤ 1/4` gives `√(1 - y²) ≥ √3/2`.
-/

open Real

namespace BanditDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `(s - ⟨x, s n⟩)/2 ≥ (s/4) ‖x - n‖²` for `‖x‖ ≤ 1`, `‖n‖ = 1`, `s ≥ 0`. -/
theorem regret_geom (x n : E) (s : ℝ) (hx : ‖x‖ ≤ 1) (hn : ‖n‖ = 1) (hs : 0 ≤ s) :
    s / 4 * ‖x - n‖ ^ 2 ≤ (s - inner ℝ x (s • n)) / 2 := by
  have h1 : ‖x - n‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x n + ‖n‖ ^ 2 := norm_sub_sq_real x n
  have h2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  rw [inner_smul_right, h1, hn]
  nlinarith

/-- `(1 + ⟨x, θ⟩)/2 ∈ [1/4, 3/4]` for `‖x‖ ≤ 1`, `‖θ‖ ≤ 1/2`. -/
theorem mean_range (x θ : E) (hx : ‖x‖ ≤ 1) (hθ : ‖θ‖ ≤ 1 / 2) :
    1 / 4 ≤ (1 + inner ℝ x θ) / 2 ∧ (1 + inner ℝ x θ) / 2 ≤ 3 / 4 := by
  have hcs := abs_real_inner_le_norm x θ
  have : ‖x‖ * ‖θ‖ ≤ 1 / 2 := by
    calc ‖x‖ * ‖θ‖ ≤ 1 * (1 / 2) := mul_le_mul hx hθ (norm_nonneg _) (by norm_num)
      _ = 1 / 2 := by norm_num
  have := abs_le.1 (hcs.trans this)
  constructor <;> linarith [this.1, this.2]

/-- `μ(1 - μ) ≥ 3/16` on `[1/4, 3/4]`, and the slope `1/(2√(μ(1 - μ)))` is at most `2/√3`. -/
theorem slope {μ : ℝ} (h1 : 1 / 4 ≤ μ) (h2 : μ ≤ 3 / 4) :
    3 / 16 ≤ μ * (1 - μ) ∧ 1 / (2 * √(μ * (1 - μ))) ≤ 2 / √3 := by
  have hq : 3 / 16 ≤ μ * (1 - μ) := by nlinarith
  refine ⟨hq, ?_⟩
  have hs : √3 / 4 ≤ √(μ * (1 - μ)) := by
    rw [show √3 / 4 = √(3 / 16) by
      rw [show (3 : ℝ) / 16 = 3 / 4 ^ 2 by norm_num, sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4 ^ 2),
        sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt hq
  have h3 : 0 < √3 := by positivity
  rw [div_le_div_iff₀ (by positivity) h3]
  nlinarith

/-- Partition of unity on two overlapping cells: `cos²u + cos²(u - π/2) = 1`. -/
theorem pou (u : ℝ) : cos u ^ 2 + cos (u - π / 2) ^ 2 = 1 := by
  rw [cos_sub_pi_div_two]; exact cos_sq_add_sin_sq u

/-- Its gradient: `sin²u + sin²(u - π/2) = 1`, so `∑_k |∇√W_k|² = D (π/(2ε))²`. -/
theorem pou_grad (u : ℝ) : sin u ^ 2 + sin (u - π / 2) ^ 2 = 1 := by
  rw [sin_sub_pi_div_two, neg_sq]; exact sin_sq_add_cos_sq u

/-- `y² ≤ 1/4` gives `n₁ = √(1 - y²) ≥ √3/2`. -/
theorem first_coord {y2 : ℝ} (h : y2 ≤ 1 / 4) : √3 / 2 ≤ √(1 - y2) := by
  rw [show √3 / 2 = √(3 / 4) by
    rw [show (3 : ℝ) / 4 = 3 / 2 ^ 2 by norm_num, sqrt_div' _ (by norm_num : (0:ℝ) ≤ 2 ^ 2),
      sqrt_sq (by norm_num)]]
  exact sqrt_le_sqrt (by linarith)

/-! ## Non-vacuity -/

/-- `regret_geom` is attained with equality at `x = n`: both sides vanish. -/
theorem regret_geom_tight (n : E) (hn : ‖n‖ = 1) (s : ℝ) :
    s / 4 * ‖n - n‖ ^ 2 = 0 ∧ (s - inner ℝ n (s • n)) / 2 = 0 := by
  refine ⟨by simp, ?_⟩
  rw [inner_smul_right, real_inner_self_eq_norm_sq, hn]; ring

/-- `slope` is sharp at the end points: `μ = 1/4` gives `μ(1 - μ) = 3/16`. -/
theorem slope_tight : (1 / 4 : ℝ) * (1 - 1 / 4) = 3 / 16 := by norm_num

/-- `mean_range` needs `‖θ‖ ≤ 1/2`: in `ℝ`, `x = 1`, `θ = 1` gives mean `1 > 3/4`. -/
theorem mean_range_needs : ¬ ((1 + inner ℝ (1 : ℝ) (1 : ℝ)) / 2 ≤ 3 / 4) := by
  simp; norm_num

end BanditDim
