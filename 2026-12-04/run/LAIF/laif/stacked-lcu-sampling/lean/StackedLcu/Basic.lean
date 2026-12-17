import Mathlib

/-!
# Scalar steps of sampling the loss of stacked linear combinations of unitaries

* `hoeffding_count`: `N ≥ 2H² ln(2/δ)/ε²` gives `2 exp(-N ε²/(2H²)) ≤ δ`, the tail of the mean of
  `N` samples with values in `[-H, H]`.
* `gradient_count`: with values in `[-2H, 2H]` the count is `4` times larger.
* `quad_norm`: coefficients with squares summing to one, at most `n(2n - 1)` of them, have
  `‖h‖₁² ≤ n(2n - 1)`.
* `softmax_sum`, `softmax_le`: for a softmax `a` and one logit `j`,
  `∑_i |a_i(δ_ij - a_j)| = 2a_j(1 - a_j) ≤ 1/2`.
* `postsel_layer`, `postsel`: `k · 2/(k(k + 1)) = 2/(k + 1)`, and the product over `l` layers is
  `(2/(k + 1))^l`.
-/

open Real Finset

namespace StackedLcu

/-- Hoeffding count: `N ≥ 2H² ln(2/δ)/ε²` gives `2 exp(-N ε²/(2H²)) ≤ δ`. -/
theorem hoeffding_count {N H ε δ : ℝ} (hH : 0 < H) (hε : 0 < ε) (hδ : 0 < δ)
    (hN : 2 * H ^ 2 * log (2 / δ) / ε ^ 2 ≤ N) : 2 * exp (-(N * ε ^ 2 / (2 * H ^ 2))) ≤ δ := by
  have hl : log (2 / δ) ≤ N * ε ^ 2 / (2 * H ^ 2) := by
    rw [div_le_iff₀ (by positivity)] at hN
    rw [le_div_iff₀ (by positivity)]; linarith
  have : exp (-(N * ε ^ 2 / (2 * H ^ 2))) ≤ δ / 2 := by
    rw [show δ / 2 = exp (-log (2 / δ)) by
      rw [exp_neg, exp_log (by positivity)]; field_simp]
    exact exp_le_exp.2 (by linarith)
  linarith

/-- Gradients: values in `[-2H, 2H]` need `N` multiplied by `4`. -/
theorem gradient_count {H ε δ : ℝ} :
    2 * (2 * H) ^ 2 * log (2 / δ) / ε ^ 2 = 4 * (2 * H ^ 2 * log (2 / δ) / ε ^ 2) := by
  ring

/-- `‖h‖₁² ≤ n(2n - 1)` for coefficients with `∑ |h_t|² = 1`, at most `n(2n - 1)` of them. -/
theorem quad_norm {ι : Type*} (s : Finset ι) (h : ι → ℂ) (n : ℕ)
    (hs : (s.card : ℝ) ≤ n * (2 * n - 1)) (h1 : ∑ t ∈ s, ‖h t‖ ^ 2 = 1) :
    (∑ t ∈ s, ‖h t‖) ^ 2 ≤ n * (2 * n - 1) := by
  calc (∑ t ∈ s, ‖h t‖) ^ 2 ≤ s.card * ∑ t ∈ s, ‖h t‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = s.card := by rw [h1, mul_one]
    _ ≤ n * (2 * n - 1) := hs

/-- Softmax derivative: `∑_i |a_i(δ_ij - a_j)| = 2a_j(1 - a_j)` for a distribution `a`. -/
theorem softmax_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (h1 : ∑ i, a i = 1) (j : ι) :
    ∑ i, |a i * ((if i = j then 1 else 0) - a j)| = 2 * a j * (1 - a j) := by
  have hj1 : a j ≤ 1 := by
    rw [← h1]; exact Finset.single_le_sum (fun i _ => ha i) (mem_univ j)
  rw [← Finset.add_sum_erase _ _ (mem_univ j), if_pos rfl]
  have hrest : ∑ i ∈ univ.erase j, |a i * ((if i = j then 1 else 0) - a j)| =
      ∑ i ∈ univ.erase j, a i * a j := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [if_neg (Finset.ne_of_mem_erase hi), zero_sub, mul_neg, abs_neg,
      abs_of_nonneg (mul_nonneg (ha i) (ha j))]
  have hs : ∑ i ∈ univ.erase j, a i = 1 - a j := by
    have := Finset.add_sum_erase univ a (mem_univ j); linarith
  rw [hrest, ← Finset.sum_mul, hs, abs_of_nonneg (mul_nonneg (ha j) (by linarith))]
  ring

/-- `2a(1 - a) ≤ 1/2`. -/
theorem softmax_le (x : ℝ) : 2 * x * (1 - x) ≤ 1 / 2 := by nlinarith [sq_nonneg (x - 1 / 2)]

/-- One layer of Proposition 4: `k · 2/(k(k + 1)) = 2/(k + 1)`, the second moment `∑_i E[a_i²]`
for `a` uniform on the simplex. -/
theorem postsel_layer {k : ℝ} (hk : 0 < k) : k * (2 / (k * (k + 1))) = 2 / (k + 1) := by
  field_simp

/-- Proposition 4: the product over `l` independent layers is `(2/(k + 1))^l`. -/
theorem postsel {k : ℝ} (hk : 0 < k) (l : ℕ) :
    ∏ _j ∈ range l, k * (2 / (k * (k + 1))) = (2 / (k + 1)) ^ l := by
  rw [Finset.prod_const, Finset.card_range, postsel_layer hk]

/-! ## Non-vacuity -/

/-- `softmax_le` is attained at `a_j = 1/2`, so the constant `1/2` is sharp. -/
theorem softmax_tight : 2 * (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 2 := by norm_num

/-- `softmax_sum` applies: the uniform distribution on two points. -/
theorem softmax_hyps_sat : ∃ a : Fin 2 → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1 :=
  ⟨fun _ => 1 / 2, fun _ => by norm_num, by norm_num⟩

/-- `hoeffding_count` has content: with too few samples, `N = 0`, the tail bound `2 > δ` fails
for `δ = 1`. -/
theorem hoeffding_can_fail : ¬ (2 * exp (-((0 : ℝ) * 1 ^ 2 / (2 * 1 ^ 2))) ≤ 1) := by
  simp

end StackedLcu
