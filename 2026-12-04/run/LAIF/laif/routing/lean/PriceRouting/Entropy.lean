import Mathlib

/-!
# The entropy term of logit routing

For path flows f ≥ 0 of one origin with total demand d > 0 over a finite set of m paths, the entropy term
Σ f log (f / d) lies between −d log m and 0. With the optimality of the regularized flow this bounds its cost:
cost(x_θ) ≤ cost(x) + (1/θ) Σ_o d_o log m_o for every feasible flow x.
-/

open Finset Real

namespace PriceRouting

/-- Gibbs per term: f − d/m ≤ f log (f m / d). -/
theorem term_ge {f d m : ℝ} (hf : 0 ≤ f) (hd : 0 < d) (hm : 0 < m) :
    f - d / m ≤ f * log (f * m / d) := by
  rcases eq_or_lt_of_le hf with h | h
  · subst h; simp; positivity
  · have hy : 0 < d / (f * m) := by positivity
    have hlog := log_le_sub_one_of_pos hy
    have e : log (f * m / d) = -log (d / (f * m)) := by
      rw [← log_inv]; congr 1; field_simp
    have h2 : f * (1 - d / (f * m)) ≤ f * (-log (d / (f * m))) :=
      mul_le_mul_of_nonneg_left (by linarith) hf
    have h3 : f * (1 - d / (f * m)) = f - d / m := by field_simp
    rw [e]; linarith

/-- Lower bound of the entropy term: −d log m ≤ Σ f log (f / d). -/
theorem entropy_ge {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (d : ℝ) (hd : 0 < d)
    (hsum : ∑ i ∈ s, f i = d) : -(d * log s.card) ≤ ∑ i ∈ s, f i * log (f i / d) := by
  have hne : s.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, sum_empty] at hsum; linarith
  have hm : (0 : ℝ) < s.card := by exact_mod_cast hne.card_pos
  have split : ∀ i ∈ s, f i * log (f i / d) = f i * log (f i * s.card / d) - f i * log s.card := by
    intro i hi
    rcases eq_or_lt_of_le (hf i hi) with h | h
    · rw [← h]; simp
    · rw [show f i * s.card / d = f i / d * s.card by ring, log_mul (by positivity) (by positivity)]; ring
  rw [sum_congr rfl split, sum_sub_distrib, ← sum_mul, hsum]
  have hlow : ∑ i ∈ s, (f i - d / s.card) ≤ ∑ i ∈ s, f i * log (f i * s.card / d) :=
    sum_le_sum fun i hi => term_ge (hf i hi) hd hm
  rw [sum_sub_distrib, hsum, sum_const, nsmul_eq_mul] at hlow
  have : (s.card : ℝ) * (d / s.card) = d := by field_simp
  linarith

/-- Upper bound of the entropy term: Σ f log (f / d) ≤ 0. -/
theorem entropy_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (d : ℝ) (hd : 0 < d)
    (hsum : ∑ i ∈ s, f i = d) : ∑ i ∈ s, f i * log (f i / d) ≤ 0 := by
  apply sum_nonpos
  intro i hi
  have hfi : f i ≤ d := hsum ▸ single_le_sum hf hi
  have : log (f i / d) ≤ 0 := log_nonpos (div_nonneg (hf i hi) hd.le) ((div_le_one hd).2 hfi)
  exact mul_nonpos_of_nonneg_of_nonpos (hf i hi) this

/-- Cost of the regularized optimum. Origins o ∈ O with demand d o > 0 and path sets P o; a flow assigns f o p ≥ 0
to every path with Σ_p f o p = d o. If the flow fθ minimizes cost + (1/θ) · entropy over a set containing the flow
g, then cost fθ ≤ cost g + (1/θ) Σ_o d o log |P o|. -/
theorem cost_le {κ ι : Type*} (O : Finset κ) (P : κ → Finset ι) (d : κ → ℝ) (hd : ∀ o ∈ O, 0 < d o)
    (cost : (κ → ι → ℝ) → ℝ) (θ : ℝ) (hθ : 0 < θ) (fθ g : κ → ι → ℝ)
    (hfθ : ∀ o ∈ O, (∀ p ∈ P o, 0 ≤ fθ o p) ∧ ∑ p ∈ P o, fθ o p = d o)
    (hg : ∀ o ∈ O, (∀ p ∈ P o, 0 ≤ g o p) ∧ ∑ p ∈ P o, g o p = d o)
    (hopt : cost fθ + (1 / θ) * ∑ o ∈ O, ∑ p ∈ P o, fθ o p * log (fθ o p / d o)
      ≤ cost g + (1 / θ) * ∑ o ∈ O, ∑ p ∈ P o, g o p * log (g o p / d o)) :
    cost fθ ≤ cost g + (1 / θ) * ∑ o ∈ O, d o * log (P o).card := by
  have hlow : -(∑ o ∈ O, d o * log (P o).card) ≤ ∑ o ∈ O, ∑ p ∈ P o, fθ o p * log (fθ o p / d o) := by
    rw [← sum_neg_distrib]
    exact sum_le_sum fun o ho => entropy_ge _ _ (hfθ o ho).1 _ (hd o ho) (hfθ o ho).2
  have hup : ∑ o ∈ O, ∑ p ∈ P o, g o p * log (g o p / d o) ≤ 0 :=
    sum_nonpos fun o ho => entropy_le _ _ (hg o ho).1 _ (hd o ho) (hg o ho).2
  have h1 : (1 / θ) * -(∑ o ∈ O, d o * log (P o).card)
      ≤ (1 / θ) * ∑ o ∈ O, ∑ p ∈ P o, fθ o p * log (fθ o p / d o) :=
    mul_le_mul_of_nonneg_left hlow (by positivity)
  have h2 : (1 / θ) * ∑ o ∈ O, ∑ p ∈ P o, g o p * log (g o p / d o) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hup
  linarith

end PriceRouting
