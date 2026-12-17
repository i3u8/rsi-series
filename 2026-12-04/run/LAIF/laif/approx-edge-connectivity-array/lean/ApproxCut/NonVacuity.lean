import ApproxCut.Counting

/-!
# Content of the counting statements

* `degSum_needs_cross`: in the triangle, the degrees over `S = {0}` exceed `|S|²`, so the term for
  the edges leaving `S` in `degSum_le` is needed.
* `fresh_cost_sat`: the hypotheses of `fresh_cost` hold for `a = 1, c = 3, p = 1, D = 4, r = 1`, and
  there `√(D / r) = 2 > a`, so the term `√(3 / p)` is needed.
* `exhausted_cost_sat`: the hypotheses of `exhausted_cost` hold for `a = 0, c = 3, p = 1, D = 3, u = 1`,
  and there `√D > a`.
-/

namespace ApproxCut

theorem degSum_needs_cross :
    (({0} : Finset (Fin 3)).card ^ 2 : ℕ) < ∑ v ∈ ({0} : Finset (Fin 3)), (SimpleGraph.completeGraph (Fin 3)).degree v := by
  simp [SimpleGraph.complete_graph_degree]

theorem fresh_cost_sat :
    (0 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 ∧ (4 : ℝ) ≤ 1 ^ 2 + 3 ∧ (3 : ℝ) ≤ 1 * 3 ∧ (1 : ℝ) * 3 / 3 ≤ 1 ∧
      (1 : ℝ) < Real.sqrt (4 / 1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show (4 : ℝ) / 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

theorem exhausted_cost_sat :
    (0 : ℝ) < 1 ∧ (3 : ℝ) ≤ 0 ^ 2 + 3 ∧ (3 : ℝ) ≤ 3 * 1 / 1 ∧ (0 : ℝ) < Real.sqrt 3 := by
  refine ⟨by norm_num, by norm_num, by norm_num, Real.sqrt_pos.mpr (by norm_num)⟩

end ApproxCut
