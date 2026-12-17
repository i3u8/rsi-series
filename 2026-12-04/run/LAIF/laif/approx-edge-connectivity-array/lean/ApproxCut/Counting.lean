import SmallCut.Certificate
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Counting inequalities for approximate edge connectivity

The cost of one Borůvka phase of the approximation algorithm rests on these facts.

* `degSum_le`: in a simple graph, the degrees of a vertex set `S` sum to at most `|S|² + c`, where `c`
  counts the pairs `(v, w)` with `v ∈ S`, `w ∉ S` adjacent, one per edge leaving `S`.
* `fresh_cost`: a search over `D ≤ a² + c` entries with at least `p c / 3` solutions, `p c ≥ 3`,
  has `√(D / r) ≤ a + √(3 / p)`.
* `exhausted_cost`: if `c ≤ 3 u / p`, then `√D ≤ a + √(3 u / p)`.
* `phase_bound`: if each component costs at most `a_C + √(3 / p) + √(3 u_C / p)`, with
  `∑ a_C ≤ n`, at most `N` components and `∑ u_C ≤ 2 i N`, the phase costs at most
  `n + N √(3 / p) + N √(6 i / p)`.
-/

namespace ApproxCut

open Finset

/-- In a simple graph, the degrees over `S` sum to at most `|S|²` plus the edges leaving `S`. -/
theorem degSum_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    ∑ v ∈ S, G.degree v ≤ S.card ^ 2 + ∑ v ∈ S, (G.neighborFinset v \ S).card := by
  have h : ∀ v ∈ S, G.degree v ≤ S.card + (G.neighborFinset v \ S).card := by
    intro v _
    rw [← G.card_neighborFinset_eq_degree, ← Finset.card_inter_add_card_sdiff (G.neighborFinset v) S]
    exact Nat.add_le_add_right (Finset.card_le_card Finset.inter_subset_right) _
  calc ∑ v ∈ S, G.degree v ≤ ∑ v ∈ S, (S.card + (G.neighborFinset v \ S).card) := Finset.sum_le_sum h
    _ = S.card ^ 2 + ∑ v ∈ S, (G.neighborFinset v \ S).card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, sq]

/-- A search with many solutions: `√(D / r) ≤ a + √(3 / p)`. -/
theorem fresh_cost {a c p D r : ℝ} (ha : 0 ≤ a) (hp : 0 < p) (hD : D ≤ a ^ 2 + c)
    (hpc : 3 ≤ p * c) (hr : p * c / 3 ≤ r) :
    Real.sqrt (D / r) ≤ a + Real.sqrt (3 / p) := by
  have hc : 0 < c := by
    rcases le_or_gt c 0 with h | h
    · nlinarith
    · exact h
  have hr0 : 0 < r := by have : 0 < p * c := by positivity
                         linarith
  have key : D / r ≤ a ^ 2 + 3 / p := by
    rw [div_le_iff₀ hr0]
    have h1 : a ^ 2 ≤ a ^ 2 * r := by
      have : 1 ≤ r := by linarith
      nlinarith [sq_nonneg a]
    have h2 : c ≤ 3 / p * r := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hp]; linarith
    nlinarith
  calc Real.sqrt (D / r) ≤ Real.sqrt (a ^ 2 + 3 / p) := Real.sqrt_le_sqrt key
    _ ≤ a + Real.sqrt (3 / p) := by
      rw [Real.sqrt_le_left (add_nonneg ha (Real.sqrt_nonneg _))]
      have h3 : 0 ≤ 3 / p := by positivity
      nlinarith [Real.sq_sqrt h3, Real.sqrt_nonneg (3 / p)]

/-- An exhausted component: `√D ≤ a + √(3 u / p)`, also for a failed search. -/
theorem exhausted_cost {a c p D u : ℝ} (ha : 0 ≤ a) (hp : 0 < p) (hu : 0 ≤ u) (hD : D ≤ a ^ 2 + c)
    (hc : c ≤ 3 * u / p) :
    Real.sqrt D ≤ a + Real.sqrt (3 * u / p) := by
  have h0 : 0 ≤ 3 * u / p := by positivity
  calc Real.sqrt D ≤ Real.sqrt (a ^ 2 + 3 * u / p) := Real.sqrt_le_sqrt (by linarith)
    _ ≤ a + Real.sqrt (3 * u / p) := by
      rw [Real.sqrt_le_left (add_nonneg ha (Real.sqrt_nonneg _))]
      nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg (3 * u / p)]

/-- Cauchy-Schwarz for square roots: `∑ √x ≤ √(|I| ∑ x)`. -/
theorem sum_sqrt_le_card {ι : Type*} (I : Finset ι) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∑ i ∈ I, Real.sqrt (x i) ≤ Real.sqrt (I.card * ∑ i ∈ I, x i) := by
  have h := SmallCut.sum_sqrt_le I (fun _ => (0 : ℝ)) x (fun _ => le_refl 0) hx
  simpa using h

/-- The cost of one phase. -/
theorem phase_bound {ι : Type*} (I : Finset ι) (cost a u : ι → ℝ) (p n N i : ℝ)
    (hp : 0 < p) (hu : ∀ C, 0 ≤ u C)
    (hcost : ∀ C ∈ I, cost C ≤ a C + Real.sqrt (3 / p) + Real.sqrt (3 * u C / p))
    (hn : ∑ C ∈ I, a C ≤ n) (hN : (I.card : ℝ) ≤ N) (hi : ∑ C ∈ I, u C ≤ 2 * i * N) :
    ∑ C ∈ I, cost C ≤ n + N * Real.sqrt (3 / p) + Real.sqrt (N * (6 * i * N / p)) := by
  have hx : ∀ C, 0 ≤ 3 * u C / p := fun C => by have := hu C; positivity
  have hcs := sum_sqrt_le_card I (fun C => 3 * u C / p) hx
  have hsum : ∑ C ∈ I, 3 * u C / p = 3 / p * ∑ C ∈ I, u C := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun C _ => by ring)
  have hN0 : 0 ≤ (I.card : ℝ) := Nat.cast_nonneg _
  have hS0 : 0 ≤ ∑ C ∈ I, u C := Finset.sum_nonneg (fun C _ => hu C)
  have hbig : (I.card : ℝ) * ∑ C ∈ I, 3 * u C / p ≤ N * (6 * i * N / p) := by
    rw [hsum]
    have h3 : 0 ≤ 3 / p := by positivity
    have e : N * (6 * i * N / p) = N * (3 / p * (2 * i * N)) := by ring
    rw [e]
    exact mul_le_mul hN (mul_le_mul_of_nonneg_left hi h3) (by positivity) (le_trans hN0 hN)
  calc ∑ C ∈ I, cost C
      ≤ ∑ C ∈ I, (a C + Real.sqrt (3 / p) + Real.sqrt (3 * u C / p)) := Finset.sum_le_sum hcost
    _ = ∑ C ∈ I, a C + I.card * Real.sqrt (3 / p) + ∑ C ∈ I, Real.sqrt (3 * u C / p) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ n + N * Real.sqrt (3 / p) + Real.sqrt (N * (6 * i * N / p)) := by
      gcongr
      exact le_trans hcs (Real.sqrt_le_sqrt hbig)

end ApproxCut
