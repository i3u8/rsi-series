import Mathlib

/-!
# Steps of the bounds for optimizing circuits with logarithmically many parameters

* `grid_spacing`, `grid_error`: with `c = ⌈6πM‖O‖Λ/(b - a)⌉`, the spacing `δ = 2π/c` is at most
  `(b - a)/(3M‖O‖Λ)`, and the slope bound gives error `‖O‖ M Λ δ/2 ≤ (b - a)/6` (Theorem 1).
* `Bad`, `no_clique_bad`: if a graph on `n` vertices has no `k`-clique, every tuple
  `(u_1, …, u_k)` of outcomes in `ℕ` has a bad pair (equal, outside `{0, …, n - 1}`, or not
  adjacent), so the observable is at least `1/C(k, 2)` on every outcome (Theorem 2).
* `clique_good`: on the tuple of a `k`-clique no pair is bad, so the observable vanishes there.
* `params_le_log`, `gap_bound`: `2^k ≤ N` gives `k ≤ log₂ N` and `C(k, 2) ≤ (log₂ N)²/2`.
-/

open Real Finset

namespace PqcLog

/-- Theorem 1: `δ = 2π/⌈6πM‖O‖Λ/(b - a)⌉ ≤ (b - a)/(3M‖O‖Λ)`. -/
theorem grid_spacing {M O L g : ℝ} (hM : 0 < M) (hO : 0 < O) (hL : 0 < L) (hg : 0 < g) :
    2 * π / ⌈6 * π * M * O * L / g⌉₊ ≤ g / (3 * M * O * L) := by
  have hx : 0 < 6 * π * M * O * L / g := by have := pi_pos; positivity
  have hc : 6 * π * M * O * L / g ≤ ⌈6 * π * M * O * L / g⌉₊ := Nat.le_ceil _
  have hc0 : (0 : ℝ) < ⌈6 * π * M * O * L / g⌉₊ := lt_of_lt_of_le hx hc
  rw [div_le_div_iff₀ hc0 (by positivity)]
  rw [div_le_iff₀ hg] at hc
  have := pi_pos
  nlinarith

/-- Theorem 1: the grid error `‖O‖ M Λ δ/2 ≤ (b - a)/6` for `δ ≤ (b - a)/(3M‖O‖Λ)`. -/
theorem grid_error {M O L g δ : ℝ} (hM : 0 < M) (hO : 0 < O) (hL : 0 < L)
    (hδ : δ ≤ g / (3 * M * O * L)) : O * M * L * δ / 2 ≤ g / 6 := by
  have hp : 0 < 3 * M * O * L := by positivity
  rw [le_div_iff₀ hp] at hδ
  nlinarith

/-- A pair of outcomes is bad if the values are equal, one lies outside the vertex set, or they
are not adjacent. -/
def Bad {n : ℕ} (G : SimpleGraph (Fin n)) (a b : ℕ) : Prop :=
  a = b ∨ ¬ ∃ (ha : a < n) (hb : b < n), G.Adj ⟨a, ha⟩ ⟨b, hb⟩

/-- Theorem 2: without a `k`-clique, every tuple of `k ≥ 2` outcomes has a bad pair. -/
theorem no_clique_bad {n k : ℕ} (G : SimpleGraph (Fin n)) (hk : 2 ≤ k)
    (hG : ∀ s : Finset (Fin n), ¬ G.IsNClique k s) (u : Fin k → ℕ) :
    ∃ i j : Fin k, i ≠ j ∧ Bad G (u i) (u j) := by
  by_contra h
  push Not at h
  have good : ∀ i j : Fin k, i ≠ j → u i ≠ u j ∧ ∃ (ha : u i < n) (hb : u j < n),
      G.Adj ⟨u i, ha⟩ ⟨u j, hb⟩ := by
    intro i j hij
    have := h i j hij
    unfold Bad at this
    push Not at this
    exact this
  have other : ∀ i : Fin k, ∃ j : Fin k, j ≠ i := by
    intro i
    by_cases hi : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun e => by rw [Fin.ext_iff] at e; simp at e; omega⟩
    · exact ⟨⟨0, by omega⟩, fun e => by rw [Fin.ext_iff] at e; simp at e; omega⟩
  have hlt : ∀ i, u i < n := by
    intro i
    obtain ⟨j, hj⟩ := other i
    obtain ⟨_, ha, _, _⟩ := good i j hj.symm
    exact ha
  let v : Fin k → Fin n := fun i => ⟨u i, hlt i⟩
  have hv : Function.Injective v := by
    intro i j e
    by_contra hij
    exact (good i j hij).1 (by simpa [v, Fin.ext_iff] using e)
  apply hG (Finset.univ.map ⟨v, hv⟩)
  refine ⟨?_, by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]⟩
  intro a ha b hb hab
  simp only [Finset.coe_map, Finset.coe_univ, Set.image_univ, Set.mem_range,
    Function.Embedding.coeFn_mk] at ha hb
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  have hij : i ≠ j := fun e => hab (by rw [e])
  obtain ⟨_, ha', hb', hadj⟩ := good i j hij
  exact hadj

/-- Theorem 2: on the tuple of a `k`-clique no pair is bad. -/
theorem clique_good {n k : ℕ} (G : SimpleGraph (Fin n)) (v : Fin k → Fin n)
    (hv : ∀ i j, i ≠ j → G.Adj (v i) (v j)) (i j : Fin k) (hij : i ≠ j) :
    ¬ Bad G (v i : ℕ) (v j) := by
  unfold Bad
  push Not
  refine ⟨fun e => G.ne_of_adj (hv i j hij) (Fin.ext e), (v i).2, (v j).2, ?_⟩
  exact hv i j hij

/-- Padding: `2^k ≤ N` gives `k ≤ log₂ N`, so `M = k ≤ log₂ N`. -/
theorem params_le_log {k N : ℕ} (h : 2 ^ k ≤ N) : k ≤ Nat.log 2 N :=
  Nat.le_log_of_pow_le (by norm_num) h

/-- Padding: `C(k, 2) ≤ (log₂ N)²/2`, so the gap `1/C(k, 2)` is at least `2/(log₂ N)²`. -/
theorem gap_bound {k N : ℕ} (h : 2 ^ k ≤ N) : (k.choose 2 : ℝ) ≤ (Nat.log 2 N : ℝ) ^ 2 / 2 := by
  have h1 : (k.choose 2 : ℝ) ≤ (k : ℝ) ^ 2 / (Nat.factorial 2 : ℝ) := Nat.choose_le_pow_div 2 k
  have h2 : (k : ℝ) ≤ Nat.log 2 N := by exact_mod_cast params_le_log h
  have h3 : (k : ℝ) ^ 2 ≤ (Nat.log 2 N : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg k) h2 2
  simp only [Nat.factorial, Nat.succ_eq_add_one] at h1
  norm_num at h1
  linarith

/-! ## Non-vacuity -/

/-- `no_clique_bad` applies: the graph without edges on two vertices has no `2`-clique. -/
theorem empty_no_clique : ∀ s : Finset (Fin 2), ¬ (⊥ : SimpleGraph (Fin 2)).IsNClique 2 s := by
  intro s hs
  have hc := hs.card_eq
  have : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hc)
  subst this
  have := hs.isClique (Finset.mem_coe.2 (Finset.mem_univ (0 : Fin 2)))
    (Finset.mem_coe.2 (Finset.mem_univ (1 : Fin 2))) (by decide)
  simp at this

/-- `clique_good` applies: on the complete graph on two vertices the tuple `(0, 1)` has no bad
pair, so `no_clique_bad` really uses the absence of a clique. -/
theorem complete_good : ¬ Bad (⊤ : SimpleGraph (Fin 2)) ((0 : Fin 2) : ℕ) ((1 : Fin 2) : ℕ) :=
  clique_good ⊤ id (fun i j hij => by simpa using hij) 0 1 (by decide)

end PqcLog
