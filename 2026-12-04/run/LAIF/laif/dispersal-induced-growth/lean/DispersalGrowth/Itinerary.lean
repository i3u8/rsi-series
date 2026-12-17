import Mathlib

/-!
# Dispersal-induced growth: the itinerary count behind the bound (a + b)/2

In the three-patch, three-season system, patch `k` is favourable (rate `a`) and isolated in season `k mod 3`, and the
other patches have rate `b ≤ a`. A lineage that sits at the favourable patch of a season cannot leave it during
that season, so in the next season it is at a patch with rate `b`. Over a cycle of `n` season steps, at most half
of the steps have rate `a`, so the total rate along any closed itinerary is at most `n (a + b)/2`.
-/

namespace DispersalGrowth

open Finset

/-- A set of positions on a cycle with no two cyclically consecutive elements has at most half of the
positions. -/
theorem card_le_half {n : ℕ} [NeZero n] (S : Finset (Fin n)) (h : ∀ q ∈ S, q + 1 ∉ S) :
    2 * S.card ≤ n := by
  have hdisj : Disjoint S (S.image (· + 1)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx'
    exact h q hq hx
  have hcard : (S.image (· + 1)).card = S.card :=
    Finset.card_image_of_injective _ (add_left_injective 1)
  have := Finset.card_le_univ (S ∪ S.image (· + 1))
  rw [Finset.card_union_of_disjoint hdisj, hcard] at this
  simp only [Fintype.card_fin] at this
  omega

/-- The total rate along a closed itinerary with no two consecutive favourable steps is at most
`n (a + b)/2`. -/
theorem cycle_sum_le {n : ℕ} [NeZero n] (fav : Fin n → Prop) [DecidablePred fav]
    (h : ∀ q, fav q → ¬ fav (q + 1)) (a b : ℝ) (hab : b ≤ a) :
    ∑ q, (if fav q then a else b) ≤ n * (a + b) / 2 := by
  set S := univ.filter fav
  have hS : 2 * S.card ≤ n := card_le_half S (by
    intro q hq hq1
    simp only [S, mem_filter, mem_univ, true_and] at hq hq1
    exact h q hq hq1)
  have hsum : ∑ q, (if fav q then a else b) = n * b + S.card * (a - b) := by
    have : ∀ q, (if fav q then a else b) = b + (if fav q then a - b else 0) := by
      intro q; split_ifs <;> ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  have h2 : (2 * S.card : ℝ) ≤ n := by exact_mod_cast hS
  nlinarith

/-- Season types on a cycle of `3 N` seasons: consecutive seasons have different types. -/
theorem type_succ_ne {N : ℕ} [NeZero (3 * N)] (q : Fin (3 * N)) : (q + 1).val % 3 ≠ q.val % 3 := by
  have hN : 0 < 3 * N := Nat.pos_of_ne_zero (NeZero.ne _)
  have hq := q.isLt
  rw [Fin.val_add]
  have h1 : (1 : Fin (3 * N)).val = 1 % (3 * N) := Fin.val_one' _
  rw [h1]
  rcases Nat.lt_or_ge 1 (3 * N) with h | h
  · rw [Nat.mod_eq_of_lt h, Nat.mod_mod_of_dvd _ (Dvd.intro N rfl)]
    omega
  · omega

/-- Corollary A of the folder in itinerary form: for an itinerary `p` over `3 N` seasons in which a lineage at
the favourable patch `q mod 3` of season `q` stays there for the season, the total rate is at most
`3 N (a + b)/2`. -/
theorem itinerary_bound {N : ℕ} [NeZero (3 * N)] (p : Fin (3 * N) → ℕ)
    (hstay : ∀ q, p q = q.val % 3 → p (q + 1) = p q) (a b : ℝ) (hab : b ≤ a) :
    ∑ q, (if p q = q.val % 3 then a else b) ≤ (3 * N : ℕ) * (a + b) / 2 := by
  apply cycle_sum_le (fun q => p q = q.val % 3) _ a b hab
  intro q hq hq1
  have := hstay q hq
  rw [this, hq] at hq1
  exact type_succ_ne q hq1.symm

/-- Non-vacuity: the alternating itinerary (favourable every other season) meets the hypotheses and attains the
bound with equality for `N = 2`. -/
example : ∃ p : Fin (3 * 2) → ℕ, (∀ q, p q = q.val % 3 → p (q + 1) = p q) ∧
    ∑ q, (if p q = q.val % 3 then (1 : ℝ) else 0) = 3 := by
  refine ⟨![0, 0, 2, 2, 1, 1], ?_, ?_⟩
  · decide
  · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h : (univ.filter fun x : Fin (3 * 2) => (![0, 0, 2, 2, 1, 1] : Fin (3 * 2) → ℕ) x = x.val % 3).card = 3 := by
      decide
    exact_mod_cast h

end DispersalGrowth
