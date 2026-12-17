import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import SsspFlow.PlanarMap

/-!
# Counting darts of a symmetric set across the levels of a potential

`M` is a rotation system and `B` a set of darts that contains the reverse of each of its darts, so
`B` is a set of edges. The darts carry lengths `g` that agree on the two darts of an edge, and `ψ`
is a potential on the darts that changes by at most the length along a dart,
`ψ (rev z) ≤ ψ z + g z`.

* `sum_erase_pair`: a sum over `B` is the sum over `B` without the edge of `z`, plus the two terms
  of `z` and `rev z`.
* `erase_pair_symm`, `card_erase_pair_lt`: `B` without an edge is a smaller set of edges.
* `two_mul_card_le`: for a level `θ`, count modulo two the darts `z` of `B` with `ψ z ≤ θ`. The
  number of levels of a finite set `T` with an odd count, taken twice, is at most the length of
  `B`. Each edge of `B` changes the parity of the count only at the levels between the potentials
  of its two darts, and these are at most as many as its length.
-/

set_option autoImplicit false

namespace SsspFlow

namespace RotSystem

variable {Z : Type*} [Fintype Z] [DecidableEq Z] (M : RotSystem Z)

/-- A sum over a set that contains `z` and `rev z` splits off the two terms of the edge of `z`. -/
theorem sum_erase_pair {A : Type*} [AddCommMonoid A] {B : Finset Z} {z : Z} (hz : z ∈ B)
    (hrz : M.rev z ∈ B) (F : Z → A) :
    ∑ x ∈ B, F x = F z + (F (M.rev z) + ∑ x ∈ (B.erase z).erase (M.rev z), F x) := by
  rw [Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨M.rev_ne z, hrz⟩), Finset.add_sum_erase _ _ hz]

/-- A set of edges without one edge is a set of edges. -/
theorem erase_pair_symm {B : Finset Z} (hB : ∀ x ∈ B, M.rev x ∈ B) (z : Z) :
    ∀ x ∈ (B.erase z).erase (M.rev z), M.rev x ∈ (B.erase z).erase (M.rev z) := by
  intro x hx
  simp only [Finset.mem_erase] at hx ⊢
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨fun h => h2 ?_, fun h => h1 ?_, hB x h3⟩
  · have h' := congrArg M.rev h
    rwa [M.rev_rev, M.rev_rev] at h'
  · rw [← h, M.rev_rev]

theorem card_erase_pair_lt {B : Finset Z} {z : Z} (hz : z ∈ B) :
    ((B.erase z).erase (M.rev z)).card < B.card :=
  (Finset.card_erase_le).trans_lt (Finset.card_erase_lt_of_mem hz)

/-- **Levels with an odd count.** Let the lengths `g` agree on the two darts of an edge, the
potential `ψ` satisfy `ψ (rev z) ≤ ψ z + g z`, and `B` be a set of edges. For a finite set `T` of
levels, twice the number of levels `θ` in `T` for which the number of darts `z` of `B` with
`ψ z ≤ θ` is odd is at most the length of `B`. -/
theorem two_mul_card_le (g ψ : Z → ℕ) (hg : ∀ z, g (M.rev z) = g z)
    (hψ : ∀ z, ψ (M.rev z) ≤ ψ z + g z) (T : Finset ℕ) (B : Finset Z)
    (hB : ∀ z ∈ B, M.rev z ∈ B) :
    2 * (T.filter fun θ => (∑ z ∈ B, if ψ z ≤ θ then (1 : ZMod 2) else 0) = 1).card ≤
      ∑ z ∈ B, g z := by
  suffices h : ∀ n, ∀ B : Finset Z, B.card = n → (∀ z ∈ B, M.rev z ∈ B) →
      2 * (T.filter fun θ => (∑ z ∈ B, if ψ z ≤ θ then (1 : ZMod 2) else 0) = 1).card ≤
        ∑ z ∈ B, g z from h _ B rfl hB
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B hn hB
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    rcases B.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · simp [h01]
    have hrz := hB z hz
    have ih' := ih _ (hn ▸ M.card_erase_pair_lt hz) _ rfl (M.erase_pair_symm hB z)
    have h1 : ψ (M.rev z) ≤ ψ z + g z := hψ z
    have h2 : ψ z ≤ ψ (M.rev z) + g z := by
      have h := hψ (M.rev z)
      rwa [M.rev_rev, hg] at h
    have hsub : (T.filter fun θ => (∑ x ∈ B, if ψ x ≤ θ then (1 : ZMod 2) else 0) = 1) ⊆
        (T.filter fun θ =>
          (∑ x ∈ (B.erase z).erase (M.rev z), if ψ x ≤ θ then (1 : ZMod 2) else 0) = 1) ∪
          Finset.Ico (min (ψ z) (ψ (M.rev z))) (max (ψ z) (ψ (M.rev z))) := by
      intro θ hθ
      rw [Finset.mem_filter,
        M.sum_erase_pair hz hrz fun x => if ψ x ≤ θ then (1 : ZMod 2) else 0] at hθ
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
      by_cases hin : min (ψ z) (ψ (M.rev z)) ≤ θ ∧ θ < max (ψ z) (ψ (M.rev z))
      · exact Or.inr hin
      · left
        refine ⟨hθ.1, ?_⟩
        have h := hθ.2
        have h0 : (if ψ z ≤ θ then (1 : ZMod 2) else 0) +
            (if ψ (M.rev z) ≤ θ then (1 : ZMod 2) else 0) = 0 := by
          split_ifs <;> first | rfl | (exfalso; omega)
        rw [← add_assoc, h0, zero_add] at h
        exact h
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Nat.card_Ico] at hc
    have hg2 := M.sum_erase_pair hz hrz g
    rw [hg] at hg2
    omega

end RotSystem

end SsspFlow
