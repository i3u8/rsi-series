import Mathlib

/-!
# The counting step of Theorem 1

A matrix `M` with `N` rows and `p` entries of `L` bits each is encoded by advice from a finite set `Adv` (the
states of the public part) and, for each row `i`, a string of `K` bits (the messages across the moving cut). If row
`i` can be decoded from the advice and the `i`-th string, then `N p L ≤ log |Adv| + N K`.

* `BitStr S`: bit strings of length at most `S`; `card_bitStr`: there are `2 ^ (S + 1) - 1` of them.
* `count_bound`: the counting inequality for an arbitrary finite advice set.
* `count_bound_states`: the advice is one state of at most `S` bits for each of `Q` nodes, which gives
  `N p L ≤ (S + 1) Q + N K` (inequality (★) with `K = T h (B + 2)`).
* `count_bound_nonvacuous`: the hypotheses hold for an encoding that attains the inequality with equality.
-/

namespace BdspSpace

/-- Bit strings of length at most `S`, as a dependent pair of a length and a vector of that length. -/
abbrev BitStr (S : ℕ) := Σ k : Fin (S + 1), List.Vector Bool k

theorem card_bitStr (S : ℕ) : Fintype.card (BitStr S) = 2 ^ (S + 1) - 1 := by
  rw [Fintype.card_sigma]
  simp only [card_vector, Fintype.card_bool]
  rw [Fin.sum_univ_eq_sum_range (fun k => 2 ^ k) (S + 1), Nat.geomSum_eq le_rfl]
  simp

theorem card_bitStr_lt (S : ℕ) : Fintype.card (BitStr S) < 2 ^ (S + 1) := by
  rw [card_bitStr]; exact Nat.sub_lt (by positivity) one_pos

/-- The counting inequality: an advice set of size at most `2 ^ A` and `N` decodable strings of `K` bits carry
the `N p L` bits of the matrix only if `N p L ≤ A + N K`. -/
theorem count_bound {Adv : Type*} [Fintype Adv] (N p L K A : ℕ) (hAdv : Fintype.card Adv ≤ 2 ^ A)
    (a : (Fin N → Fin p → Fin (2 ^ L)) → Adv)
    (τ : Fin N → (Fin N → Fin p → Fin (2 ^ L)) → (Fin K → Bool))
    (dec : Fin N → Adv → (Fin K → Bool) → (Fin p → Fin (2 ^ L)))
    (hdec : ∀ M i, dec i (a M) (τ i M) = M i) :
    N * p * L ≤ A + N * K := by
  have hinj : Function.Injective (fun M => (a M, fun i => τ i M)) := by
    intro M M' h
    simp only [Prod.mk.injEq] at h
    funext i
    rw [← hdec M i, ← hdec M' i, h.1, congrFun h.2 i]
  have hc := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_pi, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hc
  have lhs : ((2 ^ L) ^ p) ^ N = 2 ^ (N * p * L) := by
    rw [← pow_mul, ← pow_mul]; ring_nf
  have rhs : ((2 : ℕ) ^ K) ^ N = 2 ^ (N * K) := by rw [← pow_mul, mul_comm]
  rw [lhs, rhs] at hc
  have : 2 ^ (N * p * L) ≤ 2 ^ (A + N * K) := by
    rw [pow_add]; exact hc.trans (Nat.mul_le_mul_right _ hAdv)
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this

/-- Inequality (★): the advice is the state of each of `Q` nodes, each a bit string of length at most `S`. -/
theorem count_bound_states (N p L K Q S : ℕ)
    (a : (Fin N → Fin p → Fin (2 ^ L)) → (Fin Q → BitStr S))
    (τ : Fin N → (Fin N → Fin p → Fin (2 ^ L)) → (Fin K → Bool))
    (dec : Fin N → (Fin Q → BitStr S) → (Fin K → Bool) → (Fin p → Fin (2 ^ L)))
    (hdec : ∀ M i, dec i (a M) (τ i M) = M i) :
    N * p * L ≤ (S + 1) * Q + N * K := by
  refine count_bound N p L K _ ?_ a τ dec hdec
  rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
  exact Nat.pow_le_pow_left (card_bitStr_lt S).le Q

/-- The hypotheses of `count_bound` can hold and the bound is attained: the advice is the whole matrix
(`A = N p L`, `K = 0`). -/
theorem count_bound_nonvacuous (N p L : ℕ) :
    ∃ (a : (Fin N → Fin p → Fin (2 ^ L)) → (Fin N → Fin p → Fin (2 ^ L)))
      (τ : Fin N → (Fin N → Fin p → Fin (2 ^ L)) → (Fin 0 → Bool))
      (dec : Fin N → (Fin N → Fin p → Fin (2 ^ L)) → (Fin 0 → Bool) → (Fin p → Fin (2 ^ L))),
      Fintype.card (Fin N → Fin p → Fin (2 ^ L)) ≤ 2 ^ (N * p * L) ∧
      (∀ M i, dec i (a M) (τ i M) = M i) ∧ N * p * L = N * p * L + N * 0 := by
  refine ⟨id, fun _ _ => Fin.elim0, fun i M _ => M i, ?_, fun _ _ => rfl, by simp⟩
  simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  rw [← pow_mul, ← pow_mul]; apply le_of_eq; ring_nf

/-- The conclusion has content: without advice and without messages no nonempty matrix can be decoded. -/
theorem no_decoder_without_information (N p L : ℕ) (hN : 0 < N) (hp : 0 < p) (hL : 0 < L)
    (a : (Fin N → Fin p → Fin (2 ^ L)) → Unit)
    (τ : Fin N → (Fin N → Fin p → Fin (2 ^ L)) → (Fin 0 → Bool))
    (dec : Fin N → Unit → (Fin 0 → Bool) → (Fin p → Fin (2 ^ L))) :
    ¬ ∀ M i, dec i (a M) (τ i M) = M i := by
  intro h
  have := count_bound N p L 0 0 (by simp) a τ dec h
  have h0 : 0 < N * p * L := by positivity
  omega
