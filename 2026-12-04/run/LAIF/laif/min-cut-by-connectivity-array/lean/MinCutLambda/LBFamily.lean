import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Cut values of the switch core of the lower-bound family

The core has four cliques `A, B, C, D` (blocks `0, 1, 2, 3`) of size `q`. For `x : Fin q → Fin q → Bool`
and each pair `(i, j)` it has the edges `a_i b_j` and `c_i d_j` if `x i j`, and `a_i d_j` and `c_i b_j`
otherwise. A shore that keeps every block whole is a map `S : Fin 4 → Bool`, and `cutVal x S` counts the
ordered pairs `(u, v)` with `u` in the shore, `v` outside it and `u v` adjacent, so every crossing edge once.

* `cut_AD`: the shore `A ∪ D` has `2 |x|` crossing edges, where `|x|` is the number of ones of `x`.
* `cut_AB`: the shore `A ∪ B` has `2 (q² − |x|)`.
* `cut_AC`: the shore `A ∪ C` has `2 q²`.
* `cut_A`: the shore `A` alone has `q²`.
* `deg_A`: every vertex of `A` has `2 q − 1` neighbours in the core, whatever `x` is.
* `adj_symm`: the adjacency is symmetric, so `cutVal` counts edges.
-/

namespace MinCutLambda

variable {q : ℕ}

/-- Adjacency between blocks `a ≠ b` of the switch core. -/
def sw (x : Fin q → Fin q → Bool) : Fin 4 → Fin 4 → Fin q → Fin q → Bool
  | 0, 1, i, j => x i j
  | 1, 0, i, j => x j i
  | 2, 3, i, j => x i j
  | 3, 2, i, j => x j i
  | 0, 3, i, j => !x i j
  | 3, 0, i, j => !x j i
  | 2, 1, i, j => !x i j
  | 1, 2, i, j => !x j i
  | _, _, _, _ => false

/-- Adjacency of the switch core: cliques inside blocks, switch edges between blocks. -/
def adj (x : Fin q → Fin q → Bool) (u v : Fin 4 × Fin q) : Bool :=
  if u.1 = v.1 then decide (u.2 ≠ v.2) else sw x u.1 v.1 u.2 v.2

/-- Number of edges across a block shore `S`. -/
def cutVal (x : Fin q → Fin q → Bool) (S : Fin 4 → Bool) : ℕ :=
  ∑ u : Fin 4 × Fin q, ∑ v : Fin 4 × Fin q, if S u.1 = true ∧ S v.1 = false ∧ adj x u v = true then 1 else 0

/-- Number of ones of `x`. -/
def weight (x : Fin q → Fin q → Bool) : ℕ := ∑ i, ∑ j, if x i j = true then 1 else 0

theorem weight_swap (x : Fin q → Fin q → Bool) :
    (∑ i, ∑ j, if x j i = true then 1 else 0) = weight x := by
  unfold weight; exact Finset.sum_comm

theorem weight_add_not (x : Fin q → Fin q → Bool) :
    (∑ i, ∑ j, if x i j = false then 1 else 0) + weight x = q ^ 2 := by
  unfold weight
  rw [← Finset.sum_add_distrib]
  calc (∑ i, ((∑ j, if x i j = false then 1 else 0) + ∑ j, if x i j = true then 1 else 0))
      = ∑ _i : Fin q, ∑ _j : Fin q, (1 : ℕ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by cases x i j <;> rfl
    _ = q ^ 2 := by simp [sq]

theorem weight_not (x : Fin q → Fin q → Bool) :
    (∑ i, ∑ j, if x i j = false then 1 else 0) = q ^ 2 - weight x := by
  have := weight_add_not x; omega

theorem cutVal_expand (x : Fin q → Fin q → Bool) (S : Fin 4 → Bool) :
    cutVal x S = ∑ a : Fin 4, ∑ b : Fin 4, ∑ i : Fin q, ∑ j : Fin q,
      if S a = true ∧ S b = false ∧ adj x (a, i) (b, j) = true then (1 : ℕ) else 0 := by
  unfold cutVal
  simp_rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

theorem cut_AD (x : Fin q → Fin q → Bool) :
    cutVal x ![true, false, false, true] = 2 * weight x := by
  rw [cutVal_expand]
  have h1 : weight x = ∑ i : Fin q, (Finset.univ.filter (fun j => x i j = true)).card := by simp [weight]
  have h2 : weight x = ∑ i : Fin q, (Finset.univ.filter (fun j => x j i = true)).card := by
    rw [← weight_swap]; simp
  simp [Fin.sum_univ_four, adj, sw]
  omega

theorem cut_AB (x : Fin q → Fin q → Bool) :
    cutVal x ![true, true, false, false] = 2 * (q ^ 2 - weight x) := by
  rw [cutVal_expand]
  have h1 := weight_not x
  have h2 : (∑ i : Fin q, ∑ j : Fin q, if x j i = false then 1 else 0) = q ^ 2 - weight x := by
    rw [← weight_not x]; exact Finset.sum_comm
  simp only [Finset.sum_boole, Nat.cast_id] at h1 h2
  simp [Fin.sum_univ_four, adj, sw]
  omega

theorem cut_AC (x : Fin q → Fin q → Bool) :
    cutVal x ![true, false, true, false] = 2 * q ^ 2 := by
  rw [cutVal_expand]
  have h1 : weight x = ∑ i : Fin q, (Finset.univ.filter (fun j => x i j = true)).card := by simp [weight]
  have h3 := weight_add_not x
  simp only [Finset.sum_boole, Nat.cast_id] at h3
  simp [Fin.sum_univ_four, adj, sw]
  omega

theorem cut_A (x : Fin q → Fin q → Bool) :
    cutVal x ![true, false, false, false] = q ^ 2 := by
  rw [cutVal_expand]
  have h1 : weight x = ∑ i : Fin q, (Finset.univ.filter (fun j => x i j = true)).card := by simp [weight]
  have h3 := weight_add_not x
  simp only [Finset.sum_boole, Nat.cast_id] at h3
  simp [Fin.sum_univ_four, adj, sw]
  omega

/-- Degree of a vertex in the switch core. -/
def deg (x : Fin q → Fin q → Bool) (u : Fin 4 × Fin q) : ℕ := ∑ v, if adj x u v = true then 1 else 0

theorem adj_symm (x : Fin q → Fin q → Bool) (u v : Fin 4 × Fin q) : adj x u v = adj x v u := by
  obtain ⟨a, i⟩ := u; obtain ⟨b, j⟩ := v
  fin_cases a <;> fin_cases b <;> simp [adj, sw, eq_comm]

theorem deg_A (x : Fin q → Fin q → Bool) (i : Fin q) : deg x (0, i) = 2 * q - 1 := by
  unfold deg
  rw [Fintype.sum_prod_type]
  have hq : 0 < q := Fin.pos i
  have hc : (Finset.univ.filter (fun j : Fin q => ¬ i = j)).card = q - 1 := by
    simp [Finset.filter_ne, Finset.card_erase_of_mem]
  have hs := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun j : Fin q => x i j = true)
  simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at hs
  simp [Fin.sum_univ_four, adj, sw]
  omega

end MinCutLambda
