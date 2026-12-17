import Mathlib.Tactic.LinearCombination
import SsspFlow.CutCount
import SsspFlow.CutUpper

/-!
# Cut duality, lower direction: some pair of copies is joined by a walk of at most the cut

`H` is the network, `C` a shortest cut path of its dual map with end corners `cs` at `s` and `ct`
at `t`, and `S` a vertex set of the network with `s ∈ S` and `t ∉ S`. Colour a corner `(d, true)`
of the doubled dual map by the side of the tail of `d`, and a digon corner `(d, false)` by whether
an end of `d` lies in `S`. The colour is constant on the faces of the doubled map. The darts of the
cut whose colour differs from that of their reverse are the two copies of the darts of the cut of
`S`, and a vertex of the cut has an odd number of them exactly when it is a copy `p_i^σ` at which
the two corners `k 0 i` and `k 1 i` have different colours. Along the path the number of these
indices is odd.

A walk then starts at a copy `p_x^0` of odd degree and uses each edge of the set once. When it
returns to a copy `p_y^0`, the part of the path between `p_x` and `p_y` is charged to the walk,
which is at least as long since the path is shortest, and the walk starts again. When it reaches a
copy `p_y^1`, the remaining edges pay for the part of the path between `p_x` and `p_y`, by the
count over the levels of the distance from `p_0` (`RotSystem.two_mul_card_le`). No planarity is
used.

* `CutPath.exists_copyList`: each copy of the path is a walk of darts of the cut of the length of
  the path.
* `CutPath.depth`: the distance from `p_0` in the map, read on the darts of the cut. It is the
  position on the copies of a shortest path, and changes by at most the length along a dart.
* `CutPath.exists_walk_le_aux`: the walk argument, for a set of edges of the cut with given
  parities at the copies.
* `sum_boundary`, `sum_boundary_eq`, `sum_sideChi`: the length, the parities and the odd count for
  the set of edges of a vertex set `S`.
* `exists_walk_le_cut`: for every `st`-set `S` there are an index `q` and a walk of the cut from
  `p_q^0` to `p_q^1` of length at most the cut of `S`.
* `exists_lamD_le`: hence some `λ_t` is at most the minimum `st`-cut.
-/

set_option autoImplicit false

namespace SsspFlow

open FourColor
open scoped ENNReal

noncomputable section

namespace RotSystem

namespace CutPath

variable {D : Type*} [Fintype D] [DecidableEq D] {R : RotSystem D} (C : R.CutPath) (g : D → ℕ)

theorem pos_mono : Monotone (C.pos g) :=
  monotone_nat_of_le_succ fun t => by
    show C.pos g t ≤ C.pos g t + _
    exact Nat.le_add_right _ _

/-- The darts of the path between `p_lo` and `p_hi` have the length `pos hi - pos lo`. -/
theorem sum_Ico_pos {lo hi : ℕ} (h : lo ≤ hi) (hm : hi ≤ C.m) :
    ∑ j ∈ Finset.Ico lo hi, g (C.e j) + C.pos g lo = C.pos g hi := by
  induction hi, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, C.pos_succ g (show n < C.m by omega), ← ih (by omega)]
    omega

/-- A sum over the levels between two positions splits into the sums over the levels of the darts
of the path between them. -/
theorem sum_Ico_levels (F : ℕ → ℕ) {lo hi : ℕ} (h : lo ≤ hi) :
    ∑ θ ∈ Finset.Ico (C.pos g lo) (C.pos g hi), F θ =
      ∑ j ∈ Finset.Ico lo hi, ∑ θ ∈ Finset.Ico (C.pos g j) (C.pos g (j + 1)), F θ := by
  induction hi, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, ← ih,
      Finset.sum_Ico_consecutive F (C.pos_mono g hn) (C.pos_mono g (Nat.le_succ n))]

/-- The copy `σ` of the path from `p_u` to `p_v` as a walk of darts of the cut, of the length of
the path. -/
theorem exists_copyList (σ : Fin 2) {u v : ℕ} (huv : u ≤ v) (hv : v ≤ C.m) :
    ∃ p : List (D × Bool), C.cut.IsWalk (C.cut.tail (C.k σ u)) p (C.cut.tail (C.k σ v)) ∧
      (p.map (g ∘ Prod.fst)).sum + C.pos g u = C.pos g v := by
  induction v, huv using Nat.le_induction with
  | base => exact ⟨[], rfl, by simp⟩
  | succ n hn ih =>
    obtain ⟨p, hp, hs⟩ := ih (by omega)
    obtain ⟨x, hx1, hxt, hxh⟩ := C.exists_copyDart σ (show n < C.m by omega)
    refine ⟨p ++ [x], hp.append ⟨hxt, hxh⟩, ?_⟩
    rw [List.map_append, List.sum_append, C.pos_succ g (show n < C.m by omega), ← hs]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Function.comp_apply, hx1]
    omega

/-- The copy `σ` of the path from `p_v` back to `p_u`. -/
theorem exists_copyList_rev (hg : ∀ x, g (R.rev x) = g x) (σ : Fin 2) {u v : ℕ} (huv : u ≤ v)
    (hv : v ≤ C.m) :
    ∃ p : List (D × Bool), C.cut.IsWalk (C.cut.tail (C.k σ v)) p (C.cut.tail (C.k σ u)) ∧
      (p.map (g ∘ Prod.fst)).sum + C.pos g u = C.pos g v := by
  obtain ⟨p, hp, hs⟩ := C.exists_copyList g σ huv hv
  refine ⟨C.cut.reverseCycle p, hp.reverse, ?_⟩
  rw [← hs]
  congr 1
  simp only [reverseCycle, List.map_reverse, List.sum_reverse, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun z _ => ?_)
  exact hg z.1

/-- The distance from `p_0` in `R` to the vertex of a dart of the cut. -/
def depth (z : D × Bool) : ℕ :=
  sInf {n | ∃ q, R.IsWalk (C.v 0) q (R.tail z.1) ∧ (q.map g).sum = n}

theorem depth_congr {z z' : D × Bool} (h : C.cut.tail z = C.cut.tail z') :
    C.depth g z = C.depth g z' := by
  unfold depth
  rw [C.tail_fst_of_cut h]

/-- On the copies of a shortest path the distance from `p_0` is the position. -/
theorem depth_k (hP : ∀ q, R.IsWalk (C.v 0) q (C.v C.m) → C.pos g C.m ≤ (q.map g).sum)
    {σ : Fin 2} {i : ℕ} (hi : i ≤ C.m) : C.depth g (C.k σ i) = C.pos g i := by
  unfold depth
  rw [C.tail_k hi]
  have h1 := C.isWalk_seg (a := 0) (n := i) (by omega)
  have e1 := C.pos_seg g (a := 0) (n := i) (by omega)
  rw [Nat.zero_add] at h1 e1
  have h0 : C.pos g 0 = 0 := rfl
  have hex : ∃ q, R.IsWalk (C.v 0) q (C.v i) ∧ (q.map g).sum = C.pos g i := ⟨_, h1, by omega⟩
  have hmemS : C.pos g i ∈ {n | ∃ q, R.IsWalk (C.v 0) q (C.v i) ∧ (q.map g).sum = n} := hex
  refine le_antisymm (Nat.sInf_le hmemS) (le_csInf (Set.nonempty_of_mem hmemS) ?_)
  rintro n ⟨q, hq, rfl⟩
  have := C.le_of_isWalk g hP (Nat.zero_le i) hi hq
  omega

/-- The distance from `p_0` grows by at most the length along a dart. -/
theorem depth_rev_le (z : D × Bool) : C.depth g (C.cut.rev z) ≤ C.depth g z + g z.1 := by
  obtain ⟨d, b⟩ := z
  show sInf {n | ∃ q, R.IsWalk (C.v 0) q (R.tail (R.rev d)) ∧ (q.map g).sum = n} ≤
    sInf {n | ∃ q, R.IsWalk (C.v 0) q (R.tail d) ∧ (q.map g).sum = n} + g d
  by_cases hne : {n | ∃ q, R.IsWalk (C.v 0) q (R.tail (R.rev d)) ∧ (q.map g).sum = n}.Nonempty
  · obtain ⟨_, q, hq, rfl⟩ := hne
    have hq' : R.IsWalk (C.v 0) (q ++ [R.rev d]) (R.tail d) := hq.append ⟨rfl, R.head_rev d⟩
    obtain ⟨q0, hq0, hs⟩ := Nat.sInf_mem
      (s := {n | ∃ q, R.IsWalk (C.v 0) q (R.tail d) ∧ (q.map g).sum = n}) ⟨_, _, hq', rfl⟩
    have hm2 : ((q0 ++ [d]).map g).sum ∈
        {n | ∃ q, R.IsWalk (C.v 0) q (R.tail (R.rev d)) ∧ (q.map g).sum = n} :=
      ⟨q0 ++ [d], hq0.append ⟨rfl, rfl⟩, rfl⟩
    refine (Nat.sInf_le hm2).trans ?_
    rw [← hs]
    simp
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Nat.sInf_empty]
    exact Nat.zero_le _

/-- Along a walk of the cut the distance from `p_0` changes by at most the length of the walk. -/
theorem depth_walk (hg : ∀ x, g (R.rev x) = g x) {W : List (D × Bool)} {a b : D × Bool}
    (h : C.cut.IsWalk (C.cut.tail a) W (C.cut.tail b)) :
    C.depth g b ≤ C.depth g a + (W.map (g ∘ Prod.fst)).sum ∧
      C.depth g a ≤ C.depth g b + (W.map (g ∘ Prod.fst)).sum := by
  induction W generalizing a with
  | nil =>
    have h' : C.cut.tail a = C.cut.tail b := h
    rw [C.depth_congr g h']
    simp
  | cons z W ih =>
    obtain ⟨h1, h2⟩ := h
    obtain ⟨i1, i2⟩ := ih (a := C.cut.rev z) h2
    have e := C.depth_congr g h1
    have l1 := C.depth_rev_le g z
    have l2 := C.depth_rev_le g (C.cut.rev z)
    rw [C.cut.rev_rev] at l2
    have e2 : g (C.cut.rev z).1 = g z.1 := hg z.1
    simp only [List.map_cons, List.sum_cons, Function.comp_apply]
    omega

open Classical in
/-- The indicator of the vertex of the dart `a` in the cut, modulo two. -/
def atVertex (a z : D × Bool) : ZMod 2 := if C.cut.tail z = C.cut.tail a then 1 else 0

theorem atVertex_rot (a z : D × Bool) : C.atVertex a (C.cut.rot z) = C.atVertex a z := by
  unfold atVertex
  rw [C.cut.tail_rot]

/-- **The walk argument.** Let `P` be shortest and `B` a set of edges of the cut. Let a walk `W0`
lead from the copy `p_x^0` to the vertex of `c`, and let the number of darts of `B` at each vertex,
with one more at the two ends of `W0`, be odd exactly at the copies `p_i^0` with `ω0 i = 1` and
`p_i^1` with `ω1 i = 1`; this is stated for all sums over `B` of functions `q` that are constant on
the vertices. Let the number of these copies of index at most `j`, plus `δ j`, be even for every
`j < m`, and the number of the `p_i^0` among them be odd. Then some pair of copies `p_t^0`, `p_t^1`
is joined by a walk whose length, taken twice, is at most the length of `B`, plus twice the length
of the darts `e j` of the path with `δ j = 1`, plus twice the length of `W0`. -/
theorem exists_walk_le_aux (hg : ∀ x, g (R.rev x) = g x)
    (hP : ∀ q, R.IsWalk (C.v 0) q (C.v C.m) → C.pos g C.m ≤ (q.map g).sum) :
    ∀ (n : ℕ) (B : Finset (D × Bool)) (ω0 ω1 δ : ℕ → ZMod 2) (x : ℕ) (c : D × Bool)
      (W0 : List (D × Bool)), B.card = n → (∀ z ∈ B, C.cut.rev z ∈ B) → x ≤ C.m →
      C.cut.IsWalk (C.cut.tail (C.k 0 x)) W0 (C.cut.tail c) →
      (∀ q : D × Bool → ZMod 2, (∀ z, q (C.cut.rot z) = q z) →
        ∑ z ∈ B, q z + q c + q (C.k 0 x) =
          ∑ i ∈ Finset.range (C.m + 1), (q (C.k 0 i) * ω0 i + q (C.k 1 i) * ω1 i)) →
      (∀ j, j < C.m → ∑ i ∈ Finset.range (j + 1), (ω0 i + ω1 i) + δ j = 0) →
      ∑ i ∈ Finset.range (C.m + 1), ω0 i = 1 →
      ∃ t, t ≤ C.m ∧ ∃ W : List (D × Bool),
        C.cut.IsWalk (C.cut.tail (C.k 0 t)) W (C.cut.tail (C.k 1 t)) ∧
        2 * (W.map (g ∘ Prod.fst)).sum ≤ ∑ z ∈ B, g z.1 +
          2 * (∑ j ∈ Finset.range C.m, if δ j = 1 then g (C.e j) else 0) +
          2 * (W0.map (g ∘ Prod.fst)).sum := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B ω0 ω1 δ x c W0 hn hB hx hW0 hyp hn0 hodd
  have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
  have hkey : ∀ {σ τ : Fin 2} {i y : ℕ}, i ≤ C.m → y ≤ C.m →
      (C.cut.tail (C.k σ i) = C.cut.tail (C.k τ y) ↔ σ = τ ∧ i = y) := fun hi hy =>
    ⟨fun h => (C.k_eq_iff hi hy).1 (C.cut_tail_inj (C.k_mem hi) (C.k_mem hy) h),
      fun h => by rw [h.1, h.2]⟩
  have hmem : ∀ {N i : ℕ}, i ∈ Finset.range (N + 1) → i ≤ N := fun hi =>
    Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have b1 : ∀ N y : ℕ, ∑ i ∈ Finset.range (N + 1), (if i = y then (1 : ZMod 2) else 0) =
      if y ≤ N then 1 else 0 := by
    intro N y
    rw [Finset.sum_ite_eq' (Finset.range (N + 1)) y fun _ => (1 : ZMod 2)]
    simp
  -- one step along a dart `z` of `B` at the current vertex
  have step : ∀ (ω0' δ' : ℕ → ZMod 2) (x' : ℕ) (W' : List (D × Bool)) (z : D × Bool), z ∈ B →
      x' ≤ C.m → C.cut.IsWalk (C.cut.tail (C.k 0 x')) W' (C.cut.tail z) →
      (∀ q : D × Bool → ZMod 2, (∀ z, q (C.cut.rot z) = q z) →
        ∑ y ∈ B, q y + q z + q (C.k 0 x') =
          ∑ i ∈ Finset.range (C.m + 1), (q (C.k 0 i) * ω0' i + q (C.k 1 i) * ω1 i)) →
      (∀ j, j < C.m → ∑ i ∈ Finset.range (j + 1), (ω0' i + ω1 i) + δ' j = 0) →
      ∑ i ∈ Finset.range (C.m + 1), ω0' i = 1 →
      ∃ t, t ≤ C.m ∧ ∃ W : List (D × Bool),
        C.cut.IsWalk (C.cut.tail (C.k 0 t)) W (C.cut.tail (C.k 1 t)) ∧
        2 * (W.map (g ∘ Prod.fst)).sum ≤ ∑ y ∈ B, g y.1 +
          2 * (∑ j ∈ Finset.range C.m, if δ' j = 1 then g (C.e j) else 0) +
          2 * (W'.map (g ∘ Prod.fst)).sum := by
    intro ω0' δ' x' W' z hz hx' hW' hyp' hn0' hodd'
    have hrz := hB z hz
    have hlt : ((B.erase z).erase (C.cut.rev z)).card < n := by
      rw [← hn]
      exact C.cut.card_erase_pair_lt hz
    obtain ⟨t, ht, W, hW, hle⟩ := ih _ hlt _ ω0' ω1 δ' x' (C.cut.rev z) (W' ++ [z]) rfl
      (C.cut.erase_pair_symm hB z) hx' (hW'.append ⟨rfl, rfl⟩)
      (fun q hq => by
        have e := C.cut.sum_erase_pair hz hrz q
        have h := hyp' q hq
        linear_combination h - e - h2 (q z)) hn0' hodd'
    refine ⟨t, ht, W, hW, ?_⟩
    have eg : ∑ y ∈ B, g y.1 = g z.1 + (g (C.cut.rev z).1 +
        ∑ y ∈ (B.erase z).erase (C.cut.rev z), g y.1) :=
      C.cut.sum_erase_pair hz hrz fun y => g y.1
    have e1 : g (C.cut.rev z).1 = g z.1 := hg z.1
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Function.comp_apply] at hle
    omega
  by_cases h1 : ∃ x', x' ≤ C.m ∧ C.cut.tail c = C.cut.tail (C.k 1 x')
  · -- the walk has reached a copy `p_{x'}^1`: the rest of `B` pays for the path between
    obtain ⟨x', hx', hc⟩ := h1
    obtain ⟨lo, hi, hlo, hhi, hmm⟩ : ∃ lo hi, lo ≤ hi ∧ hi ≤ C.m ∧
        ((lo = x ∧ hi = x') ∨ (lo = x' ∧ hi = x)) := by
      rcases le_total x x' with h | h
      · exact ⟨x, x', h, hx', Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨x', x, h, hx, Or.inr ⟨rfl, rfl⟩⟩
    rw [hc] at hW0
    have hcd : C.depth g c = C.pos g x' := by rw [C.depth_congr g hc, C.depth_k g hP hx']
    obtain ⟨lev, hlev⟩ : ∃ lev : ℕ → ZMod 2,
        ∀ θ, lev θ = ∑ z ∈ B, if C.depth g z ≤ θ then (1 : ZMod 2) else 0 := ⟨_, fun _ => rfl⟩
    have hU : 2 * ((Finset.Ico (C.pos g lo) (C.pos g hi)).filter fun θ => lev θ = 1).card ≤
        ∑ z ∈ B, g z.1 := by
      simp only [hlev]
      exact C.cut.two_mul_card_le (fun z => g z.1) (C.depth g) (fun z => hg z.1)
        (C.depth_rev_le g) _ B hB
    rw [Finset.card_filter, C.sum_Ico_levels g _ hlo] at hU
    have hpt : ∀ j ∈ Finset.Ico lo hi, g (C.e j) ≤
        (∑ θ ∈ Finset.Ico (C.pos g j) (C.pos g (j + 1)), if lev θ = 1 then 1 else 0) +
          (if δ j = 1 then g (C.e j) else 0) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      by_cases hδ : δ j = 1
      · rw [ite_eq_left hδ]
        exact Nat.le_add_left _ _
      rw [ite_eq_right hδ, add_zero]
      have hall : ∀ θ ∈ Finset.Ico (C.pos g j) (C.pos g (j + 1)), lev θ = 1 := by
        intro θ hθ
        rw [Finset.mem_Ico] at hθ
        have posle : ∀ i, i ≤ C.m → (C.pos g i ≤ θ ↔ i ≤ j) := fun i hi =>
          ⟨fun h => by
            by_contra hij
            have := C.pos_mono g (show j + 1 ≤ i by omega)
            omega, fun h => (C.pos_mono g h).trans hθ.1⟩
        have hq := hyp (fun z => if C.depth g z ≤ θ then 1 else 0) (fun z => by
          show (if C.depth g (C.cut.rot z) ≤ θ then (1 : ZMod 2) else 0) = _
          rw [C.depth_congr g (C.cut.tail_rot z)])
        have hR1 : ∑ i ∈ Finset.range (C.m + 1),
            ((if C.depth g (C.k 0 i) ≤ θ then (1 : ZMod 2) else 0) * ω0 i +
              (if C.depth g (C.k 1 i) ≤ θ then (1 : ZMod 2) else 0) * ω1 i) =
            ∑ i ∈ Finset.range (C.m + 1), if i < j + 1 then ω0 i + ω1 i else 0 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' : i ≤ C.m := hmem hi
          rw [C.depth_k g hP hi', C.depth_k g hP hi']
          by_cases hij : i ≤ j
          · rw [ite_eq_left ((posle i hi').2 hij), ite_eq_left (show i < j + 1 by omega)]
            ring
          · rw [ite_eq_right (fun h => hij ((posle i hi').1 h)), ite_eq_right (show ¬ i < j + 1 by omega)]
            ring
        have hR2 : (∑ i ∈ Finset.range (C.m + 1), if i < j + 1 then ω0 i + ω1 i else 0) =
            ∑ i ∈ Finset.range (j + 1), (ω0 i + ω1 i) := by
          rw [← Finset.sum_filter]
          congr 1
          ext i
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        have hS : ∑ i ∈ Finset.range (j + 1), (ω0 i + ω1 i) = 0 := by
          have h := hn0 j (by omega)
          have hd : δ j = 0 := (by decide : ∀ a : ZMod 2, a ≠ 1 → a = 0) _ hδ
          rwa [hd, add_zero] at h
        have hxx : (if C.depth g c ≤ θ then (1 : ZMod 2) else 0) +
            (if C.depth g (C.k 0 x) ≤ θ then (1 : ZMod 2) else 0) = 1 := by
          rw [hcd, C.depth_k g hP hx]
          simp only [posle x hx, posle x' hx']
          rcases hmm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> split_ifs <;>
            first | decide | (exfalso; omega)
        rw [hR1, hR2, hS] at hq
        rw [hlev]
        linear_combination hq - hxx - h2 1
      have e : (∑ θ ∈ Finset.Ico (C.pos g j) (C.pos g (j + 1)), if lev θ = 1 then 1 else 0) =
          ∑ θ ∈ Finset.Ico (C.pos g j) (C.pos g (j + 1)), 1 :=
        Finset.sum_congr rfl fun θ hθ => ite_eq_left (hall θ hθ)
      rw [e, Finset.sum_const, Nat.card_Ico, C.pos_succ g (show j < C.m by omega)]
      simp
    have hsum : ∑ j ∈ Finset.Ico lo hi, g (C.e j) ≤
        (∑ j ∈ Finset.Ico lo hi,
          ∑ θ ∈ Finset.Ico (C.pos g j) (C.pos g (j + 1)), if lev θ = 1 then 1 else 0) +
          ∑ j ∈ Finset.Ico lo hi, (if δ j = 1 then g (C.e j) else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hpt
    have hsub : ∑ j ∈ Finset.Ico lo hi, (if δ j = 1 then g (C.e j) else 0) ≤
        ∑ j ∈ Finset.range C.m, (if δ j = 1 then g (C.e j) else 0) :=
      Finset.sum_le_sum_of_subset fun j hj => by
        rw [Finset.mem_Ico] at hj
        exact Finset.mem_range.2 (by omega)
    have hpos := C.sum_Ico_pos g hlo hhi
    rcases hmm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨p, hp, hs⟩ := C.exists_copyList_rev g hg 1 hlo hx'
      refine ⟨_, hx, W0 ++ p, hW0.append hp, ?_⟩
      rw [List.map_append, List.sum_append]
      omega
    · obtain ⟨p, hp, hs⟩ := C.exists_copyList g 0 hlo hx
      refine ⟨_, hx', p ++ W0, hp.append hW0, ?_⟩
      rw [List.map_append, List.sum_append]
      omega
  by_cases h0 : ∃ x', x' ≤ C.m ∧ C.cut.tail c = C.cut.tail (C.k 0 x')
  · -- the walk has returned to a copy `p_{x'}^0`: charge the path between to it and start again
    obtain ⟨x', hx', hc⟩ := h0
    obtain ⟨lo, hi, hlo, hhi, hmm⟩ : ∃ lo hi, lo ≤ hi ∧ hi ≤ C.m ∧
        ((lo = x ∧ hi = x') ∨ (lo = x' ∧ hi = x)) := by
      rcases le_total x x' with h | h
      · exact ⟨x, x', h, hx', Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨x', x, h, hx, Or.inr ⟨rfl, rfl⟩⟩
    have hd := C.depth_walk g hg hW0
    rw [C.depth_congr g hc, C.depth_k g hP hx, C.depth_k g hP hx'] at hd
    have hlen : C.pos g hi ≤ C.pos g lo + (W0.map (g ∘ Prod.fst)).sum := by
      rcases hmm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    obtain ⟨ω0', hω0'⟩ : ∃ ω0' : ℕ → ZMod 2, ∀ i, ω0' i =
        ω0 i + ((if i = x then 1 else 0) + (if i = x' then 1 else 0)) := ⟨_, fun _ => rfl⟩
    obtain ⟨δ', hδ'⟩ : ∃ δ' : ℕ → ZMod 2, ∀ j, δ' j =
        δ j + (if lo ≤ j ∧ j < hi then 1 else 0) := ⟨_, fun _ => rfl⟩
    have plain : ∀ q : D × Bool → ZMod 2, (∀ z, q (C.cut.rot z) = q z) →
        ∑ z ∈ B, q z =
          ∑ i ∈ Finset.range (C.m + 1), (q (C.k 0 i) * ω0' i + q (C.k 1 i) * ω1 i) := by
      intro q hq
      have h := hyp q hq
      rw [C.cut.apply_eq_of_tail_eq q hq hc] at h
      have a1 : ∀ y, y ≤ C.m → ∑ i ∈ Finset.range (C.m + 1),
          q (C.k 0 i) * (if i = y then (1 : ZMod 2) else 0) = q (C.k 0 y) := by
        intro y hy
        rw [Finset.sum_eq_single y (fun i _ hi => by rw [ite_eq_right hi, mul_zero])
          (fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hy)) h), ite_eq_left rfl, mul_one]
      have e1 : ∑ i ∈ Finset.range (C.m + 1), (q (C.k 0 i) * ω0' i + q (C.k 1 i) * ω1 i) =
          ∑ i ∈ Finset.range (C.m + 1), (q (C.k 0 i) * ω0 i + q (C.k 1 i) * ω1 i) +
            (q (C.k 0 x) + q (C.k 0 x')) := by
        simp only [hω0', mul_add, Finset.sum_add_distrib, a1 x hx, a1 x' hx']
        ring
      linear_combination h - e1 - h2 (q (C.k 0 x)) - h2 (q (C.k 0 x'))
    have hn0' : ∀ j, j < C.m → ∑ i ∈ Finset.range (j + 1), (ω0' i + ω1 i) + δ' j = 0 := by
      intro j hj
      have e : ∑ i ∈ Finset.range (j + 1), (ω0' i + ω1 i) =
          ∑ i ∈ Finset.range (j + 1), (ω0 i + ω1 i) +
            ((if x ≤ j then 1 else 0) + (if x' ≤ j then 1 else 0)) := by
        simp only [hω0', Finset.sum_add_distrib, b1]
        ring
      have hk : (if x ≤ j then (1 : ZMod 2) else 0) + (if x' ≤ j then 1 else 0) +
          (if lo ≤ j ∧ j < hi then 1 else 0) = 0 := by
        rcases hmm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> split_ifs <;>
          first | decide | (exfalso; omega)
      rw [e, hδ']
      linear_combination hn0 j hj + hk
    have hodd' : ∑ i ∈ Finset.range (C.m + 1), ω0' i = 1 := by
      simp only [hω0', Finset.sum_add_distrib, b1, ite_eq_left hx, ite_eq_left hx', hodd]
      decide
    obtain ⟨y, hy, hyne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ i ∈ Finset.range (C.m + 1), ω0' i ≠ 0 by rw [hodd']; decide)
    have hy' : y ≤ C.m := hmem hy
    have hq := plain (C.atVertex (C.k 0 y)) (C.atVertex_rot _)
    have hR : ∑ i ∈ Finset.range (C.m + 1), (C.atVertex (C.k 0 y) (C.k 0 i) * ω0' i +
        C.atVertex (C.k 0 y) (C.k 1 i) * ω1 i) = ω0' y := by
      have a00 : ∀ i, i ≤ C.m →
          C.atVertex (C.k 0 y) (C.k 0 i) = if i = y then 1 else 0 := fun i hi =>
        if_congr ((hkey hi hy').trans ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩) rfl rfl
      have a01 : ∀ i, i ≤ C.m → C.atVertex (C.k 0 y) (C.k 1 i) = 0 := fun i hi =>
        ite_eq_right fun h => absurd ((hkey hi hy').1 h).1 (by decide)
      rw [Finset.sum_eq_single y]
      · rw [a00 y hy', a01 y hy', ite_eq_left rfl]
        ring
      · intro i hi hne
        rw [a00 i (hmem hi), a01 i (hmem hi), ite_eq_right hne]
        ring
      · intro h
        exact absurd hy h
    rw [hR] at hq
    obtain ⟨z, hz, hzne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ z ∈ B, C.atVertex (C.k 0 y) z ≠ 0 by rw [hq]; exact hyne)
    have hzt : C.cut.tail z = C.cut.tail (C.k 0 y) := by
      by_contra h
      exact hzne (ite_eq_right h)
    obtain ⟨t, ht, W, hW, hle⟩ := step ω0' δ' y [] z hz hy' hzt.symm (fun q hq => by
      rw [C.cut.apply_eq_of_tail_eq q hq hzt]
      linear_combination plain q hq + h2 (q (C.k 0 y))) hn0' hodd'
    refine ⟨t, ht, W, hW, ?_⟩
    have hw1 : ∑ j ∈ Finset.range C.m, (if δ' j = 1 then g (C.e j) else 0) ≤
        ∑ j ∈ Finset.range C.m, (if δ j = 1 then g (C.e j) else 0) +
          ∑ j ∈ Finset.range C.m, (if lo ≤ j ∧ j < hi then g (C.e j) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [hδ']
      by_cases hin : lo ≤ j ∧ j < hi
      · rw [ite_eq_left hin, ite_eq_left hin]
        split_ifs <;> omega
      · rw [ite_eq_right hin, ite_eq_right hin, add_zero, add_zero]
    have hw2 : ∑ j ∈ Finset.range C.m, (if lo ≤ j ∧ j < hi then g (C.e j) else 0) =
        ∑ j ∈ Finset.Ico lo hi, g (C.e j) := by
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    have hw3 := C.sum_Ico_pos g hlo hhi
    simp only [List.map_nil, List.sum_nil] at hle
    omega
  · -- the current vertex is no copy: its degree in `B` is odd, so the walk goes on
    have hq := hyp (C.atVertex c) (C.atVertex_rot c)
    have hR : ∑ i ∈ Finset.range (C.m + 1),
        (C.atVertex c (C.k 0 i) * ω0 i + C.atVertex c (C.k 1 i) * ω1 i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have a0 : C.atVertex c (C.k 0 i) = 0 := ite_eq_right fun h => h0 ⟨i, hmem hi, h.symm⟩
      have a1 : C.atVertex c (C.k 1 i) = 0 := ite_eq_right fun h => h1 ⟨i, hmem hi, h.symm⟩
      rw [a0, a1]
      ring
    have hcc : C.atVertex c c = 1 := ite_eq_left rfl
    have hcx : C.atVertex c (C.k 0 x) = 0 := ite_eq_right fun h => h0 ⟨x, hx, h.symm⟩
    rw [hR, hcc, hcx, add_zero] at hq
    have hne : ∑ z ∈ B, C.atVertex c z ≠ 0 := fun h => by
      rw [h] at hq
      exact absurd hq (by decide)
    obtain ⟨z, hz, hzne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hzt : C.cut.tail z = C.cut.tail c := by
      by_contra h
      exact hzne (ite_eq_right h)
    exact step ω0 δ x W0 z hz hx (by rw [hzt]; exact hW0) (fun q hq => by
      rw [C.cut.apply_eq_of_tail_eq q hq hzt]
      exact hyp q hq) hn0 hodd

end CutPath

variable {E : Type*} [Fintype E] [DecidableEq E] (H : RotSystem E)

/-- The colour of a corner of the doubled dual map for a vertex set `S` of the network: a corner
`(d, true)` is coloured when the tail of `d` lies in `S`, a digon corner `(d, false)` when an end
of `d` lies in `S`. -/
def sideCol (S : Set H.Vertex) (z : E × Bool) : Prop :=
  H.tail z.1 ∈ S ∨ (z.2 = false ∧ H.head z.1 ∈ S)

/-- The colour is constant on the faces of the doubled dual map. -/
theorem sideCol_face (S : Set H.Vertex) (y : E × Bool) :
    H.sideCol S (H.dual.double.facePerm y) ↔ H.sideCol S y := by
  obtain ⟨d, _ | _⟩ := y
  · rw [double_face_false]
    show (H.tail (H.rev d) ∈ S ∨ (false = false ∧ H.head (H.rev d) ∈ S)) ↔
      (H.tail d ∈ S ∨ (false = false ∧ H.head d ∈ S))
    rw [H.head_rev]
    constructor
    · rintro (h | ⟨-, h⟩)
      · exact Or.inr ⟨rfl, h⟩
      · exact Or.inl h
    · rintro (h | ⟨-, h⟩)
      · exact Or.inr ⟨rfl, h⟩
      · exact Or.inl h
  · rw [double_face_true]
    have e : H.dual.facePerm d = H.rot.symm d := by
      show H.rot.symm (H.rev (H.rev d)) = _
      rw [H.rev_rev]
    rw [e]
    show (H.tail (H.rot.symm d) ∈ S ∨ (true = false ∧ _)) ↔ (H.tail d ∈ S ∨ (true = false ∧ _))
    rw [H.tail_rot_symm]
    simp

open Classical in
/-- The colour of a corner as a number modulo two. -/
def sideChi (S : Set H.Vertex) (z : E × Bool) : ZMod 2 := if H.sideCol S z then 1 else 0

open Classical in
/-- The darts of the doubled dual map whose colour differs from that of their reverse: the two
copies of the darts of the cut of `S`. -/
def boundary (S : Set H.Vertex) : Finset (E × Bool) :=
  Finset.univ.filter fun z => ¬ (H.sideCol S z ↔ H.sideCol S (H.dual.double.rev z))

theorem boundary_symm (S : Set H.Vertex) :
    ∀ z ∈ H.boundary S, H.dual.double.rev z ∈ H.boundary S := by
  intro z hz
  simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  rw [H.dual.double.rev_rev]
  exact fun h => hz h.symm

/-- The length of the boundary of `S` is twice the cut of `S`. -/
theorem sum_boundary (w : E → ℕ) (hw : ∀ x, w (H.rev x) = w x) (S : Set H.Vertex) :
    ∑ z ∈ H.boundary S, w z.1 = 2 * H.cutVal w S := by
  classical
  have ht : ∀ d, H.tail (H.rev d) = H.head d := fun _ => rfl
  have m1 : ∀ d, (d, false) ∈ H.boundary S ↔ d ∈ H.cutDarts S := by
    intro d
    simp only [boundary, cutDarts, Finset.mem_filter, Finset.mem_univ, true_and]
    show ¬ ((H.tail d ∈ S ∨ (false = false ∧ H.head d ∈ S)) ↔
      (H.tail (H.rev d) ∈ S ∨ (true = false ∧ H.head (H.rev d) ∈ S))) ↔ _
    rw [ht]
    by_cases a : H.tail d ∈ S <;> by_cases b : H.head d ∈ S <;> simp [a, b]
  have m2 : ∀ d, (d, true) ∈ H.boundary S ↔ H.rev d ∈ H.cutDarts S := by
    intro d
    simp only [boundary, cutDarts, Finset.mem_filter, Finset.mem_univ, true_and]
    show ¬ ((H.tail d ∈ S ∨ (true = false ∧ H.head d ∈ S)) ↔
      (H.tail (H.rev d) ∈ S ∨ (false = false ∧ H.head (H.rev d) ∈ S))) ↔ _
    rw [H.head_rev, ht]
    by_cases a : H.tail d ∈ S <;> by_cases b : H.head d ∈ S <;> simp [a, b]
  have e0 : ∑ z ∈ H.boundary S, w z.1 =
      ∑ z : E × Bool, if z ∈ H.boundary S then w z.1 else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have e1 : ∑ d, (if d ∈ H.cutDarts S then w d else 0) = H.cutVal w S := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    rfl
  have e2 : ∑ d, (if H.rev d ∈ H.cutDarts S then w d else 0) = H.cutVal w S := by
    rw [← e1]
    refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_)
      (Equiv.sum_comp H.revPerm fun d => if d ∈ H.cutDarts S then w d else 0)
    show (if H.rev d ∈ H.cutDarts S then w d else 0) =
      if H.revPerm d ∈ H.cutDarts S then w (H.revPerm d) else 0
    rw [revPerm_apply, hw]
  have key : ∀ d, ∑ b : Bool, (if (d, b) ∈ H.boundary S then w (d, b).1 else 0) =
      (if H.rev d ∈ H.cutDarts S then w d else 0) + (if d ∈ H.cutDarts S then w d else 0) :=
    fun d => by
      rw [Fintype.sum_bool]
      exact congrArg₂ (· + ·) (if_congr (m2 d) rfl rfl) (if_congr (m1 d) rfl rfl)
  rw [e0, Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun d _ => key d).trans ?_
  rw [Finset.sum_add_distrib, e1, e2]
  ring

variable {H}

/-- **The parities of the boundary.** For a function `q` that is constant on the vertices of the
cut, the sum of `q` over the boundary of `S` is the sum of `q` over the corners `k 0 i` and `k 1 i`
of those `i` at which the two corners have different colours. -/
theorem sum_boundary_eq (C : H.dual.CutPath) (S : Set H.Vertex) (q : E × Bool → ZMod 2)
    (hq : ∀ z, q (C.cut.rot z) = q z) :
    ∑ z ∈ H.boundary S, q z = ∑ i ∈ Finset.range (C.m + 1),
      (q (C.k 0 i) * (H.sideChi S (C.k 0 i) + H.sideChi S (C.k 1 i)) +
        q (C.k 1 i) * (H.sideChi S (C.k 0 i) + H.sideChi S (C.k 1 i))) := by
  classical
  have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
  have s1 : ∑ z ∈ H.boundary S, q z =
      ∑ z, q z * (H.sideChi S z + H.sideChi S (H.dual.double.rev z)) := by
    rw [boundary, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold sideChi
    by_cases a : H.sideCol S z <;> by_cases b : H.sideCol S (H.dual.double.rev z) <;>
      simp [a, b, h2]
  have s2 : ∑ z, q z * H.sideChi S (H.dual.double.rev z) =
      ∑ c, q c * H.sideChi S ((H.dual.double.nodeReturn C.Γ)⁻¹ c) := by
    rw [← Equiv.sum_comp C.cut.rot fun z => q z * H.sideChi S (H.dual.double.rev z)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hq, H.dual.double.split_rot_apply]
    congr 1
    have hf := H.sideCol_face S
      (H.dual.double.facePerm.symm ((H.dual.double.nodeReturn C.Γ)⁻¹ c))
    rw [Equiv.apply_symm_apply, facePerm_symm_apply] at hf
    unfold sideChi
    exact if_congr hf.symm rfl rfl
  have s12 : ∑ z ∈ H.boundary S, q z =
      ∑ c, q c * (H.sideChi S c + H.sideChi S ((H.dual.double.nodeReturn C.Γ)⁻¹ c)) := by
    rw [s1]
    simp only [mul_add, Finset.sum_add_distrib]
    rw [s2]
  have hΓ : C.Γ = (Finset.range (C.m + 1)).image (C.k 0) ∪
      (Finset.range (C.m + 1)).image (C.k 1) := by
    ext z
    simp only [C.mem_Γ, Finset.mem_union, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]
    constructor
    · rintro ⟨σ, t, ht, rfl⟩
      fin_cases σ
      · exact Or.inl ⟨t, ht, rfl⟩
      · exact Or.inr ⟨t, ht, rfl⟩
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact ⟨0, t, ht, rfl⟩
      · exact ⟨1, t, ht, rfl⟩
  have s3 : ∑ c, q c * (H.sideChi S c + H.sideChi S ((H.dual.double.nodeReturn C.Γ)⁻¹ c)) =
      ∑ c ∈ (Finset.range (C.m + 1)).image (C.k 0) ∪ (Finset.range (C.m + 1)).image (C.k 1),
        q c * (H.sideChi S c + H.sideChi S ((H.dual.double.nodeReturn C.Γ)⁻¹ c)) := by
    rw [← hΓ]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
    rw [(H.dual.double.fixesOff_nodeReturn C.Γ).inv c hc, h2, mul_zero]
  have hle : ∀ {i : ℕ}, i ∈ Finset.range (C.m + 1) → i ≤ C.m := fun hi =>
    Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hdisj : Disjoint ((Finset.range (C.m + 1)).image (C.k 0))
      ((Finset.range (C.m + 1)).image (C.k 1)) := by
    rw [Finset.disjoint_left]
    intro z h0 h1
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 h0
    obtain ⟨t, ht, e⟩ := Finset.mem_image.1 h1
    exact absurd ((C.k_eq_iff (hle ht) (hle hs)).1 e).1 (by decide)
  have hinj : ∀ σ : Fin 2, ∀ s ∈ Finset.range (C.m + 1), ∀ t ∈ Finset.range (C.m + 1),
      C.k σ s = C.k σ t → s = t := fun σ s hs t ht e => ((C.k_eq_iff (hle hs) (hle ht)).1 e).2
  rw [s12, s3, Finset.sum_union hdisj, Finset.sum_image (hinj 0), Finset.sum_image (hinj 1),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [C.nodeReturn_inv_k0 (hle hi), C.nodeReturn_inv_k1 (hle hi),
    add_comm (H.sideChi S (C.k 1 i))]

/-- **The odd count.** For `s ∈ S` and `t ∉ S`, the number of indices `i` at which the corners
`k 0 i` and `k 1 i` have different colours is odd. -/
theorem sum_sideChi (C : H.dual.CutPath) (S : Set H.Vertex) (hs : H.tail C.cs ∈ S)
    (ht : H.tail C.ct ∉ S) :
    ∑ i ∈ Finset.range (C.m + 1), (H.sideChi S (C.k 0 i) + H.sideChi S (C.k 1 i)) = 1 := by
  classical
  have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
  have hstep : ∀ i, i < C.m → H.sideChi S (C.k 1 (i + 1)) = H.sideChi S (C.k 0 i) := by
    intro i hi
    have e0 : C.k 0 i = (C.e i, false) := by simp [CutPath.k0, hi]
    have e1 : C.k 1 (i + 1) = H.dual.double.facePerm (C.k 0 i) := by
      rw [e0, double_face_false, CutPath.k_one, CutPath.k1_succ]
    unfold sideChi
    rw [e1]
    exact if_congr (H.sideCol_face S _) rfl rfl
  have htel : ∀ n, n ≤ C.m →
      ∑ i ∈ Finset.range (n + 1), (H.sideChi S (C.k 0 i) + H.sideChi S (C.k 1 i)) =
        H.sideChi S (C.k 1 0) + H.sideChi S (C.k 0 n) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [Nat.zero_add, Finset.sum_range_one, add_comm]
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ, ih (by omega), hstep n (by omega)]
      linear_combination h2 (H.sideChi S (C.k 0 n))
  rw [htel C.m le_rfl]
  have a1 : H.sideChi S (C.k 1 0) = 1 := by
    have e : C.k 1 0 = (C.cs, true) := by simp [CutPath.k1]
    rw [e]
    unfold sideChi
    exact ite_eq_left (Or.inl hs)
  have a0 : H.sideChi S (C.k 0 C.m) = 0 := by
    have e : C.k 0 C.m = (C.ct, true) := by simp [CutPath.k0]
    rw [e]
    unfold sideChi
    refine ite_eq_right ?_
    rintro (h | ⟨h, -⟩)
    · exact ht h
    · exact Bool.noConfusion h
  rw [a1, a0, add_zero]

/-- **Every cut gives a walk between two copies.** Let the lengths `w` agree on the two darts of an
edge and `C` be a shortest cut path of the dual map of `H` with end corners `cs` at `s` and `ct` at
`t`. For every vertex set `S` with `s ∈ S` and `t ∉ S` there are an index `q` and a walk of the cut
from the copy `p_q^0` to the copy `p_q^1` whose length is at most the cut of `S`. -/
theorem exists_walk_le_cut (C : H.dual.CutPath) (w : E → ℕ) (hw : ∀ x, w (H.rev x) = w x)
    (hP : ∀ p, H.dual.IsWalk (C.v 0) p (C.v C.m) → C.pos w C.m ≤ (p.map w).sum)
    (S : Set H.Vertex) (hs : H.tail C.cs ∈ S) (ht : H.tail C.ct ∉ S) :
    ∃ q, q ≤ C.m ∧ ∃ W : List (E × Bool),
      C.cut.IsWalk (C.cut.tail (C.k 0 q)) W (C.cut.tail (C.k 1 q)) ∧
      (W.map (w ∘ Prod.fst)).sum ≤ H.cutVal w S := by
  have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  obtain ⟨q, hq, W, hW, hle⟩ := C.exists_walk_le_aux w hw hP _ (H.boundary S)
    (fun i => H.sideChi S (C.k 0 i) + H.sideChi S (C.k 1 i))
    (fun i => H.sideChi S (C.k 0 i) + H.sideChi S (C.k 1 i)) (fun _ => 0) 0 (C.k 0 0) [] rfl
    (H.boundary_symm S) (Nat.zero_le _) rfl
    (fun f hf => by
      have h := sum_boundary_eq C S f hf
      linear_combination h + h2 (f (C.k 0 0)))
    (fun j _ => by
      rw [add_zero]
      exact Finset.sum_eq_zero fun i _ => h2 _)
    (sum_sideChi C S hs ht)
  refine ⟨q, hq, W, hW, ?_⟩
  have hle' : 2 * (W.map (w ∘ Prod.fst)).sum ≤ ∑ z ∈ H.boundary S, w z.1 +
      2 * (∑ j ∈ Finset.range C.m, if (0 : ZMod 2) = 1 then w (C.e j) else 0) +
      2 * (([] : List (E × Bool)).map (w ∘ Prod.fst)).sum := hle
  have hz : ∑ j ∈ Finset.range C.m, (if (0 : ZMod 2) = 1 then w (C.e j) else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => ite_eq_right h01
  rw [H.sum_boundary w hw S, hz] at hle'
  simp only [List.map_nil, List.sum_nil] at hle'
  omega

/-- **Cut duality, lower direction.** Let the lengths `w` agree on the two darts of an edge and `C`
be a shortest cut path of the dual map of `H` with end corners `cs` at `s` and `ct` at `t`. Then
the distance `λ_t` in the cut between the two copies of some vertex `p_t` of the path is at most
the minimum `st`-cut. -/
theorem exists_lamD_le (C : H.dual.CutPath) (w : E → ℕ) (hw : ∀ x, w (H.rev x) = w x)
    (hP : ∀ p, H.dual.IsWalk (C.v 0) p (C.v C.m) → C.pos w C.m ≤ (p.map w).sum) {v : ℕ}
    (hv : IsLeast (H.cutVals w (H.tail C.cs) (H.tail C.ct)) v) :
    ∃ t, t ≤ C.m ∧ C.lamD (Nat.cast ∘ w) t ≤ v := by
  obtain ⟨⟨S, hs, ht, rfl⟩, -⟩ := hv
  obtain ⟨q, hq, W, hW, hle⟩ := exists_walk_le_cut C w hw hP S hs ht
  refine ⟨q, hq, (walkDist_le _ hW).trans ?_⟩
  rw [sum_cast_fst]
  exact_mod_cast hle

end RotSystem

end

end SsspFlow
