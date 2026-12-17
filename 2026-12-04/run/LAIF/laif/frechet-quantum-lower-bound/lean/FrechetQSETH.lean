import Mathlib

/-!
# Hamming-distance encoding of depth-2 circuits

Binary vectors are functions `ι → Bool` on a finite index type. For a depth-2 circuit with `m` bottom gates, the
first half `a` of an assignment gives `α : Fin m → Bool` and the second half gives `β : Fin m → Bool`. For a DNF,
`α t` says that `a` satisfies the first-half literals of term `t`, and `β t` the same for `b`, so the circuit is
true iff `∃ t, α t ∧ β t`. For a CNF, `α c` says that `a` falsifies the first-half literals of clause `c`, and
`β c` the same for `b`, so the circuit is true iff `∀ c, ¬ (α c ∧ β c)`.

`padA α` and `padB β` live on `Fin m ⊕ Fin m ⊕ Fin m`, have weight `m` and inner product `ip α β`.

* `hamming_eq`: hamming x y = wt x + wt y - 2 ip x y (over ℤ);
* `hamming_compl`: hamming x (complement of y) = card - hamming x y;
* `ip_pad`, `wt_padA`, `wt_padB`: the padded vectors have weight m and keep the inner product;
* `dnf_encoding`: hamming (padA α) (padB β) ≤ 2m - 2 iff some term is true on both halves;
* `cnf_encoding`: hamming (padA α) (complement of padB β) ≤ m iff no clause is falsified on both halves;
* `example_dnf`, `example_cnf`: both thresholds separate concrete true and false instances for m = 2.
-/

namespace FrechetQSETH

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Number of ones. -/
def wt (x : ι → Bool) : ℕ := (Finset.univ.filter fun i => x i = true).card

/-- Number of common ones. -/
def ip (x y : ι → Bool) : ℕ := (Finset.univ.filter fun i => x i = true ∧ y i = true).card

/-- Hamming distance. -/
def hamming (x y : ι → Bool) : ℕ := (Finset.univ.filter fun i => x i ≠ y i).card

omit [DecidableEq ι] in
lemma card_filter_eq_sum (p : ι → Prop) [DecidablePred p] :
    ((Finset.univ.filter p).card : ℤ) = ∑ i, if p i then (1 : ℤ) else 0 := by
  rw [Finset.card_filter]; push_cast; rfl

omit [DecidableEq ι] in
theorem hamming_eq (x y : ι → Bool) :
    (hamming x y : ℤ) = wt x + wt y - 2 * ip x y := by
  unfold hamming wt ip
  rw [card_filter_eq_sum, card_filter_eq_sum, card_filter_eq_sum, card_filter_eq_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases x i <;> cases y i <;> simp

theorem hamming_compl (x y : ι → Bool) :
    hamming x (fun i => !y i) + hamming x y = Fintype.card ι := by
  unfold hamming
  rw [← Finset.card_union_of_disjoint]
  · convert Finset.card_univ (α := ι)
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases x i <;> cases y i <;> simp
  · rw [Finset.disjoint_filter]; intro i _ h1 h2
    cases hx : x i <;> cases hy : y i <;> simp_all

variable {m : ℕ}

/-- A vector on `Fin m` with exactly `k` ones (for `k ≤ m`). -/
def ones (k : ℕ) : Fin m → Bool := fun i => decide (i.val < k)

lemma wt_ones (k : ℕ) (hk : k ≤ m) : wt (ones (m := m) k) = k := by
  unfold wt ones
  have : (Finset.univ.filter fun i : Fin m => decide (i.val < k) = true) = Finset.univ.filter fun i : Fin m => i.val < k := by
    ext i; simp
  rw [this, Fin.card_filter_val_lt]; omega

/-- Padding for the first half: (α, ones (m - wt α), 0). -/
def padA (α : Fin m → Bool) : Fin m ⊕ Fin m ⊕ Fin m → Bool
  | Sum.inl i => α i
  | Sum.inr (Sum.inl i) => ones (m - wt α) i
  | Sum.inr (Sum.inr _) => false

/-- Padding for the second half: (β, 0, ones (m - wt β)). -/
def padB (β : Fin m → Bool) : Fin m ⊕ Fin m ⊕ Fin m → Bool
  | Sum.inl i => β i
  | Sum.inr (Sum.inl _) => false
  | Sum.inr (Sum.inr i) => ones (m - wt β) i

lemma wt_le (α : Fin m → Bool) : wt α ≤ m := by
  unfold wt; exact (Finset.card_filter_le _ _).trans (by simp)

lemma wt_sum (f : Fin m ⊕ Fin m ⊕ Fin m → Bool) :
    wt f = wt (fun i => f (Sum.inl i)) + (wt (fun i => f (Sum.inr (Sum.inl i))) + wt (fun i => f (Sum.inr (Sum.inr i)))) := by
  unfold wt
  simp only [Finset.card_filter, Fintype.sum_sum_type]

lemma ip_sum (f g : Fin m ⊕ Fin m ⊕ Fin m → Bool) :
    ip f g = ip (fun i => f (Sum.inl i)) (fun i => g (Sum.inl i)) +
      (ip (fun i => f (Sum.inr (Sum.inl i))) (fun i => g (Sum.inr (Sum.inl i))) +
        ip (fun i => f (Sum.inr (Sum.inr i))) (fun i => g (Sum.inr (Sum.inr i)))) := by
  unfold ip
  simp only [Finset.card_filter, Fintype.sum_sum_type]

lemma wt_false : wt (fun _ : Fin m => false) = 0 := by simp [wt]

lemma ip_false_left (y : Fin m → Bool) : ip (fun _ => false) y = 0 := by simp [ip]

lemma ip_false_right (x : Fin m → Bool) : ip x (fun _ => false) = 0 := by simp [ip]

theorem wt_padA (α : Fin m → Bool) : wt (padA α) = m := by
  rw [wt_sum]; simp only [padA]
  show wt α + (wt (ones (m := m) (m - wt α)) + wt (fun _ : Fin m => false)) = m
  rw [wt_ones _ (Nat.sub_le _ _), wt_false]
  have := wt_le α; omega

theorem wt_padB (β : Fin m → Bool) : wt (padB β) = m := by
  rw [wt_sum]; simp only [padB]
  show wt β + (wt (fun _ : Fin m => false) + wt (ones (m := m) (m - wt β))) = m
  rw [wt_ones _ (Nat.sub_le _ _), wt_false]
  have := wt_le β; omega

theorem ip_pad (α β : Fin m → Bool) : ip (padA α) (padB β) = ip α β := by
  rw [ip_sum]; simp only [padA, padB]
  rw [ip_false_right, ip_false_left]; rfl

lemma ip_pos_iff (α β : Fin m → Bool) : 1 ≤ ip α β ↔ ∃ t, α t = true ∧ β t = true := by
  unfold ip; rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  push Not; simp

lemma ip_zero_iff (α β : Fin m → Bool) : ip α β = 0 ↔ ∀ c, ¬ (α c = true ∧ β c = true) := by
  unfold ip; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; simp

/-- DNF encoding: the padded vectors are within `2m - 2` iff some term holds on both halves. -/
theorem dnf_encoding (α β : Fin m → Bool) :
    (hamming (padA α) (padB β) : ℤ) ≤ 2 * m - 2 ↔ ∃ t, α t = true ∧ β t = true := by
  rw [hamming_eq, wt_padA, wt_padB, ip_pad, ← ip_pos_iff]
  constructor <;> intro h <;> omega

/-- CNF encoding: the first padded vector and the complement of the second are within `m` iff no clause is
falsified on both halves. -/
theorem cnf_encoding (α β : Fin m → Bool) :
    hamming (padA α) (fun i => !padB β i) ≤ m ↔ ∀ c, ¬ (α c = true ∧ β c = true) := by
  have h1 := hamming_compl (padA α) (padB β)
  have h2 := hamming_eq (padA α) (padB β)
  rw [wt_padA, wt_padB, ip_pad] at h2
  have hc : Fintype.card (Fin m ⊕ Fin m ⊕ Fin m) = 3 * m := by simp; ring
  rw [hc] at h1
  rw [← ip_zero_iff]
  constructor <;> intro h <;> omega

/-- Non-vacuity for the DNF threshold, m = 2: a common term gives distance 2 ≤ 2, no common term gives 4 > 2. -/
theorem example_dnf :
    (hamming (padA (m := 2) ![true, false]) (padB ![true, false]) : ℤ) ≤ 2 * 2 - 2 ∧
      ¬ ((hamming (padA (m := 2) ![true, false]) (padB ![false, true]) : ℤ) ≤ 2 * 2 - 2) := by
  constructor
  · exact (dnf_encoding _ _).mpr ⟨0, rfl, rfl⟩
  · rw [show (2 : ℤ) * 2 - 2 = 2 * ((2 : ℕ) : ℤ) - 2 by norm_num, dnf_encoding]
    rintro ⟨t, ht1, ht2⟩; fin_cases t <;> simp_all

/-- Non-vacuity for the CNF threshold, m = 2. -/
theorem example_cnf :
    hamming (padA (m := 2) ![true, false]) (fun i => !padB ![false, true] i) ≤ 2 ∧
      ¬ hamming (padA (m := 2) ![true, false]) (fun i => !padB ![true, false] i) ≤ 2 := by
  constructor
  · rw [cnf_encoding]; intro c hc; fin_cases c <;> simp_all
  · rw [cnf_encoding]; push Not; exact ⟨0, rfl, rfl⟩

/-- Row vector of a Boolean matrix row `M : Fin L → Bool`: the pair (¬ M j, M j) for every column `j`. -/
def rowVec {L : ℕ} (M : Fin L → Bool) : Fin L ⊕ Fin L → Bool
  | Sum.inl j => !M j
  | Sum.inr j => M j

/-- Column vector of column `j`: the unit vector at `inr j`. -/
def colVec {L : ℕ} (j : Fin L) : Fin L ⊕ Fin L → Bool
  | Sum.inl _ => false
  | Sum.inr k => decide (k = j)

/-- Every Boolean matrix is a Hamming threshold matrix in dimension 2L: row i and column j are within L - 1
iff the entry is true. -/
theorem matrix_encoding {L : ℕ} (M : Fin L → Bool) (j : Fin L) :
    hamming (rowVec M) (colVec j) ≤ L - 1 ↔ M j = true := by
  have hw : wt (rowVec M) = L := by
    unfold wt
    rw [Finset.card_filter, Fintype.sum_sum_type, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl (g := fun _ => 1) (fun k _ => by cases h : M k <;> simp [rowVec, h])]
    simp
  have hc : wt (colVec j) = 1 := by
    unfold wt; rw [Finset.card_filter, Fintype.sum_sum_type]; simp [colVec]
  have hi : ip (rowVec M) (colVec j) = if M j = true then 1 else 0 := by
    unfold ip; rw [Finset.card_filter, Fintype.sum_sum_type]
    simp only [rowVec, colVec, Bool.false_eq_true, and_false, ite_false, Finset.sum_const_zero, zero_add,
      decide_eq_true_eq]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  have h := hamming_eq (rowVec M) (colVec j)
  rw [hw, hc, hi] at h
  have hL : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (fun h0 => by subst h0; exact j.elim0)
  by_cases hm : M j = true
  · simp only [hm, ite_true] at h; simp only [hm, iff_true]; omega
  · have hf : M j = false := by simpa using hm
    simp only [hf] at h ⊢; simp at h ⊢; omega

/-- Non-vacuity of `matrix_encoding`: a row with one true and one false entry. -/
theorem example_matrix :
    hamming (rowVec ![true, false]) (colVec (0 : Fin 2)) ≤ 2 - 1 ∧
      ¬ hamming (rowVec ![true, false]) (colVec (1 : Fin 2)) ≤ 2 - 1 := by
  constructor
  · exact (matrix_encoding _ _).mpr rfl
  · rw [matrix_encoding]; simp

end FrechetQSETH
