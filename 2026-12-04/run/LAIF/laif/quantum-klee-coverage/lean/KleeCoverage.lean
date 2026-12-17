import Mathlib

/-!
# Klee's coverage: slab closure, create step, recursion arithmetic, Surjectivity embedding

Theorem 1 (slab closure) on rank-space boxes over `ℤ` in any dimension `d`, the weight arithmetic
of Lemma 2, the exponent and recursion arithmetic of Theorems 3 and 7, the inequalities of
Remark 4 and the Surjectivity embedding of Theorem 5.

* Theorem 1: `inv_elim`, `reach_inv`, `reach_sub`, `terminal_sub_reach`, `closure_unique`,
  `covered_iff_closure`, `covered_of_empty`, `terminal_slab_disjoint`, `coversDim_iff_minmax`,
  `mem_glue`, `gcell_surj`, `glue_covered_iff`, `slab_closure_correct`, `no_slab_left`.
* Lemma 2: `rename_axis1`, `rename_other`, `create_bound`, `create_bound_sum`, `faceWt_ge_one`,
  `faceWt_le_sq`, `card_le_weight`, `face_count`, `weight_le_init`.
* Theorem 3: `alpha_eq`, `alpha_lt_one`, `alpha_le`, `rec_unroll`, `rec_linear`, `pow_alpha`,
  `rec_super`.
* Theorem 7: `ceil_le_two_mul`, `budget_log_step`, `sqrt_drop`, `depth_bound`, `depth_count`,
  `budget_prod`, `prod_sqrt_bound`, `level_cost`, `overhead_shape`, `weight_base_mono`.
* Remark 4: `heavy_face`, `kappa_ge`, `shrink_lt_one`, `budget_lt`, `child_budget`.
* Theorem 5: `covered_iff_surjective`, `coverage_query_lb`.
* Non-vacuity: `example_reach`, `example_covered`, `example_not_covered`, `embed_example`,
  `embed_example_covered`, `query_hyps_satisfiable`.
-/

namespace KleeCoverage

/-! ## Theorem 1: slab closure -/

section Closure

variable {d : ℕ}

/-- A half-open box `∏ k, [lo k, hi k)` of rank space. -/
structure Box (d : ℕ) where
  lo : Fin d → ℤ
  hi : Fin d → ℤ

/-- The unit cell `c` lies in the box `b`. -/
def Box.Mem (b : Box d) (c : Fin d → ℤ) : Prop := ∀ k, b.lo k ≤ c k ∧ c k < b.hi k

/-- Alive cells per dimension. -/
abbrev Alive (d : ℕ) := Fin d → Finset ℤ

/-- The cell `c` lies in the product of the alive sets. -/
def InProd (A : Alive d) (c : Fin d → ℤ) : Prop := ∀ k, c k ∈ A k

/-- The cell `c` lies in some box of `S`. -/
def Covered (S : Finset (Box d)) (c : Fin d → ℤ) : Prop := ∃ b ∈ S, b.Mem c

/-- The box `b` covers dimension `k`: its `k`-th interval contains every alive cell. -/
def CoversDim (A : Alive d) (b : Box d) (k : Fin d) : Prop :=
  ∀ x ∈ A k, b.lo k ≤ x ∧ x < b.hi k

/-- The box `b` covers every dimension except possibly `j`. -/
def IsSlab (A : Alive d) (b : Box d) (j : Fin d) : Prop := ∀ k, k ≠ j → CoversDim A b k

/-- Elimination of the `j`-th interval of `b` from the alive sets. -/
def elim (A : Alive d) (b : Box d) (j : Fin d) : Alive d :=
  fun k => if k = j then (A k).filter (fun x => ¬ (b.lo j ≤ x ∧ x < b.hi j)) else A k

theorem mem_elim {A : Alive d} {b : Box d} {j k : Fin d} {x : ℤ} :
    x ∈ elim A b j k ↔ x ∈ A k ∧ (k = j → ¬ (b.lo j ≤ x ∧ x < b.hi j)) := by
  unfold elim
  by_cases h : k = j
  · rw [if_pos h, Finset.mem_filter]
    exact ⟨fun h' => ⟨h'.1, fun _ => h'.2⟩, fun h' => ⟨h'.1, h'.2 h⟩⟩
  · rw [if_neg h]
    exact ⟨fun h' => ⟨h', fun hk => absurd hk h⟩, fun h' => h'.1⟩

theorem elim_sub (A : Alive d) (b : Box d) (j k : Fin d) : elim A b j k ⊆ A k :=
  fun _ hx => (mem_elim.1 hx).1

/-- Covering a dimension is kept when alive sets shrink. -/
theorem coversDim_mono {A B : Alive d} (hBA : ∀ k, B k ⊆ A k) {b : Box d} {k : Fin d}
    (h : CoversDim A b k) : CoversDim B b k := fun x hx => h x (hBA k hx)

theorem isSlab_mono {A B : Alive d} (hBA : ∀ k, B k ⊆ A k) {b : Box d} {j : Fin d}
    (h : IsSlab A b j) : IsSlab B b j := fun k hk => coversDim_mono hBA (h k hk)

/-- By convexity, covering dimension `k` means `lo ≤ L_k` and `R_k < hi`, for the least and largest
alive cells `L_k` and `R_k`. -/
theorem coversDim_iff_minmax {A : Alive d} {b : Box d} {k : Fin d} (hne : (A k).Nonempty) :
    CoversDim A b k ↔ b.lo k ≤ (A k).min' hne ∧ (A k).max' hne < b.hi k := by
  constructor
  · intro h
    exact ⟨(h _ ((A k).min'_mem hne)).1, (h _ ((A k).max'_mem hne)).2⟩
  · rintro ⟨h1, h2⟩ x hx
    exact ⟨h1.trans ((A k).min'_le x hx), lt_of_le_of_lt ((A k).le_max' x hx) h2⟩

/-- The invariant: alive sets stay inside the base, and every base cell outside the alive product
is covered. -/
def Inv (S : Finset (Box d)) (A0 A : Alive d) : Prop :=
  (∀ k, A k ⊆ A0 k) ∧ ∀ c, InProd A0 c → ¬ InProd A c → Covered S c

/-- Eliminating the interval of a slab keeps the invariant. -/
theorem inv_elim {S : Finset (Box d)} {A0 A : Alive d} {b : Box d} {j : Fin d}
    (hI : Inv S A0 A) (hb : b ∈ S) (hs : IsSlab A b j) : Inv S A0 (elim A b j) := by
  refine ⟨fun k => (elim_sub A b j k).trans (hI.1 k), fun c hc hn => ?_⟩
  by_cases hA : InProd A c
  · refine ⟨b, hb, fun k => ?_⟩
    by_cases hk : k = j
    · rw [hk]
      by_contra hno
      apply hn
      intro k'
      rw [mem_elim]
      refine ⟨hA k', fun hk' => ?_⟩
      rw [hk']
      exact hno
    · exact hs k hk (c k) (hA k)
  · exact hI.2 c hc hA

/-- Sequences of slab eliminations. -/
inductive Reach (S : Finset (Box d)) : Alive d → Alive d → Prop
  | refl (A : Alive d) : Reach S A A
  | step {A B : Alive d} (b : Box d) (j : Fin d) :
      b ∈ S → IsSlab A b j → Reach S (elim A b j) B → Reach S A B

theorem reach_inv {S : Finset (Box d)} {A0 A B : Alive d} (h : Reach S A B)
    (hI : Inv S A0 A) : Inv S A0 B := by
  induction h with
  | refl => exact hI
  | step b j hb hs _ ih => exact ih (inv_elim hI hb hs)

theorem reach_sub {S : Finset (Box d)} {A B : Alive d} (h : Reach S A B) : ∀ k, B k ⊆ A k := by
  induction h with
  | refl => exact fun k => Finset.Subset.refl _
  | step b j _ _ _ ih => exact fun k => (ih k).trans (elim_sub _ b j k)

/-- No slab can remove an alive cell. -/
def Terminal (S : Finset (Box d)) (A : Alive d) : Prop :=
  ∀ b ∈ S, ∀ j, IsSlab A b j → ∀ x ∈ A j, ¬ (b.lo j ≤ x ∧ x < b.hi j)

/-- Every terminal state below the start stays below every reachable state. -/
theorem terminal_sub_reach {S : Finset (Box d)} {T A B : Alive d} (hT : Terminal S T)
    (h : Reach S A B) (hTA : ∀ k, T k ⊆ A k) : ∀ k, T k ⊆ B k := by
  induction h with
  | refl => exact hTA
  | step b j hb hs _ ih =>
    apply ih
    intro k x hx
    rw [mem_elim]
    refine ⟨hTA k hx, fun hk => ?_⟩
    rw [hk] at hx
    exact hT b hb j (isSlab_mono hTA hs) x hx

/-- The result of the slab closure does not depend on the order of the eliminations. -/
theorem closure_unique {S : Finset (Box d)} {A B B' : Alive d} (h : Reach S A B)
    (h' : Reach S A B') (hT : Terminal S B) (hT' : Terminal S B') : B = B' := by
  funext k
  exact Finset.Subset.antisymm (terminal_sub_reach hT h' (reach_sub h) k)
    (terminal_sub_reach hT' h (reach_sub h') k)

/-- The base is covered if and only if the product of the alive sets is covered. -/
theorem covered_iff_closure {S : Finset (Box d)} {A0 A : Alive d} (h : Reach S A0 A) :
    (∀ c, InProd A0 c → Covered S c) ↔ (∀ c, InProd A c → Covered S c) := by
  have hI : Inv S A0 A :=
    reach_inv h ⟨fun _ => Finset.Subset.refl _, fun _ hc hn => absurd hc hn⟩
  constructor
  · intro hall c hc
    exact hall c (fun k => hI.1 k (hc k))
  · intro hall c hc
    by_cases hA : InProd A c
    · exact hall c hA
    · exact hI.2 c hc hA

/-- An empty alive set (`L_k > R_k`) certifies that the base is covered. -/
theorem covered_of_empty {S : Finset (Box d)} {A0 A : Alive d} (h : Reach S A0 A) (k : Fin d)
    (hk : A k = ∅) : ∀ c, InProd A0 c → Covered S c :=
  (covered_iff_closure h).2 fun c hc => by
    have := hc k
    rw [hk] at this
    simp at this

/-- In a terminal state a slab contains no cell of the alive product, so it can be dropped. -/
theorem terminal_slab_disjoint {S : Finset (Box d)} {A : Alive d} {b : Box d} {j : Fin d}
    {c : Fin d → ℤ} (hT : Terminal S A) (hb : b ∈ S) (hs : IsSlab A b j) (hc : InProd A c) :
    ¬ b.Mem c := fun hm => hT b hb j hs (c j) (hc j) (hm j)

/-- Rank of `y` among the alive cells of dimension `k`: `P_k(y) = |A_k ∩ (-∞, y)|`. -/
def pos (A : Alive d) (k : Fin d) (y : ℤ) : ℕ := ((A k).filter (· < y)).card

theorem pos_mono (A : Alive d) (k : Fin d) {y y' : ℤ} (h : y ≤ y') : pos A k y ≤ pos A k y' :=
  Finset.card_le_card fun x hx => by
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, lt_of_lt_of_le hx.2 h⟩

theorem pos_strict {A : Alive d} {k : Fin d} {x y : ℤ} (hx : x ∈ A k) (h : x < y) :
    pos A k x < pos A k y := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset fun z hz => by
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, lt_trans hz.2 h⟩]
  exact ⟨x, Finset.mem_filter.2 ⟨hx, h⟩, fun hm => lt_irrefl _ (Finset.mem_filter.1 hm).2⟩

theorem pos_lt_card {A : Alive d} {k : Fin d} {x : ℤ} (hx : x ∈ A k) : pos A k x < (A k).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
  exact ⟨x, hx, fun hm => lt_irrefl _ (Finset.mem_filter.1 hm).2⟩

theorem le_iff_pos {A : Alive d} {k : Fin d} {x lo : ℤ} (hx : x ∈ A k) :
    lo ≤ x ↔ pos A k lo ≤ pos A k x :=
  ⟨pos_mono A k, fun h => by
    by_contra hc
    push_neg at hc
    exact absurd h (not_le.2 (pos_strict hx hc))⟩

theorem lt_iff_pos {A : Alive d} {k : Fin d} {x hi : ℤ} (hx : x ∈ A k) :
    x < hi ↔ pos A k x < pos A k hi :=
  ⟨pos_strict hx, fun h => by
    by_contra hc
    push_neg at hc
    exact absurd h (not_lt.2 (pos_mono A k hc))⟩

/-- The glued box `∏ k, [P_k(lo k), P_k(hi k))`. -/
def glue (A : Alive d) (b : Box d) : Box d :=
  ⟨fun k => (pos A k (b.lo k) : ℤ), fun k => (pos A k (b.hi k) : ℤ)⟩

/-- The glued cell. -/
def gcell (A : Alive d) (c : Fin d → ℤ) : Fin d → ℤ := fun k => (pos A k (c k) : ℤ)

/-- The new base `∏ k, [0, |A_k|)`. -/
def GBase (A : Alive d) (e : Fin d → ℤ) : Prop := ∀ k, 0 ≤ e k ∧ e k < (A k).card

theorem mem_glue {A : Alive d} {b : Box d} {c : Fin d → ℤ} (hc : InProd A c) :
    b.Mem c ↔ (glue A b).Mem (gcell A c) := by
  simp only [Box.Mem, glue, gcell, Nat.cast_le, Nat.cast_lt]
  exact forall_congr' fun k => and_congr (le_iff_pos (hc k)) (lt_iff_pos (hc k))

theorem pos_surj (A : Alive d) (k : Fin d) (m : ℕ) (hm : m < (A k).card) :
    ∃ x ∈ A k, pos A k x = m := by
  obtain ⟨x, hx, he⟩ := Finset.surj_on_of_inj_on_of_card_le (s := A k)
    (t := Finset.range (A k).card) (fun x _ => pos A k x)
    (fun x hx => Finset.mem_range.2 (pos_lt_card hx))
    (fun x y hx hy hxy => by
      rcases lt_trichotomy x y with h | h | h
      · exact absurd hxy (ne_of_lt (pos_strict hx h))
      · exact h
      · exact absurd hxy (ne_of_gt (pos_strict hy h)))
    (by simp) m (Finset.mem_range.2 hm)
  exact ⟨x, hx, he.symm⟩

/-- The gluing map is onto the new base. -/
theorem gcell_surj (A : Alive d) (e : Fin d → ℤ) (he : GBase A e) :
    ∃ c, InProd A c ∧ gcell A c = e := by
  have : ∀ k, ∃ x ∈ A k, (pos A k x : ℤ) = e k := fun k => by
    have h1 := he k
    have h2 := Int.toNat_of_nonneg h1.1
    obtain ⟨x, hx, hp⟩ := pos_surj A k (e k).toNat (by omega)
    exact ⟨x, hx, by rw [hp]; exact h2⟩
  choose c hc hce using this
  exact ⟨c, hc, funext hce⟩

/-- Gluing preserves coverage. -/
theorem glue_covered_iff (S : Finset (Box d)) (A : Alive d) :
    (∀ c, InProd A c → Covered S c) ↔ (∀ e, GBase A e → ∃ b ∈ S, (glue A b).Mem e) := by
  constructor
  · intro h e he
    obtain ⟨c, hc, rfl⟩ := gcell_surj A e he
    obtain ⟨b, hb, hm⟩ := h c hc
    exact ⟨b, hb, (mem_glue hc).1 hm⟩
  · intro h c hc
    obtain ⟨b, hb, hm⟩ := h (gcell A c) fun k =>
      ⟨Nat.cast_nonneg _, by simp only [gcell]; exact_mod_cast pos_lt_card (hc k)⟩
    exact ⟨b, hb, (mem_glue hc).2 hm⟩

/-- **Theorem 1 (correctness).** After any sequence of slab eliminations from the base `A0`, the
base is covered if and only if the glued instance covers its new base. -/
theorem slab_closure_correct {S : Finset (Box d)} {A0 A : Alive d} (h : Reach S A0 A) :
    (∀ c, InProd A0 c → Covered S c) ↔ (∀ e, GBase A e → ∃ b ∈ S, (glue A b).Mem e) :=
  (covered_iff_closure h).trans (glue_covered_iff S A)

/-- **Theorem 1 (no slab is left).** In a terminal state, a glued box that covers every dimension
of the new base except `j` is empty in dimension `j`. -/
theorem no_slab_left {S : Finset (Box d)} {A : Alive d} {b : Box d} {j : Fin d}
    (hT : Terminal S A) (hb : b ∈ S)
    (hcov : ∀ k, k ≠ j → pos A k (b.lo k) = 0 ∧ (A k).card ≤ pos A k (b.hi k)) :
    pos A j (b.hi j) ≤ pos A j (b.lo j) := by
  have hs : IsSlab A b j := fun k hk x hx => by
    obtain ⟨h0, h1⟩ := hcov k hk
    exact ⟨(le_iff_pos hx).2 (by rw [h0]; exact Nat.zero_le _),
      (lt_iff_pos hx).2 (lt_of_lt_of_le (pos_lt_card hx) h1)⟩
  apply Finset.card_le_card
  intro x hx
  rw [Finset.mem_filter] at hx ⊢
  refine ⟨hx.1, ?_⟩
  by_contra hc
  push_neg at hc
  exact hT b hb j hs x hx.1 ⟨hc, hx.2⟩

/-- A one-dimensional example. -/
def exBox : Box 1 := ⟨fun _ => 0, fun _ => 1⟩

def exA0 : Alive 1 := fun _ => {0}

theorem example_covered : ∀ c, InProd exA0 c → Covered {exBox} c := by
  intro c hc
  refine ⟨exBox, Finset.mem_singleton_self _, fun k => ?_⟩
  have := hc k
  simp only [exA0, Finset.mem_singleton] at this
  simp [exBox, this]

theorem example_not_covered : ¬ ∀ c, InProd exA0 c → Covered (∅ : Finset (Box 1)) c := by
  intro h
  obtain ⟨b, hb, _⟩ := h (fun _ => 0) (fun k => by simp [exA0])
  simp at hb

/-- The closure runs a non-trivial elimination, ends in a terminal state, and empties the alive
set. -/
theorem example_reach : Reach {exBox} exA0 (elim exA0 exBox 0) ∧
    Terminal {exBox} (elim exA0 exBox 0) ∧ elim exA0 exBox 0 0 = ∅ := by
  have he : ∀ j : Fin 1, elim exA0 exBox 0 j = ∅ := by
    intro j
    fin_cases j
    simp [elim, exA0, exBox]
  refine ⟨Reach.step exBox 0 (Finset.mem_singleton_self _)
    (fun k hk => absurd (Subsingleton.elim k 0) hk) (Reach.refl _), ?_, he 0⟩
  intro b _ j _ x hx
  rw [he j] at hx
  simp at hx

end Closure

/-! ## Lemma 2: create step -/

/-- Weight `h^((i+j)/d)` of a face orthogonal to the axes `i` and `j`. -/
noncomputable def faceWt (h : ℝ) (d i j : ℕ) : ℝ := h ^ (((i + j : ℕ) : ℝ) / d)

/-- Renaming the axes cyclically sends a face orthogonal to the axes `1, j` to the axes
`j - 1, d`, which multiplies its weight by `h^((d-2)/d)`. -/
theorem rename_axis1 {h : ℝ} (hh : 0 < h) {d j : ℕ} (hj : 2 ≤ j) :
    faceWt h d (j - 1) d = faceWt h d 1 j * h ^ (((d : ℝ) - 2) / d) := by
  unfold faceWt
  rw [← Real.rpow_add hh]
  congr 1
  rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_add]
  push_cast
  ring

/-- Every other face moves to the axes `i - 1, j - 1`, which multiplies its weight by
`h^(-2/d)`. -/
theorem rename_other {h : ℝ} (hh : 0 < h) {d i j : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) :
    faceWt h d (i - 1) (j - 1) = faceWt h d i j * h ^ ((-2 : ℝ) / d) := by
  unfold faceWt
  rw [← Real.rpow_add hh]
  congr 1
  rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_add]
  push_cast
  ring

/-- The weight bound of Lemma 2: `(W/h) h^((d-2)/d) + (w - W) h^(-2/d) = w/h^(2/d)`. -/
theorem create_bound {h : ℝ} (hh : 0 < h) {d : ℕ} (hd : 0 < d) {Wk Ok W w : ℝ}
    (hW : Wk ≤ W / h) (hO : Ok ≤ w - W) :
    Wk * h ^ (((d : ℝ) - 2) / d) + Ok * h ^ ((-2 : ℝ) / d) ≤ w * h ^ ((-2 : ℝ) / d) := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  have e : h ^ (((d : ℝ) - 2) / d) = h * h ^ ((-2 : ℝ) / d) := by
    rw [show ((d : ℝ) - 2) / d = 1 + (-2 : ℝ) / d by rw [one_add_div hd']; ring,
      Real.rpow_add hh, Real.rpow_one]
  rw [e]
  have hp : 0 ≤ h ^ ((-2 : ℝ) / d) := Real.rpow_nonneg hh.le _
  have h1 : Wk * h ≤ W := by rwa [le_div_iff₀ hh] at hW
  nlinarith [mul_le_mul_of_nonneg_right h1 hp, mul_le_mul_of_nonneg_right hO hp]

/-- **Lemma 2 (weight shrink).** A piece `Fk` of the faces `F` in which the faces orthogonal to
axis 1 weigh at most `W/h` has, after renaming, weight at most `w(F)/h^(2/d)`. -/
theorem create_bound_sum {ι : Type*} (F Fk : Finset ι) (hsub : Fk ⊆ F) (ax1 : ι → Prop)
    [DecidablePred ax1] (wt wt' : ι → ℝ) (hnn : ∀ x, 0 ≤ wt x) {h : ℝ} (hh : 0 < h) {d : ℕ}
    (hd : 0 < d) (h1 : ∀ x, ax1 x → wt' x = wt x * h ^ (((d : ℝ) - 2) / d))
    (h2 : ∀ x, ¬ ax1 x → wt' x ≤ wt x * h ^ ((-2 : ℝ) / d))
    (hpiece : ∑ x ∈ Fk.filter ax1, wt x ≤ (∑ x ∈ F.filter ax1, wt x) / h) :
    ∑ x ∈ Fk, wt' x ≤ (∑ x ∈ F, wt x) * h ^ ((-2 : ℝ) / d) := by
  rw [← Finset.sum_filter_add_sum_filter_not Fk ax1]
  have eA : ∑ x ∈ Fk.filter ax1, wt' x =
      (∑ x ∈ Fk.filter ax1, wt x) * h ^ (((d : ℝ) - 2) / d) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx => h1 x (Finset.mem_filter.1 hx).2
  have eB : ∑ x ∈ Fk.filter (fun x => ¬ ax1 x), wt' x ≤
      (∑ x ∈ F.filter (fun x => ¬ ax1 x), wt x) * h ^ ((-2 : ℝ) / d) := by
    calc _ ≤ ∑ x ∈ Fk.filter (fun x => ¬ ax1 x), wt x * h ^ ((-2 : ℝ) / d) :=
          Finset.sum_le_sum fun x hx => h2 x (Finset.mem_filter.1 hx).2
      _ = (∑ x ∈ Fk.filter (fun x => ¬ ax1 x), wt x) * h ^ ((-2 : ℝ) / d) := by
          rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hsub)
            fun x _ _ => hnn x) (Real.rpow_nonneg hh.le _)
  rw [eA]
  have hsplit := Finset.sum_filter_add_sum_filter_not F ax1 wt
  calc _ ≤ (∑ x ∈ Fk.filter ax1, wt x) * h ^ (((d : ℝ) - 2) / d) +
        (∑ x ∈ F.filter (fun x => ¬ ax1 x), wt x) * h ^ ((-2 : ℝ) / d) := by linarith
    _ ≤ _ := create_bound hh hd hpiece (by linarith)

/-- Every face weighs at least 1. -/
theorem faceWt_ge_one {h : ℝ} (hh : 1 ≤ h) (d i j : ℕ) : 1 ≤ faceWt h d i j :=
  Real.one_le_rpow hh (by positivity)

/-- Every face weighs at most `h²`. -/
theorem faceWt_le_sq {h : ℝ} (hh : 1 ≤ h) {d i j : ℕ} (hd : 0 < d) (hij : i + j ≤ 2 * d) :
    faceWt h d i j ≤ h ^ 2 := by
  unfold faceWt
  rw [← Real.rpow_natCast h 2]
  apply Real.rpow_le_rpow_of_exponent_le hh
  rw [div_le_iff₀ (by exact_mod_cast hd)]
  have : ((i + j : ℕ) : ℝ) ≤ ((2 * d : ℕ) : ℝ) := by exact_mod_cast hij
  push_cast at this ⊢
  linarith

/-- A simplified instance has at most `w(a)` boxes. -/
theorem card_le_weight {ι : Type*} (S : Finset ι) (w : ι → ℝ) (h : ∀ b ∈ S, 1 ≤ w b) :
    (S.card : ℝ) ≤ ∑ b ∈ S, w b := by
  have := Finset.card_nsmul_le_sum S w 1 h
  simpa using this

/-- A box has `4 · C(d, 2) = 2d(d - 1)` faces of dimension `d - 2`. -/
theorem face_count (d : ℕ) : 4 * d.choose 2 = 2 * d * (d - 1) := by
  rw [Nat.choose_two_right]
  obtain ⟨r, hr⟩ := Nat.even_mul_pred_self d
  have e : 2 * d * (d - 1) = 2 * (d * (d - 1)) := by ring
  rw [e, hr]
  omega

/-- The initial weight is at most `2d(d - 1) h² n`. -/
theorem weight_le_init {ι κ : Type*} (S : Finset ι) (faces : ι → Finset κ) (wt : ι → κ → ℝ)
    {h : ℝ} {d : ℕ} (hf : ∀ b ∈ S, (faces b).card ≤ 2 * d * (d - 1))
    (hw : ∀ b ∈ S, ∀ f ∈ faces b, wt b f ≤ h ^ 2) :
    ∑ b ∈ S, ∑ f ∈ faces b, wt b f ≤ ((2 * d * (d - 1) : ℕ) : ℝ) * h ^ 2 * S.card := by
  have hh : 0 ≤ h ^ 2 := sq_nonneg h
  have inner : ∀ b ∈ S, ∑ f ∈ faces b, wt b f ≤ ((2 * d * (d - 1) : ℕ) : ℝ) * h ^ 2 := by
    intro b hb
    calc _ ≤ (faces b).card • h ^ 2 := Finset.sum_le_card_nsmul _ _ _ (hw b hb)
      _ = ((faces b).card : ℝ) * h ^ 2 := by rw [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hf b hb) hh
  calc _ ≤ S.card • (((2 * d * (d - 1) : ℕ) : ℝ) * h ^ 2) := Finset.sum_le_card_nsmul _ _ _ inner
    _ = _ := by rw [nsmul_eq_mul]; ring

/-! ## Theorem 3: exponent and recursion -/

/-- The exponent `α(h) = log(c√h) / log(h^(2/d))`. -/
noncomputable def alpha (c h d : ℝ) : ℝ := Real.log (c * Real.sqrt h) / Real.log (h ^ (2 / d))

theorem alpha_eq {c h d : ℝ} (hc : 0 < c) (hh : 1 < h) (hd : 0 < d) :
    alpha c h d = d / 4 + d / 2 * Real.log c / Real.log h := by
  have hl : 0 < Real.log h := Real.log_pos hh
  unfold alpha
  rw [Real.log_mul hc.ne' (Real.sqrt_pos.2 (by linarith)).ne', Real.log_sqrt (by linarith),
    Real.log_rpow (by linarith)]
  field_simp
  ring

/-- For `d < 4` and `h > c^(2d/(4-d))`, the exponent is below 1. -/
theorem alpha_lt_one {c h d : ℝ} (hc : 0 < c) (hh : 1 < h) (hd : 0 < d) (hd4 : d < 4)
    (hch : c ^ (2 * d / (4 - d)) < h) : alpha c h d < 1 := by
  rw [alpha_eq hc hh hd]
  have hl : 0 < Real.log h := Real.log_pos hh
  have h4 : 0 < 4 - d := by linarith
  have key : 2 * d / (4 - d) * Real.log c < Real.log h := by
    rw [← Real.log_rpow hc]
    exact Real.log_lt_log (Real.rpow_pos_of_pos hc _) hch
  rw [show 2 * d / (4 - d) * Real.log c = 2 * d * Real.log c / (4 - d) by ring,
    div_lt_iff₀ h4] at key
  have : d / 2 * Real.log c / Real.log h < 1 - d / 4 := by
    rw [div_lt_iff₀ hl]
    nlinarith
  linarith

/-- For `h ≥ c^(d/(2ε))`, the exponent is at most `d/4 + ε`. -/
theorem alpha_le {c h d ε : ℝ} (hc : 0 < c) (hh : 1 < h) (hd : 0 < d) (hε : 0 < ε)
    (hch : c ^ (d / (2 * ε)) ≤ h) : alpha c h d ≤ d / 4 + ε := by
  rw [alpha_eq hc hh hd]
  have hl : 0 < Real.log h := Real.log_pos hh
  have key : d / (2 * ε) * Real.log c ≤ Real.log h := by
    rw [← Real.log_rpow hc]
    exact Real.log_le_log (Real.rpow_pos_of_pos hc _) hch
  rw [show d / (2 * ε) * Real.log c = d * Real.log c / (2 * ε) by ring,
    div_le_iff₀ (by linarith)] at key
  have : d / 2 * Real.log c / Real.log h ≤ ε := by
    rw [div_le_iff₀ hl]
    nlinarith
  linarith

/-- Unrolling `T(k+1) ≤ a T(k) + B m^(k+1)` over the levels `ℓ = m^k`. -/
theorem rec_unroll {T : ℕ → ℝ} {a m B : ℝ} (hm : 0 < m) (ha : 0 ≤ a) (h0 : T 0 ≤ B)
    (hs : ∀ k, T (k + 1) ≤ a * T k + B * m ^ (k + 1)) :
    ∀ k, T k ≤ B * m ^ k * ∑ i ∈ Finset.range (k + 1), (a / m) ^ i := by
  intro k
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    rw [Finset.sum_range_succ', pow_zero]
    have e : ∑ i ∈ Finset.range (k + 1), (a / m) ^ (i + 1) =
        a / m * ∑ i ∈ Finset.range (k + 1), (a / m) ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    calc T (k + 1) ≤ a * T k + B * m ^ (k + 1) := hs k
      _ ≤ a * (B * m ^ k * ∑ i ∈ Finset.range (k + 1), (a / m) ^ i) + B * m ^ (k + 1) := by
          gcongr
      _ = B * m ^ (k + 1) * (a / m * ∑ i ∈ Finset.range (k + 1), (a / m) ^ i + 1) := by
          rw [pow_succ]
          field_simp

/-- For `a < m` the recursion is linear in `ℓ = m^k`. -/
theorem rec_linear {T : ℕ → ℝ} {a m B : ℝ} (hm : 0 < m) (ha : 0 ≤ a) (hB : 0 ≤ B) (ham : a < m)
    (h0 : T 0 ≤ B) (hs : ∀ k, T (k + 1) ≤ a * T k + B * m ^ (k + 1)) :
    ∀ k, T k ≤ B / (1 - a / m) * m ^ k := by
  intro k
  have hr0 : 0 ≤ a / m := div_nonneg ha hm.le
  have hr1 : a / m < 1 := (div_lt_one hm).2 ham
  have hS : ∑ i ∈ Finset.range (k + 1), (a / m) ^ i ≤ 1 / (1 - a / m) := by
    rw [le_div_iff₀ (by linarith), geom_sum_mul_neg]
    linarith [pow_nonneg hr0 (k + 1)]
  calc T k ≤ B * m ^ k * ∑ i ∈ Finset.range (k + 1), (a / m) ^ i := rec_unroll hm ha h0 hs k
    _ ≤ B * m ^ k * (1 / (1 - a / m)) :=
        mul_le_mul_of_nonneg_left hS (mul_nonneg hB (pow_nonneg hm.le k))
    _ = B / (1 - a / m) * m ^ k := by ring

/-- `(m^k)^(log a / log m) = a^k`. -/
theorem pow_alpha {a m : ℝ} (ha : 0 < a) (hm : 1 < m) (k : ℕ) :
    ((m ^ k : ℝ)) ^ (Real.log a / Real.log m) = a ^ k := by
  have hm0 : 0 < m := by linarith
  rw [← Real.rpow_natCast m k, ← Real.rpow_mul hm0.le, mul_comm, Real.rpow_mul hm0.le]
  have e : Real.log m * (Real.log a / Real.log m) = Real.log a := by
    rw [mul_div_assoc']
    exact mul_div_cancel_left₀ _ (Real.log_pos hm).ne'
  rw [Real.rpow_def_of_pos hm0, e, Real.exp_log ha, Real.rpow_natCast]

/-- For `a > m` the recursion gives `O(ℓ^(log a / log m))` for `ℓ = m^k`. -/
theorem rec_super {T : ℕ → ℝ} {a m B : ℝ} (hm : 1 < m) (hma : m < a) (hB : 0 ≤ B)
    (h0 : T 0 ≤ B) (hs : ∀ k, T (k + 1) ≤ a * T k + B * m ^ (k + 1)) :
    ∀ k, T k ≤ B * (a / m) / (a / m - 1) * ((m ^ k : ℝ)) ^ (Real.log a / Real.log m) := by
  intro k
  have hm0 : 0 < m := by linarith
  have ha0 : 0 < a := by linarith
  have hr : 1 < a / m := (one_lt_div hm0).2 hma
  rw [pow_alpha ha0 hm k]
  have hS : ∑ i ∈ Finset.range (k + 1), (a / m) ^ i ≤ (a / m) ^ (k + 1) / (a / m - 1) := by
    rw [le_div_iff₀ (by linarith), geom_sum_mul]
    linarith
  calc T k ≤ B * m ^ k * ∑ i ∈ Finset.range (k + 1), (a / m) ^ i := rec_unroll hm0 ha0.le h0 hs k
    _ ≤ B * m ^ k * ((a / m) ^ (k + 1) / (a / m - 1)) :=
        mul_le_mul_of_nonneg_left hS (mul_nonneg hB (pow_nonneg hm0.le k))
    _ = B * (a / m) / (a / m - 1) * a ^ k := by
        rw [pow_succ, div_pow]
        field_simp

/-! ## Theorem 7: subpolynomial overhead -/

theorem ceil_le_two_mul {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉ : ℝ) ≤ 2 * x := by
  have := Int.ceil_lt_add_one x
  linarith

/-- One level with `h = 2^H`, `H ≥ √(log ℓ)`:
`log ℓ' ≤ log ℓ - (2/d)√(log ℓ) + 1` for `ℓ' = ⌈ℓ/h^(2/d)⌉`. -/
theorem budget_log_step {ℓ H d : ℝ} (hd : 0 < d) (hℓ : 0 < ℓ)
    (hH : Real.sqrt (Real.logb 2 ℓ) ≤ H) (hx : 1 ≤ ℓ / ((2 : ℝ) ^ H) ^ (2 / d)) :
    Real.logb 2 (⌈ℓ / ((2 : ℝ) ^ H) ^ (2 / d)⌉ : ℝ) ≤
      Real.logb 2 ℓ - 2 / d * Real.sqrt (Real.logb 2 ℓ) + 1 := by
  set m := ((2 : ℝ) ^ H) ^ (2 / d) with hm
  have hm0 : 0 < m := by positivity
  have hmlog : Real.logb 2 m = H * (2 / d) := by
    rw [hm, ← Real.rpow_mul (by norm_num), Real.logb_rpow (by norm_num) (by norm_num)]
  have hc : (⌈ℓ / m⌉ : ℝ) ≤ 2 * (ℓ / m) := ceil_le_two_mul hx
  have hcpos : 0 < (⌈ℓ / m⌉ : ℝ) := by linarith [Int.le_ceil (ℓ / m)]
  have hq : 0 < ℓ / m := div_pos hℓ hm0
  have h2 := mul_le_mul_of_nonneg_left hH (div_pos two_pos hd).le
  calc Real.logb 2 (⌈ℓ / m⌉ : ℝ) ≤ Real.logb 2 (2 * (ℓ / m)) :=
        Real.logb_le_logb_of_le (by norm_num) hcpos hc
    _ = 1 + Real.logb 2 ℓ - H * (2 / d) := by
        rw [Real.logb_mul (by norm_num) hq.ne', Real.logb_self_eq_one (by norm_num),
          Real.logb_div hℓ.ne' hm0.ne', hmlog]
        ring
    _ ≤ _ := by linarith

/-- While `log ℓ ≥ d²`, the square root of `log ℓ` drops by at least `1/(2d)` per level. -/
theorem sqrt_drop {d x y : ℝ} (hd : 1 ≤ d) (hx : d ^ 2 ≤ x) (hy0 : 0 ≤ y)
    (hy : y ≤ x - 2 / d * Real.sqrt x + 1) : Real.sqrt y ≤ Real.sqrt x - 1 / (2 * d) := by
  have hd0 : 0 < d := by linarith
  have hsd : d ≤ Real.sqrt x := by
    have := Real.sqrt_le_sqrt hx
    rwa [Real.sqrt_sq hd0.le] at this
  have hss : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by nlinarith)
  have ht : 1 ≤ Real.sqrt x / d := (le_div_iff₀ hd0).2 (by linarith)
  have he : 1 / (2 * d) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hnn : 0 ≤ Real.sqrt x - 1 / (2 * d) := by linarith
  have e1 : 2 / d * Real.sqrt x = 2 * (Real.sqrt x / d) := by ring
  have e2 : (Real.sqrt x - 1 / (2 * d)) ^ 2 =
      Real.sqrt x ^ 2 - Real.sqrt x / d + (1 / (2 * d)) ^ 2 := by
    field_simp
    ring
  calc Real.sqrt y ≤ Real.sqrt ((Real.sqrt x - 1 / (2 * d)) ^ 2) := by
        apply Real.sqrt_le_sqrt
        rw [e2]
        nlinarith [sq_nonneg (1 / (2 * d))]
    _ = Real.sqrt x - 1 / (2 * d) := Real.sqrt_sq hnn

/-- Along a branch with `log ℓ_i ≥ d²`, `√(log ℓ_i) ≤ √(log ℓ_0) - i/(2d)`. -/
theorem depth_bound {d : ℝ} (hd : 1 ≤ d) (L : ℕ → ℝ) (hL : ∀ i, 0 ≤ L i)
    (hstep : ∀ i, d ^ 2 ≤ L i → L (i + 1) ≤ L i - 2 / d * Real.sqrt (L i) + 1) :
    ∀ i, (∀ j < i, d ^ 2 ≤ L j) → Real.sqrt (L i) ≤ Real.sqrt (L 0) - i / (2 * d) := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hj
    have h1 := ih fun j hj' => hj j (by omega)
    have h2 := sqrt_drop hd (hj i (by omega)) (hL (i + 1)) (hstep i (hj i (by omega)))
    have : ((i + 1 : ℕ) : ℝ) / (2 * d) = i / (2 * d) + 1 / (2 * d) := by push_cast; ring
    rw [this]
    linarith

/-- The first phase has at most `2d√(log ℓ_0)` levels. -/
theorem depth_count {d : ℝ} (hd : 1 ≤ d) (L : ℕ → ℝ) (hL : ∀ i, 0 ≤ L i)
    (hstep : ∀ i, d ^ 2 ≤ L i → L (i + 1) ≤ L i - 2 / d * Real.sqrt (L i) + 1) (i : ℕ)
    (hj : ∀ j < i, d ^ 2 ≤ L j) : (i : ℝ) ≤ 2 * d * Real.sqrt (L 0) := by
  have h := depth_bound hd L hL hstep i hj
  have h0 := Real.sqrt_nonneg (L i)
  have hd0 : 0 < 2 * d := by linarith
  have : (i : ℝ) / (2 * d) ≤ Real.sqrt (L 0) := by linarith
  rw [div_le_iff₀ hd0] at this
  linarith

/-- `ℓ_i ≤ 2^i ℓ_0 / ∏_{j<i} g_j` from `ℓ_{j+1} ≤ 2 ℓ_j / g_j`. -/
theorem budget_prod {ℓ g : ℕ → ℝ} (hg : ∀ i, 0 < g i) (hstep : ∀ i, ℓ (i + 1) ≤ 2 * ℓ i / g i) :
    ∀ i, ℓ i ≤ 2 ^ i * ℓ 0 / ∏ j ∈ Finset.range i, g j := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.prod_range_succ, pow_succ]
    calc ℓ (i + 1) ≤ 2 * ℓ i / g i := hstep i
      _ ≤ 2 * (2 ^ i * ℓ 0 / ∏ j ∈ Finset.range i, g j) / g i :=
          (div_le_div_iff_of_pos_right (hg i)).2 (by linarith)
      _ = _ := by ring

/-- `∏_{j<i} √h_j ≤ Q^(d/4)` whenever `∏_{j<i} h_j^(2/d) ≤ Q`. -/
theorem prod_sqrt_bound {d : ℝ} (hd : 0 < d) {h : ℕ → ℝ} (hh : ∀ j, 0 ≤ h j) (i : ℕ) {Q : ℝ}
    (hQ : ∏ j ∈ Finset.range i, h j ^ (2 / d) ≤ Q) :
    ∏ j ∈ Finset.range i, Real.sqrt (h j) ≤ Q ^ (d / 4) := by
  have e : ∀ j, Real.sqrt (h j) = (h j ^ (2 / d)) ^ (d / 4) := fun j => by
    rw [← Real.rpow_mul (hh j), Real.sqrt_eq_rpow]
    congr 1
    field_simp
    ring
  rw [Finset.prod_congr rfl fun j _ => e j,
    Real.finsetProd_rpow _ _ fun j _ => Real.rpow_nonneg (hh j) _]
  exact Real.rpow_le_rpow (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hh j) _) hQ
    (div_pos hd (by norm_num)).le

/-- The cost of level `i`, `c^i 2^(id/4) ℓ_0^(d/4) ℓ_i^(1-d/4) h_i`, is at most
`(2^(d/4) c)^i ℓ_0^(d/4) h_0` for `d ≥ 4`. -/
theorem level_cost {c d ℓ0 ℓi hi h0 : ℝ} (i : ℕ) (hc : 0 ≤ c) (hd : 4 ≤ d) (hℓ0 : 0 ≤ ℓ0)
    (hℓi : 1 ≤ ℓi) (hhi : 0 ≤ hi) (hh : hi ≤ h0) :
    c ^ i * ((2 : ℝ) ^ (d / 4)) ^ i * ℓ0 ^ (d / 4) * ℓi ^ (1 - d / 4) * hi ≤
      ((2 : ℝ) ^ (d / 4) * c) ^ i * ℓ0 ^ (d / 4) * h0 := by
  have h1 : ℓi ^ (1 - d / 4) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hℓi (by linarith)
  have hA : 0 ≤ c ^ i * ((2 : ℝ) ^ (d / 4)) ^ i * ℓ0 ^ (d / 4) :=
    mul_nonneg (mul_nonneg (pow_nonneg hc i) (pow_nonneg (by positivity) i))
      (Real.rpow_nonneg hℓ0 _)
  calc _ ≤ c ^ i * ((2 : ℝ) ^ (d / 4)) ^ i * ℓ0 ^ (d / 4) * 1 * h0 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hA) hh hhi (by linarith)
    _ = _ := by ring

/-- With depth `D ≤ a√L + b`, the factor `q^D` is `2^(O(√L))`. -/
theorem overhead_shape {q a b L : ℝ} (hq : 1 ≤ q) (D : ℕ) (hD : (D : ℝ) ≤ a * Real.sqrt L + b) :
    q ^ D ≤ (2 : ℝ) ^ (Real.logb 2 q * (a * Real.sqrt L + b)) := by
  have hq0 : 0 < q := by linarith
  have hl : 0 ≤ Real.logb 2 q := Real.logb_nonneg (by norm_num) hq
  calc q ^ D = (2 : ℝ) ^ (Real.logb 2 q * D) := by
        rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hq0,
          Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hD hl)

/-- A smaller base gives smaller face weights, since all exponents are positive. -/
theorem weight_base_mono {h' h e : ℝ} (h1 : 0 ≤ h') (hle : h' ≤ h) (he : 0 ≤ e) :
    h' ^ e ≤ h ^ e := Real.rpow_le_rpow h1 hle he

/-! ## Remark 4: padding -/

/-- A face orthogonal to the axes `d - 1` and `d` weighs `h^(2 - 1/d)`. -/
theorem heavy_face {h : ℝ} {d : ℕ} (hd : 1 ≤ d) : faceWt h d (d - 1) d = h ^ (2 - 1 / (d : ℝ)) := by
  unfold faceWt
  congr 1
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [Nat.cast_add, Nat.cast_sub hd]
  push_cast
  field_simp
  ring

/-- If `n` boxes carry weight at least `n h^(2-1/d)` and `w ≤ κ n`, then `κ ≥ h^(2-1/d)`. -/
theorem kappa_ge {n κ w H : ℝ} (hn : 0 < n) (hw : n * H ≤ w) (hκ : w ≤ κ * n) : H ≤ κ := by
  by_contra hc
  push_neg at hc
  nlinarith

/-- For `d ≥ 2`, `h > 1` and `κ ≥ h^(2-1/d)`, the shrink factor `h^(2/d)/κ` is below 1. -/
theorem shrink_lt_one {h κ : ℝ} {d : ℕ} (hd : 2 ≤ d) (hh : 1 < h)
    (hκ : h ^ (2 - 1 / (d : ℝ)) ≤ κ) : h ^ (2 / (d : ℝ)) / κ < 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have he : 2 / (d : ℝ) < 2 - 1 / d := by
    rw [lt_sub_iff_add_lt, ← add_div, div_lt_iff₀ (by linarith)]
    linarith
  have h1 : h ^ (2 / (d : ℝ)) < h ^ (2 - 1 / (d : ℝ)) := Real.rpow_lt_rpow_of_exponent_lt hh he
  have hκ0 : 0 < κ := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hκ
  rw [div_lt_one hκ0]
  linarith

/-- The repaired budget shrinks: `⌈ℓ/m⌉ < ℓ` for `m > 1` and `ℓ > m/(m-1)`. -/
theorem budget_lt {ℓ m : ℝ} (hm : 1 < m) (hℓ : m / (m - 1) < ℓ) : (⌈ℓ / m⌉ : ℝ) < ℓ := by
  have hm0 : 0 < m := by linarith
  have h1 : m < ℓ * (m - 1) := (div_lt_iff₀ (by linarith)).1 hℓ
  have h2 : ℓ / m + 1 < ℓ := by
    rw [div_add_one hm0.ne', div_lt_iff₀ hm0]
    nlinarith
  linarith [Int.ceil_lt_add_one (ℓ / m)]

/-- The invariant `w ≤ ℓ` passes to the child budget `⌈ℓ/m⌉`. -/
theorem child_budget {w' w ℓ m : ℝ} (hw' : w' ≤ w) (hw : w ≤ ℓ / m) : w' ≤ (⌈ℓ / m⌉ : ℝ) :=
  hw'.trans (hw.trans (Int.le_ceil _))

/-! ## Theorem 5: Surjectivity embedding -/

/-- A half-open box in `ℝ^d`. -/
structure RBox (d : ℕ) where
  lo : Fin d → ℝ
  hi : Fin d → ℝ

def RBox.Mem {d : ℕ} (b : RBox d) (x : Fin d → ℝ) : Prop := ∀ k, b.lo k ≤ x k ∧ x k < b.hi k

/-- The base `Γ` is covered by the boxes `B i`. -/
def RCovered {d N : ℕ} (Γ : RBox d) (B : Fin N → RBox d) : Prop :=
  ∀ x, Γ.Mem x → ∃ i, (B i).Mem x

/-- `Γ = [1, n+1)` in dimension `k0` and `[0, 1)` in the others. -/
def embBase {d : ℕ} (k0 : Fin d) (n : ℕ) : RBox d :=
  ⟨fun k => if k = k0 then 1 else 0, fun k => if k = k0 then (n : ℝ) + 1 else 1⟩

/-- The box of value `v`: `[v+1, v+2)` in dimension `k0` and `[0, 1)` in the others. -/
def embBox {d n : ℕ} (k0 : Fin d) (v : Fin n) : RBox d :=
  ⟨fun k => if k = k0 then ((v : ℕ) : ℝ) + 1 else 0,
    fun k => if k = k0 then ((v : ℕ) : ℝ) + 2 else 1⟩

/-- **Theorem 5 (embedding).** The base is covered if and only if `f` is surjective. -/
theorem covered_iff_surjective {d N n : ℕ} (k0 : Fin d) (f : Fin N → Fin n) :
    RCovered (embBase k0 n) (fun i => embBox k0 (f i)) ↔ Function.Surjective f := by
  constructor
  · intro hc v
    have hv : ((v : ℕ) : ℝ) < n := by exact_mod_cast v.isLt
    have hv0 : (0 : ℝ) ≤ (v : ℕ) := Nat.cast_nonneg _
    obtain ⟨i, hi⟩ := hc (fun k => if k = k0 then ((v : ℕ) : ℝ) + 1 else 0) fun k => by
      by_cases hk : k = k0
      · rw [hk]
        simp only [embBase, eq_self_iff_true, if_true]
        constructor <;> linarith
      · simp only [embBase, if_neg hk]
        norm_num
    have := hi k0
    simp only [embBox, eq_self_iff_true, if_true] at this
    obtain ⟨h1, h2⟩ := this
    refine ⟨i, Fin.ext ?_⟩
    have a : ((f i : ℕ) : ℝ) ≤ (v : ℕ) := by linarith
    have b : ((v : ℕ) : ℝ) < (f i : ℕ) + 1 := by linarith
    have a' : (f i : ℕ) ≤ v := by exact_mod_cast a
    have b' : (v : ℕ) < (f i : ℕ) + 1 := by exact_mod_cast b
    omega
  · intro hs x hx
    have h0 := hx k0
    simp only [embBase, eq_self_iff_true, if_true] at h0
    obtain ⟨h1, h2⟩ := h0
    have ht0 : 0 ≤ x k0 := by linarith
    have hf1 : 1 ≤ ⌊x k0⌋₊ := Nat.le_floor (by exact_mod_cast h1)
    have hfn : ⌊x k0⌋₊ < n + 1 := (Nat.floor_lt ht0).2 (by push_cast; exact h2)
    obtain ⟨i, hi⟩ := hs ⟨⌊x k0⌋₊ - 1, by omega⟩
    refine ⟨i, fun k => ?_⟩
    by_cases hk : k = k0
    · rw [hk]
      simp only [embBox, eq_self_iff_true, if_true, hi]
      rw [Nat.cast_sub hf1, Nat.cast_one]
      constructor <;> linarith [Nat.floor_le ht0, Nat.lt_floor_add_one (x k0)]
    · have := hx k
      simp only [embBase, if_neg hk] at this
      simp only [embBox, if_neg hk]
      exact this

/-- The bounded-error quantum query cost `QC N α P` of deciding a property `P` of an oracle string
`Fin N → α` can be simulated through a pointwise map `σ`: one query to `σ ∘ f` costs two queries
to `f` (compute, apply `σ`, uncompute). This is the standard oracle simulation. -/
def SimulationPrinciple (QC : (N : ℕ) → (α : Type) → ((Fin N → α) → Prop) → ℝ) : Prop :=
  ∀ (N : ℕ) (α β : Type) (σ : α → β) (P : (Fin N → β) → Prop),
    QC N α (fun f => P (fun i => σ (f i))) ≤ 2 * QC N β P

/-- Deciding whether `f : [2n-2] → [n]` is surjective needs `Ω(n)` quantum queries
(arXiv:1008.2422, main theorem on the quantum query complexity of Surjectivity). -/
def SurjectivityLB (QC : (N : ℕ) → (α : Type) → ((Fin N → α) → Prop) → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    C * n ≤ QC (2 * n - 2) (Fin n) (fun f => Function.Surjective f)

/-- **Theorem 5.** Coverage with `N = 2n - 2` boxes in `ℝ^d` needs `Ω(N)` box queries. -/
theorem coverage_query_lb {d : ℕ} (k0 : Fin d)
    (QC : (N : ℕ) → (α : Type) → ((Fin N → α) → Prop) → ℝ)
    (hS : SimulationPrinciple QC) (hL : SurjectivityLB QC) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      C * ((2 * n - 2 : ℕ) : ℝ) ≤ QC (2 * n - 2) (RBox d) (fun B => RCovered (embBase k0 n) B) := by
  obtain ⟨C, hC, h⟩ := hL
  refine ⟨C / 4, div_pos hC (by norm_num), fun n hn => ?_⟩
  have e : (fun f : Fin (2 * n - 2) → Fin n =>
      RCovered (embBase k0 n) (fun i => embBox k0 (f i))) = (fun f => Function.Surjective f) := by
    funext f
    exact propext (covered_iff_surjective k0 f)
  have h1 : QC (2 * n - 2) (Fin n) (fun f => Function.Surjective f) ≤
      2 * QC (2 * n - 2) (RBox d) (fun B => RCovered (embBase k0 n) B) := by
    rw [← e]
    exact hS _ _ _ (embBox k0) _
  have h2 := h n hn
  have h3 : ((2 * n - 2 : ℕ) : ℝ) ≤ 2 * n := by
    have : 2 * n - 2 ≤ 2 * n := Nat.sub_le _ _
    exact_mod_cast this
  nlinarith [mul_le_mul_of_nonneg_left h3 hC.le]

/-- A constant map is not surjective, so its instance is not covered. -/
theorem embed_example :
    ¬ RCovered (embBase (0 : Fin 1) 2) (fun _ : Fin 2 => embBox (0 : Fin 1) (0 : Fin 2)) :=
  (covered_iff_surjective (0 : Fin 1) (fun _ : Fin 2 => (0 : Fin 2))).not.2 fun h => by
    obtain ⟨i, hi⟩ := h 1
    simp at hi

/-- The identity is surjective, so its instance is covered. -/
theorem embed_example_covered :
    RCovered (embBase (0 : Fin 1) 2) (fun i : Fin 2 => embBox (0 : Fin 1) i) :=
  (covered_iff_surjective (0 : Fin 1) (fun i : Fin 2 => i)).2 fun v => ⟨v, rfl⟩

/-- The two query hypotheses hold together for the cost `QC N α P = N`. -/
theorem query_hyps_satisfiable :
    SimulationPrinciple (fun N _ _ => (N : ℝ)) ∧ SurjectivityLB (fun N _ _ => (N : ℝ)) := by
  refine ⟨fun N α β σ P => ?_, 1, one_pos, fun n hn => ?_⟩
  · show (N : ℝ) ≤ 2 * N
    linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  · show 1 * (n : ℝ) ≤ ((2 * n - 2 : ℕ) : ℝ)
    have : n ≤ 2 * n - 2 := by omega
    rw [one_mul]
    exact_mod_cast this

end KleeCoverage
