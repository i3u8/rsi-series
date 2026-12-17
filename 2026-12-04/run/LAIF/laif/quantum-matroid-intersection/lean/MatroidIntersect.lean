import Mathlib

/-!
# Combinatorial core of the quantum matroid intersection bounds

Two matroids `M₁, M₂` on a common ground set; `r` is the size of a largest common independent set.

* `exchange_or_iff` (Lemma A): for `S` independent, `b ∉ S` and `∅ ≠ L ⊆ S`, some `c ∈ L` has
  `S - c + b` independent exactly when `S - L + b` is independent.
* `layer_test` (Lemma B, matroid part): for `Y ⊆ S`, `S + b` or some `S - y + b` (`y ∈ Y`) is
  independent exactly when `S - Y + b` is independent.
* Distances in a directed graph (`Walk`, `dist`) with the facts used below.
* `Phase`: a phase with exchange graphs `G τ` after `τ` augmentations, source `s`, sink `t` and
  phase distance `d`. The classical monotonicity of distances under augmentation along shortest
  paths enters as the hypothesis `Phase.F3`.
* `hopeless_mono`, `on_path`, `hopeless_of_forall_next`, `hopeless_last`, `hopeless_after_change`,
  `phase_end`, `phase_end_even`: the dead-end persistence argument of Lemma 3.
* `gtFind_eq_filter`, `gtTests_le`: recursive halving finds all `k` positive elements of a list of
  length `m` with at most `1 + 2 k ⌈log₂ m⌉` tests.
* `phase_bound`, `f2_phase`, `abort_c_ok`: the number of phases is at most `2⌈√r⌉ + 1`, and the abort
  rule (c) never fires in a run without search errors.
* `error_sum_lt`: the failure probabilities `1/(10 j²)` sum to less than `1/5`.
* `lb_indep_iff`, `lb_query_*`, `lb_max`: the instance of Theorem 4 (lower bound).
* Non-vacuity: `exchange_or_iff_holds`, `exchange_or_iff_fails`, `examplePhase_*`,
  `hopeless_can_fail`, `phase_bound_example`, `lb_example`.
-/

namespace MatroidIntersect

open Set

section LemmaA

variable {α : Type*} {M : Matroid α} {S L Y : Set α} {b : α}

/-- Lemma A. If `S` is independent, `b ∉ S` and `L ⊆ S` is nonempty, then some `c ∈ L` has
`S - c + b` independent if and only if `S - L + b` is independent. -/
theorem exchange_or_iff (hS : M.Indep S) (hb : b ∉ S) (hL : L ⊆ S) (hLne : L.Nonempty) :
    (∃ c ∈ L, M.Indep (insert b (S \ {c}))) ↔ M.Indep (insert b (S \ L)) := by
  constructor
  · rintro ⟨c, hc, h⟩
    exact h.subset (insert_subset_insert (diff_subset_diff_right (singleton_subset_iff.2 hc)))
  · intro h
    by_cases hbS : M.Indep (insert b S)
    · obtain ⟨c, hc⟩ := hLne
      exact ⟨c, hc, hbS.subset (insert_subset_insert diff_subset)⟩
    · have hbE : b ∈ M.E := h.subset_ground (mem_insert _ _)
      have hcl : b ∈ M.closure S := by
        by_contra hn
        exact hbS ((hS.insert_indep_iff_of_notMem hb).2 ⟨hbE, hn⟩)
      have hC := hS.fundCircuit_isCircuit hcl hb
      by_contra hno
      push_neg at hno
      apply hC.not_indep
      refine h.subset ?_
      intro x hx
      rcases M.fundCircuit_subset_insert b S hx with rfl | hxS
      · exact mem_insert _ _
      · by_cases hxL : x ∈ L
        · exfalso
          have hxb : b ≠ x := fun h => hb (h ▸ hxS)
          have h1 := (hS.mem_fundCircuit_iff hcl hb).1 hx
          rw [← insert_sdiff_singleton_comm hxb] at h1
          exact hno x hxL h1
        · exact mem_insert_of_mem _ ⟨hxS, hxL⟩

/-- Lemma B, matroid part. For `Y ⊆ S` (possibly empty), `S + b` is independent or some `y ∈ Y`
has `S - y + b` independent, if and only if `S - Y + b` is independent. With `Y` the elements of
`S` at distance at most `2k` from the source in the exchange graph, the left side says that `b` has
distance at most `2k + 1`. -/
theorem layer_test (hS : M.Indep S) (hb : b ∉ S) (hY : Y ⊆ S) :
    (M.Indep (insert b S) ∨ ∃ y ∈ Y, M.Indep (insert b (S \ {y}))) ↔
      M.Indep (insert b (S \ Y)) := by
  rcases Y.eq_empty_or_nonempty with rfl | hne
  · simp
  · rw [← exchange_or_iff hS hb hY hne]
    constructor
    · rintro (h | h)
      · obtain ⟨c, hc⟩ := hne
        exact ⟨c, hc, h.subset (insert_subset_insert diff_subset)⟩
      · exact h
    · exact Or.inr

/-- Both sides of Lemma A hold in the free matroid. -/
theorem exchange_or_iff_holds :
    (Matroid.freeOn (univ : Set ℕ)).Indep {1} ∧ (2 : ℕ) ∉ ({1} : Set ℕ) ∧
      (Matroid.freeOn (univ : Set ℕ)).Indep (insert 2 ({1} \ {1})) := by
  simp

/-- Lemma A has content: with `b` a loop, all its hypotheses hold and both sides are false. -/
theorem exchange_or_iff_fails :
    let M := (Matroid.freeOn ({1} : Set ℕ)).restrict {1, 2}
    M.Indep {1} ∧ (2 : ℕ) ∉ ({1} : Set ℕ) ∧ ¬ M.Indep (insert 2 ({1} \ {1})) ∧
      ¬ ∃ c ∈ ({1} : Set ℕ), M.Indep (insert 2 ({1} \ {c})) := by
  simp

end LemmaA

/-! ## Distances in a directed graph -/

section Dist

variable {V : Type*} {r : V → V → Prop}

/-- `Walk r u v n`: there is a walk with `n` arcs of `r` from `u` to `v`. -/
inductive Walk (r : V → V → Prop) : V → V → ℕ → Prop
  | nil (u : V) : Walk r u u 0
  | cons {u v w : V} {n : ℕ} : r u v → Walk r v w n → Walk r u w (n + 1)

theorem Walk.append {u v w : V} {m n : ℕ} (h1 : Walk r u v m) (h2 : Walk r v w n) :
    Walk r u w (m + n) := by
  induction h1 with
  | nil => simpa using h2
  | cons h _ ih => rw [Nat.add_right_comm]; exact .cons h (ih h2)

open Classical in
/-- The distance from `u` to `v` along arcs of `r`, `⊤` if `v` is not reachable. -/
noncomputable def dist (r : V → V → Prop) (u v : V) : ℕ∞ :=
  if h : ∃ n, Walk r u v n then (Nat.find h : ℕ∞) else ⊤

theorem dist_le {u v : V} {n : ℕ} (h : Walk r u v n) : dist r u v ≤ n := by
  classical
  unfold dist
  rw [dif_pos ⟨n, h⟩]
  exact_mod_cast Nat.find_min' _ h

theorem walk_of_dist_eq {u v : V} {n : ℕ} (h : dist r u v = n) : Walk r u v n := by
  classical
  unfold dist at h
  split_ifs at h with hw
  · have := Nat.find_spec hw
    rwa [Nat.cast_inj.1 h] at this
  · exact absurd h (ENat.top_ne_natCast _)

theorem dist_eq_top {u v : V} (h : ∀ n, ¬ Walk r u v n) : dist r u v = ⊤ := by
  classical
  unfold dist
  rw [dif_neg (by push_neg; exact h)]

theorem dist_eq_of {u v : V} {n : ℕ} (h : Walk r u v n) (hmin : ∀ m < n, ¬ Walk r u v m) :
    dist r u v = n := by
  classical
  unfold dist
  rw [dif_pos ⟨n, h⟩]
  congr 1
  exact le_antisymm (Nat.find_min' _ h) (not_lt.1 fun hlt => hmin _ hlt (Nat.find_spec ⟨n, h⟩))

@[simp] theorem dist_self (u : V) : dist r u u = 0 :=
  nonpos_iff_eq_zero.1 (by simpa using dist_le (Walk.nil (r := r) u))

theorem eq_of_dist_eq_zero {u v : V} (h : dist r u v = 0) : u = v := by
  have hw := walk_of_dist_eq (n := 0) (by simpa using h)
  cases hw
  rfl

theorem dist_triangle (u v w : V) : dist r u w ≤ dist r u v + dist r v w := by
  by_cases h1 : dist r u v = ⊤
  · simp [h1]
  by_cases h2 : dist r v w = ⊤
  · simp [h2]
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h1
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h2
  rw [← hm, ← hn]
  exact_mod_cast dist_le ((walk_of_dist_eq hm.symm).append (walk_of_dist_eq hn.symm))

theorem dist_adj_le {v w : V} (h : r v w) : dist r v w ≤ 1 := by
  simpa using dist_le (Walk.cons h (Walk.nil w))

theorem dist_le_of_adj_right (u : V) {v w : V} (h : r v w) : dist r u w ≤ dist r u v + 1 :=
  (dist_triangle u v w).trans (add_le_add le_rfl (dist_adj_le h))

theorem dist_le_of_adj_left {v w : V} (x : V) (h : r v w) : dist r v x ≤ dist r w x + 1 := by
  rw [add_comm]
  exact (dist_triangle v w x).trans (add_le_add (dist_adj_le h) le_rfl)

theorem exists_adj_of_dist_succ {v t : V} {k : ℕ} (h : dist r v t = (k + 1 : ℕ)) :
    ∃ w, r v w ∧ dist r w t = k := by
  have hw := walk_of_dist_eq h
  cases hw with
  | cons hvw hw' =>
    refine ⟨_, hvw, le_antisymm (dist_le hw') ?_⟩
    have h2 := dist_le_of_adj_left t hvw
    rw [h] at h2
    by_contra hlt
    push_neg at hlt
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hlt)
    rw [← hm] at h2 hlt
    norm_cast at h2 hlt
    omega

end Dist

/-! ## Dead-end persistence (Lemma 3) -/

section Phase

/-- A phase: the exchange graph `G τ` after `τ` augmentations of the phase, the source `s`, the sink
`t`, and the distance `d` from `s` to `t` at the start of the phase. -/
structure Phase (V : Type*) where
  G : ℕ → V → V → Prop
  s : V
  t : V
  d : ℕ

variable {V : Type*} (P : Phase V)

namespace Phase

/-- Distance from the source after `τ` augmentations. -/
noncomputable def ds (τ : ℕ) (v : V) : ℕ∞ := dist (P.G τ) P.s v

/-- Distance to the sink after `τ` augmentations. -/
noncomputable def de (τ : ℕ) (v : V) : ℕ∞ := dist (P.G τ) v P.t

/-- The phase starts at distance `d` from `s` to `t`. -/
def Start : Prop := dist (P.G 0) P.s P.t = P.d

/-- Monotonicity of distances under one augmentation along an `s`-`t` path of length `d`, which is
a shortest path during the phase: `d_{τ+1}(v) ≥ min(d_τ(v), d)` and `e_{τ+1}(v) ≥ min(e_τ(v), d)`.
Classical: arXiv:1911.10765, Lemma 9, with `D = d`. -/
def F3 : Prop :=
  ∀ τ v, min (P.ds τ v) P.d ≤ P.ds (τ + 1) v ∧ min (P.de τ v) P.d ≤ P.de (τ + 1) v

/-- `v` is hopeless after `τ` augmentations: no `s`-`t` path of length at most `d` passes
through `v`. -/
def Hopeless (τ : ℕ) (v : V) : Prop := (P.d : ℕ∞) < P.ds τ v + P.de τ v

end Phase

open Phase

variable {P}

theorem ds_cumul (hF : P.F3) (τ : ℕ) (v : V) : min (P.ds 0 v) P.d ≤ P.ds τ v := by
  induction τ with
  | zero => exact min_le_left _ _
  | succ τ ih => exact (le_min ih (min_le_right _ _)).trans (hF τ v).1

theorem de_cumul (hF : P.F3) (τ : ℕ) (v : V) : min (P.de 0 v) P.d ≤ P.de τ v := by
  induction τ with
  | zero => exact min_le_left _ _
  | succ τ ih => exact (le_min ih (min_le_right _ _)).trans (hF τ v).2

theorem ds_t (hS : P.Start) (hF : P.F3) (τ : ℕ) : (P.d : ℕ∞) ≤ P.ds τ P.t := by
  have := ds_cumul hF τ P.t
  rwa [ds, hS, min_self] at this

/-- The triangle inequality through `v` at time `τ`. -/
theorem d_le_sum (hS : P.Start) (hF : P.F3) (τ : ℕ) (v : V) :
    (P.d : ℕ∞) ≤ P.ds τ v + P.de τ v :=
  (ds_t hS hF τ).trans (dist_triangle _ v _)

/-- Case analysis of an extended natural number. -/
theorem enat_cases (x : ℕ∞) : x = ⊤ ∨ ∃ n : ℕ, x = n := by
  rcases eq_or_ne x ⊤ with h | h
  · exact Or.inl h
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h
    exact Or.inr ⟨n, hn.symm⟩

/-- Closes a goal in which every extended natural number is `⊤` or a cast of a natural number. -/
macro "enat_omega" : tactic => `(tactic| ((try simp only [top_add, add_top, zero_add, add_zero,
    ← Nat.cast_add, Nat.cast_le, Nat.cast_lt, Nat.cast_inj, min_le_iff, le_min_iff, le_top,
    top_le_iff, ENat.natCast_ne_top, ENat.top_ne_natCast, lt_top_iff_ne_top, not_top_lt, ne_eq,
    not_false_eq_true, not_true_eq_false, true_or, or_true, false_or, or_false, Nat.cast_eq_zero,
    true_and, and_true, false_and, and_false, not_lt, not_le] at *) <;> omega))

/-- Lemma 3 (i): a hopeless element other than `s` and `t` stays hopeless after one more
augmentation. -/
theorem hopeless_succ (hF : P.F3) {τ : ℕ} {v : V} (hvs : v ≠ P.s) (hvt : v ≠ P.t)
    (h : P.Hopeless τ v) : P.Hopeless (τ + 1) v := by
  have h1 := (hF τ v).1
  have h2 := (hF τ v).2
  have hs1 : P.ds (τ + 1) v ≠ 0 := fun h0 => hvs (eq_of_dist_eq_zero h0).symm
  have ht1 : P.de (τ + 1) v ≠ 0 := fun h0 => hvt (eq_of_dist_eq_zero h0)
  unfold Hopeless at h ⊢
  clear hvs hvt hF
  generalize P.ds τ v = a at *
  generalize P.de τ v = b at *
  generalize P.ds (τ + 1) v = a' at *
  generalize P.de (τ + 1) v = b' at *
  rcases enat_cases a with rfl | ⟨a, rfl⟩ <;> rcases enat_cases b with rfl | ⟨b, rfl⟩ <;>
  rcases enat_cases a' with rfl | ⟨a', rfl⟩ <;> rcases enat_cases b' with rfl | ⟨b', rfl⟩ <;>
  enat_omega

/-- Lemma 3 (i): hopelessness persists for elements other than `s` and `t`. -/
theorem hopeless_mono (hF : P.F3) {τ τ' : ℕ} {v : V} (hvs : v ≠ P.s) (hvt : v ≠ P.t)
    (hle : τ ≤ τ') (h : P.Hopeless τ v) : P.Hopeless τ' v := by
  induction τ', hle using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact hopeless_succ hF hvs hvt ih

/-- Lemma 3 (ii): the `i`-th element of an `s`-`t` path of length `d` at time `τ` lies in the
layer `L_i` of the phase start and is not hopeless. -/
theorem on_path (hS : P.Start) (hF : P.F3) {τ i : ℕ} {v : V} (hi0 : 0 < i) (hid : i < P.d)
    (hd : P.ds τ v = i) (he : P.de τ v = (P.d - i : ℕ)) :
    P.ds 0 v = i ∧ ¬ P.Hopeless τ v := by
  have h1 := ds_cumul hF τ v
  have h2 := de_cumul hF τ v
  have h3 := d_le_sum hS hF 0 v
  rw [hd] at h1
  rw [he] at h2
  unfold Hopeless
  rw [hd, he]
  clear hd he hF hS
  generalize P.ds 0 v = a at *
  generalize P.de 0 v = b at *
  rcases enat_cases a with rfl | ⟨a, rfl⟩ <;> rcases enat_cases b with rfl | ⟨b, rfl⟩ <;>
  enat_omega

/-- Lemma 3 (iii). Let `v ∈ L_i` with `i + 2 ≤ d`, and suppose that every arc `(v, w)` of the current
exchange graph with `w ∈ L_{i+1}` ends in a hopeless `w`. Then `v` is hopeless. -/
theorem hopeless_of_forall_next (hS : P.Start) (hF : P.F3) {τ i : ℕ} {v : V}
    (hv : P.ds 0 v = i) (hi : i + 2 ≤ P.d)
    (h : ∀ w, P.G τ v w → P.ds 0 w = (i + 1 : ℕ) → P.Hopeless τ w) : P.Hopeless τ v := by
  by_contra hnot
  unfold Hopeless at hnot
  have h1 := ds_cumul hF τ v
  have h2 := de_cumul hF τ v
  have h3 := d_le_sum hS hF 0 v
  have h4 := d_le_sum hS hF τ v
  rw [hv] at h1 h3
  -- the distances of `v` at time `τ` are `i` and `d - i`
  obtain ⟨hdv, hev⟩ : P.ds τ v = i ∧ P.de τ v = ((P.d - i : ℕ) : ℕ∞) := by
    clear h hv
    generalize P.ds τ v = a at *
    generalize P.de τ v = b at *
    generalize P.de 0 v = b0 at *
    rcases enat_cases a with rfl | ⟨a, rfl⟩ <;> rcases enat_cases b with rfl | ⟨b, rfl⟩ <;>
    rcases enat_cases b0 with rfl | ⟨b0, rfl⟩ <;> enat_omega
  -- the first arc of a shortest path from `v` to `t`
  obtain ⟨w, hvw, hew⟩ := exists_adj_of_dist_succ (r := P.G τ) (v := v) (t := P.t)
    (k := P.d - i - 1) (by
      show P.de τ v = _
      rw [hev]
      congr 1
      omega)
  have hew' : P.de τ w = ((P.d - i - 1 : ℕ) : ℕ∞) := hew
  have hdw : P.ds τ w ≤ ((i + 1 : ℕ) : ℕ∞) := by
    have := dist_le_of_adj_right P.s hvw
    push_cast
    rw [← hdv]
    exact this
  have hw0 : P.ds 0 w = ((i + 1 : ℕ) : ℕ∞) := by
    have g1 := ds_cumul hF τ w
    have g2 := de_cumul hF τ w
    have g3 := d_le_sum hS hF 0 w
    have g4 := d_le_sum hS hF τ w
    rw [hew'] at g2 g4
    clear h hv h1 h2 h3 h4 hnot hdv hev hew hew' hvw
    generalize P.ds τ w = a at *
    generalize P.ds 0 w = a0 at *
    generalize P.de 0 w = b0 at *
    rcases enat_cases a with rfl | ⟨a, rfl⟩ <;> rcases enat_cases a0 with rfl | ⟨a0, rfl⟩ <;>
    rcases enat_cases b0 with rfl | ⟨b0, rfl⟩ <;> enat_omega
  have hh := h w hvw hw0
  unfold Hopeless at hh
  rw [hew'] at hh
  clear h hv h1 h2 h3 h4 hnot hdv hev hew hew' hvw hw0
  generalize P.ds τ w = a at *
  rcases enat_cases a with rfl | ⟨a, rfl⟩ <;> enat_omega

/-- Lemma 3 (iii) for the last odd layer: an element `v ≠ t` of `L_{d-1}` without an arc to `t` in
the current exchange graph is hopeless. -/
theorem hopeless_last (hF : P.F3) {τ : ℕ} {v : V} (hd1 : 1 ≤ P.d) (hv : P.ds 0 v = (P.d - 1 : ℕ))
    (hvt : v ≠ P.t) (hno : ¬ P.G τ v P.t) : P.Hopeless τ v := by
  have h1 := ds_cumul hF τ v
  rw [hv] at h1
  have he0 : P.de τ v ≠ 0 := fun h0 => hvt (eq_of_dist_eq_zero h0)
  have he1 : P.de τ v ≠ ((0 + 1 : ℕ) : ℕ∞) := by
    intro h1'
    obtain ⟨w, hvw, hw⟩ := exists_adj_of_dist_succ h1'
    have : w = P.t := eq_of_dist_eq_zero (by simpa using hw)
    exact hno (this ▸ hvw)
  unfold Hopeless
  clear hv hvt hno hF
  generalize P.ds τ v = a at *
  generalize P.de τ v = b at *
  rcases enat_cases a with rfl | ⟨a, rfl⟩ <;> rcases enat_cases b with rfl | ⟨b, rfl⟩ <;>
  enat_omega

/-- An element on a path augmented at time `τ` (position `i`, `i < d`) whose distance from `s`
changes with the augmentation (it changes sides, so the parity of its distance changes) is hopeless
afterwards. -/
theorem hopeless_after_change (hF : P.F3) {τ i : ℕ} {v : V} (hid : i < P.d)
    (hd : P.ds τ v = i) (he : P.de τ v = (P.d - i : ℕ)) (hch : P.ds (τ + 1) v ≠ i) :
    P.Hopeless (τ + 1) v := by
  have h1 := (hF τ v).1
  have h2 := (hF τ v).2
  rw [hd] at h1
  rw [he] at h2
  unfold Hopeless
  clear hd he hF
  generalize P.ds (τ + 1) v = a at *
  generalize P.de (τ + 1) v = b at *
  rcases enat_cases a with rfl | ⟨a, rfl⟩ <;> rcases enat_cases b with rfl | ⟨b, rfl⟩ <;>
  enat_omega

/-- End of a phase (Lemma 3, last step): if every element of `L_1` with an arc from `s` in the
current exchange graph is hopeless, then the distance from `s` to `t` exceeds `d`. -/
theorem phase_end (hS : P.Start) (hF : P.F3) {τ : ℕ} (hd : 2 ≤ P.d)
    (h : ∀ w, P.G τ P.s w → P.ds 0 w = (1 : ℕ) → P.Hopeless τ w) :
    (P.d : ℕ∞) < dist (P.G τ) P.s P.t := by
  have hs : P.ds 0 P.s = ((0 : ℕ) : ℕ∞) := by simp [ds]
  have := hopeless_of_forall_next (i := 0) hS hF hs (by omega) h
  unfold Hopeless at this
  simpa [ds, de] using this

/-- With even `s`-`t` distances (the exchange graph is bipartite between `S` and its complement),
a phase raises the distance by at least `2`. -/
theorem phase_end_even (hS : P.Start) (hF : P.F3) {τ : ℕ} (hd : 2 ≤ P.d) (hev : Even P.d)
    (hpar : ∀ n, Walk (P.G τ) P.s P.t n → Even n)
    (h : ∀ w, P.G τ P.s w → P.ds 0 w = (1 : ℕ) → P.Hopeless τ w) :
    ((P.d + 2 : ℕ) : ℕ∞) ≤ dist (P.G τ) P.s P.t := by
  have hlt := phase_end hS hF hd h
  rcases enat_cases (dist (P.G τ) P.s P.t) with hx | ⟨x, hx⟩
  · simp [hx]
  · have hw := hpar x (walk_of_dist_eq hx)
    rw [hx] at hlt ⊢
    norm_cast at hlt ⊢
    obtain ⟨a, ha⟩ := hev
    obtain ⟨b, hb⟩ := hw
    omega

/-! ### Non-vacuity of the phase lemmas

On the vertices `0, 1, 2` (source `0`, sink `2`), the phase starts with the path `0 → 1 → 2`
(`d = 2`); after one step the arc `1 → 2` is gone. -/

/-- Arcs of the example: `0 → 1 → 2` at time `0`, only `0 → 1` later. -/
def exG (τ : ℕ) (u v : Fin 3) : Prop := (u = 0 ∧ v = 1) ∨ (τ = 0 ∧ u = 1 ∧ v = 2)

/-- The example phase. -/
def examplePhase : Phase (Fin 3) := ⟨exG, 0, 2, 2⟩

/-- At time `0` all walks follow `0 → 1 → 2`. -/
theorem exG0_walk {u v : Fin 3} {n : ℕ} (h : Walk (exG 0) u v n) : v.val = u.val + n := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    rcases h with ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> simp at ih ⊢ <;> omega

/-- Later, no walk reaches `2` from another vertex. -/
theorem exG1_walk {τ : ℕ} (hτ : τ ≠ 0) {u v : Fin 3} {n : ℕ} (h : Walk (exG τ) u v n) :
    v = 2 → u = 2 := by
  induction h with
  | nil => exact id
  | cons h _ ih =>
    intro hv
    rcases h with ⟨-, rfl⟩ | ⟨h0, -, -⟩
    · exact absurd (ih hv) (by decide)
    · exact absurd h0 hτ

/-- Later, walks from `1` stay at `1`. -/
theorem exG1_walk_from1 {τ : ℕ} (hτ : τ ≠ 0) {u v : Fin 3} {n : ℕ} (h : Walk (exG τ) u v n) :
    u = 1 → v = 1 := by
  induction h with
  | nil => exact id
  | cons h _ ih =>
    intro hu
    rcases h with ⟨h0, -⟩ | ⟨h0, -, -⟩
    · exact absurd (hu ▸ h0) (by decide)
    · exact absurd h0 hτ

theorem ex_ds0 (v : Fin 3) : examplePhase.ds 0 v = (v.val : ℕ) := by
  refine dist_eq_of (n := v.val) ?_ ?_
  · fin_cases v
    · exact Walk.nil _
    · exact Walk.cons (Or.inl ⟨rfl, rfl⟩) (Walk.nil _)
    · exact Walk.cons (Or.inl ⟨rfl, rfl⟩) (Walk.cons (Or.inr ⟨rfl, rfl, rfl⟩) (Walk.nil _))
  · intro m hm hw
    have := exG0_walk hw
    simp [examplePhase] at this
    omega

theorem ex_de0 (v : Fin 3) : examplePhase.de 0 v = ((2 - v.val : ℕ) : ℕ∞) := by
  refine dist_eq_of (n := 2 - v.val) ?_ ?_
  · fin_cases v
    · exact Walk.cons (Or.inl ⟨rfl, rfl⟩) (Walk.cons (Or.inr ⟨rfl, rfl, rfl⟩) (Walk.nil _))
    · exact Walk.cons (Or.inr ⟨rfl, rfl, rfl⟩) (Walk.nil _)
    · exact Walk.nil _
  · intro m hm hw
    have := exG0_walk hw
    simp [examplePhase] at this
    omega

theorem ex_de1 {τ : ℕ} (hτ : τ ≠ 0) (v : Fin 3) :
    examplePhase.de τ v = if v = 2 then 0 else ⊤ := by
  split_ifs with hv
  · subst hv; exact dist_self _
  · exact dist_eq_top fun n hw => hv (exG1_walk hτ hw rfl)

theorem ex_ds1 {τ : ℕ} (hτ : τ ≠ 0) (v : Fin 3) :
    examplePhase.ds τ v = if v = 2 then (⊤ : ℕ∞) else ((v.val : ℕ) : ℕ∞) := by
  split_ifs with hv
  · subst hv; exact dist_eq_top fun n hw => absurd (exG1_walk hτ hw rfl) (by decide)
  · refine dist_eq_of (n := v.val) ?_ ?_
    · fin_cases v
      · exact Walk.nil _
      · exact Walk.cons (Or.inl ⟨rfl, rfl⟩) (Walk.nil _)
      · exact absurd rfl hv
    · intro m hm hw
      fin_cases v
      · simp at hm
      · simp at hm
        subst hm
        cases hw
      · exact absurd rfl hv

theorem examplePhase_start : examplePhase.Start := by
  show examplePhase.ds 0 2 = _
  rw [ex_ds0]
  rfl

theorem examplePhase_F3 : examplePhase.F3 := by
  intro τ v
  rcases Nat.eq_zero_or_pos τ with rfl | hτ
  · rw [ex_ds0, ex_de0, ex_ds1 (by omega), ex_de1 (by omega)]
    fin_cases v <;> simp [examplePhase]
  · have h1 : τ ≠ 0 := by omega
    rw [ex_ds1 h1, ex_de1 h1, ex_ds1 (by omega), ex_de1 (by omega)]
    exact ⟨min_le_left _ _, min_le_left _ _⟩

/-- The hypotheses of `phase_end` hold in the example at time `1`, so its conclusion has content
there. -/
theorem examplePhase_end_hyps :
    examplePhase.Start ∧ examplePhase.F3 ∧ 2 ≤ examplePhase.d ∧
      ∀ w, examplePhase.G 1 examplePhase.s w → examplePhase.ds 0 w = (1 : ℕ) →
        examplePhase.Hopeless 1 w := by
  refine ⟨examplePhase_start, examplePhase_F3, le_rfl, ?_⟩
  intro w hw _
  have hw1 : w = 1 := by
    rcases hw with ⟨-, rfl⟩ | ⟨h0, -, -⟩
    · rfl
    · exact absurd h0 one_ne_zero
  subst hw1
  unfold Hopeless
  rw [ex_de1 one_ne_zero]
  simp [examplePhase, lt_top_iff_ne_top]

/-- `Hopeless` has content: at the start of the example phase, vertex `1` lies on the path
`0 → 1 → 2` of length `d` and is not hopeless. -/
theorem hopeless_can_fail : ¬ examplePhase.Hopeless 0 1 := by
  unfold Hopeless
  rw [ex_ds0, ex_de0]
  simp [examplePhase]
  norm_cast

end Phase

/-! ## Group testing by recursive halving -/

section GroupTesting

variable {α : Type*} (p : α → Bool)

/-- The elements reported by recursive halving: test the list, and if it is positive and has at
least two elements, recurse on both halves. -/
def gtFind (l : List α) : List α :=
  if l.any p then
    if h : 2 ≤ l.length then
      gtFind (l.take (l.length / 2)) ++ gtFind (l.drop (l.length / 2))
    else l
  else []
termination_by l.length
decreasing_by all_goals simp; omega

/-- The number of tests made by recursive halving. -/
def gtTests (l : List α) : ℕ :=
  if h : l.any p ∧ 2 ≤ l.length then
    1 + gtTests (l.take (l.length / 2)) + gtTests (l.drop (l.length / 2))
  else 1
termination_by l.length
decreasing_by all_goals simp; omega

/-- Recursive halving reports exactly the positive elements. -/
theorem gtFind_eq_filter (l : List α) : gtFind p l = l.filter p := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    rw [gtFind]
    split_ifs with h1 h2
    · rw [ih _ (by simp; omega) _ rfl, ih _ (by simp; omega) _ rfl, ← List.filter_append,
        List.take_append_drop]
    · match l, h1 with
      | [x], h1 => simp at h1; simp [h1]
      | [], h1 => simp at h1
      | _ :: _ :: _, _ => simp at h2
    · simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at h1
      symm
      rw [List.filter_eq_nil_iff]
      intro a ha
      simp [h1 a ha]

/-- Recursive halving makes at most `1 + 2 k ⌈log₂ m⌉` tests on a list of length `m` with `k`
positive elements. -/
theorem gtTests_le (l : List α) :
    gtTests p l ≤ 1 + 2 * l.countP p * Nat.clog 2 l.length := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    rw [gtTests]
    split_ifs with h
    · obtain ⟨hany, h2⟩ := h
      set l1 := l.take (l.length / 2)
      set l2 := l.drop (l.length / 2)
      have hl1 : l1.length = n / 2 := by simp [l1]; omega
      have hl2 : l2.length = n - n / 2 := by simp [l2]; omega
      have e1 := ih _ (by omega) l1 hl1
      have e2 := ih _ (by omega) l2 hl2
      have hk : l1.countP p + l2.countP p = l.countP p := by
        rw [← List.countP_append, List.take_append_drop]
      have hk1 : 1 ≤ l.countP p := by
        rw [List.any_eq_true] at hany
        obtain ⟨x, hx, hpx⟩ := hany
        exact List.countP_pos_iff.2 ⟨x, hx, hpx⟩
      have hc : Nat.clog 2 n = Nat.clog 2 (n - n / 2) + 1 := by
        rw [Nat.clog_of_two_le (by norm_num) (by omega)]
        congr 2
        omega
      have hc1 : Nat.clog 2 (n / 2) ≤ Nat.clog 2 (n - n / 2) := Nat.clog_mono_right _ (by omega)
      rw [hc, ← hk]
      set c := Nat.clog 2 (n - n / 2)
      set k1 := l1.countP p
      set k2 := l2.countP p
      have : k1 * Nat.clog 2 (n / 2) ≤ k1 * c := Nat.mul_le_mul_left _ hc1
      nlinarith
    · omega

end GroupTesting

/-! ## Number of phases and the abort rule -/

section Phases

/-- If the deficits `δ j = r - |S|` at the starts of the phases never increase, drop in every phase
that starts with a positive deficit, start with `δ 1 ≤ r`, and satisfy `(j - 1) δ j ≤ r` for `j ≥ 2`,
then the deficit is zero at the start of phase `2c + 1` whenever `r ≤ c²`. -/
theorem phase_bound_aux (r c : ℕ) (hc : r ≤ c * c) (δ : ℕ → ℕ) (hδr : δ 1 ≤ r)
    (hmono : ∀ j, 1 ≤ j → δ (j + 1) ≤ δ j) (hdec : ∀ j, 1 ≤ j → 0 < δ j → δ (j + 1) < δ j)
    (hF2 : ∀ j, 2 ≤ j → (j - 1) * δ j ≤ r) :
    δ (2 * c + 1) = 0 := by
  have step : ∀ j i, 1 ≤ j → δ (j + i) + i ≤ δ j ∨ δ (j + i) = 0 := by
    intro j i hj
    induction i with
    | zero => simp
    | succ i ih =>
      have hm := hmono (j + i) (by omega)
      rw [show j + (i + 1) = j + i + 1 by omega]
      rcases Nat.eq_zero_or_pos (δ (j + i)) with h0 | hpos
      · right; omega
      · have hd := hdec _ (by omega) hpos
        rcases ih with ih | ih <;> omega
  rcases Nat.eq_zero_or_pos c with rfl | hcpos
  · have : r = 0 := by simpa using hc
    simp only [mul_zero, zero_add]
    omega
  · have hc1 : δ (c + 1) ≤ c := by
      have h := hF2 (c + 1) (by omega)
      simp only [Nat.add_sub_cancel] at h
      by_contra hlt
      push_neg at hlt
      have : c * (c + 1) ≤ c * δ (c + 1) := Nat.mul_le_mul_left _ hlt
      nlinarith
    have e : 2 * c + 1 = c + 1 + c := by ring
    rw [e]
    rcases step (c + 1) c (by omega) with h | h <;> omega

/-- F2 in cleared form at phase `j`: if the shortest augmenting path has `d - 1 ≥ 2j - 1` elements,
then `(j - 1)(r - |S|) ≤ r`. -/
theorem f2_phase {j d δ s r : ℕ} (hj : 2 ≤ j) (hd : 2 * j ≤ d) (hF2 : (d - 2) * δ ≤ 2 * s)
    (hs : s ≤ r) : (j - 1) * δ ≤ r := by
  have h1 : (2 * j - 2) * δ ≤ (d - 2) * δ := Nat.mul_le_mul_right _ (by omega)
  have h2 : (2 * j - 2) * δ = 2 * ((j - 1) * δ) := by
    rw [show 2 * j - 2 = 2 * (j - 1) by omega]; ring
  omega

/-- The number of phases. Let `size j` be `|S|` at the start of phase `j ≥ 1` and `dist j` the
distance from `s` to `t` then. If `|S|` never decreases and grows in every phase that starts below
`r`, the distance starts at least `2` and grows by at least `2` per phase (Lemma 3), and F2 holds in
the cleared form `(dist j - 2)(r - |S|) ≤ 2|S|` (the bound on the shortest augmenting path,
arXiv:1911.10765, Lemma 7), then phase `2⌈√r⌉ + 1` starts with `|S| = r`. So there are at
most `2⌈√r⌉ + 1` phases. -/
theorem phase_bound (r : ℕ) (size dist : ℕ → ℕ) (hsize : ∀ j, size j ≤ r)
    (hgrow : ∀ j, 1 ≤ j → size j ≤ size (j + 1))
    (haug : ∀ j, 1 ≤ j → size j < r → size j < size (j + 1)) (hd1 : 2 ≤ dist 1)
    (hdj : ∀ j, 1 ≤ j → dist j + 2 ≤ dist (j + 1))
    (hF2 : ∀ j, 1 ≤ j → (dist j - 2) * (r - size j) ≤ 2 * size j) :
    size (2 * ⌈Real.sqrt r⌉₊ + 1) = r := by
  set c := ⌈Real.sqrt r⌉₊
  have hc : r ≤ c * c := by
    have h1 : Real.sqrt r ≤ c := Nat.le_ceil _
    have h2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) r)
    have h3 : (r : ℝ) ≤ (c : ℝ) * c := by nlinarith [Real.sqrt_nonneg (r : ℝ)]
    exact_mod_cast h3
  have hdist : ∀ j, 1 ≤ j → 2 * j ≤ dist j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => omega
    | succ n hn ih => have := hdj n hn; omega
  have := phase_bound_aux r c hc (fun j => r - size j) (by omega)
    (fun j hj => by have := hgrow j hj; omega)
    (fun j hj hp => by have := haug j hj (by omega); have := hsize (j + 1); omega)
    (fun j hj => f2_phase hj (hdist j (by omega)) (hF2 j (by omega)) (hsize j))
  have h0 : r - size (2 * c + 1) = 0 := this
  have := hsize (2 * c + 1)
  omega

/-- Sizes `|S| = 0, 2, 3, 4` at the starts of phases `1` to `4` for `r = 4`. -/
def exSize (j : ℕ) : ℕ := if j ≤ 1 then 0 else if j = 2 then 2 else if j = 3 then 3 else 4

theorem exSize_ge4 {j : ℕ} (h : 4 ≤ j) : exSize j = 4 := by
  unfold exSize
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- The hypotheses of `phase_bound` are satisfiable: `r = 4`, the sizes `exSize`, and distance `2j`
at phase `j`. -/
theorem phase_bound_example :
    (∀ j, exSize j ≤ 4) ∧ (∀ j, 1 ≤ j → exSize j ≤ exSize (j + 1)) ∧
      (∀ j, 1 ≤ j → exSize j < 4 → exSize j < exSize (j + 1)) ∧ 2 ≤ 2 * 1 ∧
      (∀ j, 1 ≤ j → 2 * j + 2 ≤ 2 * (j + 1)) ∧
      (∀ j, 1 ≤ j → (2 * j - 2) * (4 - exSize j) ≤ 2 * exSize j) := by
  refine ⟨fun j => ?_, fun j hj => ?_, fun j hj => ?_, le_rfl, fun j _ => by omega, fun j hj => ?_⟩ <;>
  rcases (show j ≤ 3 ∨ 4 ≤ j by omega) with h | h
  · interval_cases j <;> decide
  · rw [exSize_ge4 h]
  · interval_cases j <;> decide
  · rw [exSize_ge4 h, exSize_ge4 (by omega)]
  · interval_cases j <;> decide
  · rw [exSize_ge4 h]; simp
  · interval_cases j <;> decide
  · rw [exSize_ge4 h]; simp

/-- F2 at a phase with `d ≥ 6` (phase `3` or later) gives `r ≤ 2|S|`. -/
theorem f2_late {d s r : ℕ} (hd : 6 ≤ d) (hF2 : (d - 2) * (r - s) ≤ 2 * s) (hs : s ≤ r) :
    r ≤ 2 * s := by
  have : 4 * (r - s) ≤ (d - 2) * (r - s) := Nat.mul_le_mul_right _ (by omega)
  omega

/-- Abort rule (c) never fires in a run without search errors: a phase index `j ≤ 2⌈√r⌉ + 1`
satisfies `j ≤ 2⌈√(2|S|)⌉ + 2`, where `r ≤ 2|S|` for `j ≥ 3` by `f2_late`. -/
theorem abort_c_ok {r s j : ℕ} (hj : j ≤ 2 * ⌈Real.sqrt r⌉₊ + 1) (h3 : 3 ≤ j → r ≤ 2 * s) :
    j ≤ 2 * ⌈Real.sqrt (2 * s)⌉₊ + 2 := by
  rcases Nat.lt_or_ge j 3 with hj3 | hj3
  · omega
  · have hr := h3 hj3
    have : ⌈Real.sqrt r⌉₊ ≤ ⌈Real.sqrt (2 * s)⌉₊ :=
      Nat.ceil_mono (Real.sqrt_le_sqrt (by exact_mod_cast hr))
    omega

/-- The partial sums of `1/j²` are at most `2 - 2/(J + 1)`. -/
theorem inv_sq_sum_le (J : ℕ) :
    ∑ j ∈ Finset.range J, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 2 - 2 / ((J : ℝ) + 1) := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rw [Finset.sum_range_succ]
    have key : 2 / ((J : ℝ) + 1) - 2 / (((J + 1 : ℕ) : ℝ) + 1) - 1 / ((J : ℝ) + 1) ^ 2 =
        J / (((J : ℝ) + 1) ^ 2 * ((J : ℝ) + 2)) := by
      push_cast
      field_simp
      ring
    have hpos : 0 ≤ (J : ℝ) / (((J : ℝ) + 1) ^ 2 * ((J : ℝ) + 2)) := by positivity
    linarith

/-- The failure probabilities `δ_j = 1/(10 j²)` of the searches sum to less than `1/5`, for any
number `J` of searches. -/
theorem error_sum_lt (J : ℕ) :
    ∑ j ∈ Finset.range J, (1 : ℝ) / (10 * ((j : ℝ) + 1) ^ 2) < 1 / 5 := by
  have h := inv_sq_sum_le J
  have e : ∑ j ∈ Finset.range J, (1 : ℝ) / (10 * ((j : ℝ) + 1) ^ 2) =
      (1 / 10) * ∑ j ∈ Finset.range J, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have hp : 0 < 2 / ((J : ℝ) + 1) := by positivity
  rw [e]
  linarith

end Phases

/-! ## The lower-bound instance (Theorem 4) -/

section LowerBound

variable {α : Type*} {C D A S I : Set α}

/-- The matroid `M₁` of Theorem 4 on the ground set `E`: the elements of `X` are free and all other
elements are loops. -/
def lbM (E X : Set α) : Matroid α := (Matroid.freeOn X).restrict E

theorem lb_indep_iff {E X : Set α} : (lbM E X).Indep S ↔ S ⊆ X ∧ S ⊆ E := by
  simp [lbM]

/-- A query `S ⊆ C ∪ D` to `M₁` with `X = C ∪ A`, `A ⊆ D` and `C ∩ D = ∅` answers whether
`S ∩ D ⊆ A`. -/
theorem lb_query (hCD : Disjoint C D) (hA : A ⊆ D) (hS : S ⊆ C ∪ D) :
    (lbM (C ∪ D) (C ∪ A)).Indep S ↔ S ∩ D ⊆ A := by
  rw [lb_indep_iff]
  constructor
  · rintro ⟨h, -⟩ x ⟨hxS, hxD⟩
    rcases h hxS with hxC | hxA
    · exact absurd hxD (hCD.notMem_of_mem_left hxC)
    · exact hxA
  · intro h
    refine ⟨fun x hx => ?_, hS⟩
    rcases hS hx with hxC | hxD
    · exact Or.inl hxC
    · exact Or.inr (h ⟨hx, hxD⟩)

/-- A query that meets `D` in no element answers `1`. -/
theorem lb_query_empty (hCD : Disjoint C D) (hA : A ⊆ D) (hS : S ⊆ C ∪ D) (h : S ∩ D = ∅) :
    (lbM (C ∪ D) (C ∪ A)).Indep S := by
  rw [lb_query hCD hA hS, h]
  exact empty_subset _

/-- A query that meets `D` in exactly `e` answers `x_e`, that is, whether `e ∈ A`. -/
theorem lb_query_single (hCD : Disjoint C D) (hA : A ⊆ D) (hS : S ⊆ C ∪ D) {e : α}
    (h : S ∩ D = {e}) : (lbM (C ∪ D) (C ∪ A)).Indep S ↔ e ∈ A := by
  rw [lb_query hCD hA hS, h, singleton_subset_iff]

/-- With at most one hidden element, a query that meets `D` in two or more elements answers `0`. -/
theorem lb_query_many (hCD : Disjoint C D) (hA : A ⊆ D) (hS : S ⊆ C ∪ D) (hA1 : A.Subsingleton)
    (h : ¬ (S ∩ D).Subsingleton) : ¬ (lbM (C ∪ D) (C ∪ A)).Indep S := by
  rw [lb_query hCD hA hS]
  exact fun hsub => h (hA1.anti hsub)

/-- The largest common independent set of `M₁` and the free matroid on `C ∪ D` is `C ∪ A`: it is
common independent, it contains every common independent set, and it has `|C| + |A|` elements. -/
theorem lb_max (hCD : Disjoint C D) (hA : A ⊆ D) :
    (lbM (C ∪ D) (C ∪ A)).Indep (C ∪ A) ∧ (Matroid.freeOn (C ∪ D)).Indep (C ∪ A) ∧
      (∀ I, (lbM (C ∪ D) (C ∪ A)).Indep I → I ⊆ C ∪ A) ∧
      (C ∪ A).encard = C.encard + A.encard := by
  have hsub : C ∪ A ⊆ C ∪ D := union_subset_union_right _ hA
  refine ⟨lb_indep_iff.2 ⟨le_rfl, hsub⟩, by simpa using hsub, fun I hI => (lb_indep_iff.1 hI).1, ?_⟩
  exact encard_union_eq (hCD.mono_right hA)

/-- The instance of Theorem 4 is not degenerate: with `C = {0}`, `D = {1, 2}` and `A = {2}`, the
query `{0, 2}` answers `1` and the query `{0, 1}` answers `0`. -/
theorem lb_example :
    (lbM ({0} ∪ {1, 2} : Set ℕ) ({0} ∪ {2})).Indep {0, 2} ∧
      ¬ (lbM ({0} ∪ {1, 2} : Set ℕ) ({0} ∪ {2})).Indep {0, 1} := by
  simp only [lb_indep_iff]
  constructor
  · constructor <;> intro x hx <;> simp at hx ⊢ <;> omega
  · rintro ⟨h, -⟩
    have := h (by simp : (1 : ℕ) ∈ ({0, 1} : Set ℕ))
    simp at this

end LowerBound

end MatroidIntersect
