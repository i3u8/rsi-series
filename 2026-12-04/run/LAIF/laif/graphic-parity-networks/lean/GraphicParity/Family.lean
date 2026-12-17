import GraphicParity.Parity

/-!
# Perfect networks of the graphs `K_1 ∨ K_{a,b}`

The graph `G_{a,b}` is the complete bipartite graph `K_{a,b}` plus one vertex adjacent to all others. Its
vertices are `Fin (a + b + 1)`: the side `A` is `{i | i < a}`, the side `B` is `{i | a ≤ i < a + b}` and the apex
is `a + b`. A graphic parity network is perfect if it has `m + n - 1` gates.

* `family_bound`: if `G_{a,b}` with `a + b > 0` has a perfect network, then `a * b + 2 ≤ 2 * (a + b)`;
* `family_three`: for `3 ≤ a ≤ b` this leaves only `(a, b) = (3, 3)` and `(3, 4)`;
* `g33_perfect`, `g34_perfect`: `G_{3,3}` and `G_{3,4}` have perfect networks.

Proof of the bound. By the parity lemma every gate of a perfect network has a pair as input or as output, every
pair is an edge, and a gate with pair input and pair output is a triangle gate. Every triangle contains the apex.
Call an edge at the apex a z-edge and the other edges AB edges. Every AB edge is the output of a gate; such a gate
has a non-pair input, or it is a triangle gate whose input is a z-edge. There are `a + b` gates with a non-pair
input, and at least one of them has a z-edge as output, namely the first gate with a z-edge as output. There are
at most `a + b` gates with a z-edge as input, and at least one of them has no AB edge as output, namely the last
gate with a z-edge as input. Hence `a * b ≤ (a + b - 1) + (a + b - 1)`.
-/

namespace GraphicParity

open Finset

variable {n : ℕ}

/-! ## Counting in lists -/

theorem countP_le_add {α : Type*} (l : List α) (p q r : α → Prop) [DecidablePred p] [DecidablePred q]
    [DecidablePred r] (h : ∀ s ∈ l, r s → p s ∨ q s) : l.countP r ≤ l.countP p + l.countP q := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    have ha := h a List.mem_cons_self
    simp only [List.countP_cons, decide_eq_true_eq]
    by_cases hp : p a <;> by_cases hq : q a <;> by_cases hr : r a <;>
      simp only [hp, hq, hr, ↓reduceIte] <;> first | omega | (exfalso; tauto)

theorem countP_add_le {α : Type*} (l : List α) (p q r : α → Prop) [DecidablePred p] [DecidablePred q]
    [DecidablePred r] (hp : ∀ s ∈ l, p s → r s) (hq : ∀ s ∈ l, q s → r s) (hpq : ∀ s ∈ l, p s → q s → False) :
    l.countP p + l.countP q ≤ l.countP r := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := ih (fun s hs => hp s (List.mem_cons_of_mem _ hs)) (fun s hs => hq s (List.mem_cons_of_mem _ hs))
      (fun s hs => hpq s (List.mem_cons_of_mem _ hs))
    have ha1 := hp a List.mem_cons_self
    have ha2 := hq a List.mem_cons_self
    have ha3 := hpq a List.mem_cons_self
    simp only [List.countP_cons, decide_eq_true_eq]
    by_cases hp' : p a <;> by_cases hq' : q a <;> by_cases hr' : r a <;>
      simp only [hp', hq', hr', ↓reduceIte] <;> first | omega | (exfalso; tauto)

/-- a set of distinct values, each with the property `q` and each attained by `φ` on the list, has at most as
many elements as the list has entries whose value has the property `q` -/
theorem card_le_countP {α : Type*} (l : List α) (φ : α → ℕ) (q : ℕ → Prop) [DecidablePred q] (F : Finset ℕ)
    (hF : ∀ x ∈ F, q x ∧ ∃ s ∈ l, φ s = x) : F.card ≤ l.countP (fun s => q (φ s)) := by
  have hsub : F ⊆ ((l.filter (fun s => q (φ s))).map φ).toFinset := fun x hx => by
    obtain ⟨hq, s, hs, rfl⟩ := hF x hx
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨s, ⟨hs, hq⟩, rfl⟩
  calc F.card ≤ _ := card_le_card hsub
    _ ≤ ((l.filter (fun s => q (φ s))).map φ).length := List.toFinset_card_le _
    _ = l.countP (fun s => q (φ s)) := by rw [List.length_map, List.countP_eq_length_filter]

/-! ## Masks at the vertex `z` -/

/-- a pair mask that contains the variable `z` -/
def ZM (z x : ℕ) : Prop := popcount x = 2 ∧ x.testBit z = true

/-- a pair mask that does not contain the variable `z` -/
def AM (z x : ℕ) : Prop := popcount x = 2 ∧ ¬ x.testBit z = true

instance (z x : ℕ) : Decidable (ZM z x) := inferInstanceAs (Decidable (_ ∧ _))

instance (z x : ℕ) : Decidable (AM z x) := inferInstanceAs (Decidable (_ ∧ _))

theorem zm_pair {z u v : ℕ} (huv : u ≠ v) : ZM z (2 ^ u + 2 ^ v) ↔ (u = z ∨ v = z) := by
  unfold ZM; rw [popcount_pair huv, testBit_pair huv]
  constructor
  · rintro ⟨_, h⟩; omega
  · intro h; exact ⟨rfl, by omega⟩

theorem am_pair {z u v : ℕ} (huv : u ≠ v) : AM z (2 ^ u + 2 ^ v) ↔ (u ≠ z ∧ v ≠ z) := by
  unfold AM; rw [popcount_pair huv, testBit_pair huv]
  constructor
  · rintro ⟨_, h⟩; omega
  · intro h; exact ⟨rfl, by omega⟩

/-- if no wire holds a pair with `z` and some gate has such a pair as output, then some gate has such a pair as
output while neither its input nor its control is one: the first such gate -/
theorem first_z (z : ℕ) (net : List (Fin n × Fin n)) :
    ∀ r : Fin n → ℕ, (∀ w, ¬ ZM z (r w)) → (∃ s ∈ steps r net, ZM z s.2.2) →
      ∃ s ∈ steps r net, ZM z s.2.2 ∧ ¬ ZM z s.1 ∧ ¬ ZM z s.2.1 := by
  induction net with
  | nil => rintro r _ ⟨s, hs, _⟩; simp [steps] at hs
  | cons g gs ih =>
    rintro r hr ⟨s, hs, hz⟩
    by_cases ho : ZM z (r g.2 ^^^ r g.1)
    · exact ⟨(r g.2, r g.1, r g.2 ^^^ r g.1), List.mem_cons_self, ho, hr _, hr _⟩
    · simp only [steps, List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact absurd hz ho
      · have hr' : ∀ w, ¬ ZM z (apply r g w) := fun w => by
          by_cases e : w = g.2
          · subst e; rw [apply_target]; exact ho
          · rw [apply_other r g e]; exact hr w
        obtain ⟨s', hs', h'⟩ := ih (apply r g) hr' ⟨s, hs, hz⟩
        exact ⟨s', List.mem_cons_of_mem _ hs', h'⟩

/-- in a graphic parity network of a graph without loops, every edge is the output of a gate and the input of a
gate -/
theorem edge_in_out {adj : Fin n → Fin n → Bool} (hirr : ∀ a, adj a a = false) {net : List (Fin n × Fin n)}
    (h : IsGPN adj net) {u v : Fin n} (huv : adj u v = true) :
    (∃ s ∈ steps init net, s.2.2 = 2 ^ (u : ℕ) + 2 ^ (v : ℕ)) ∧
      (∃ s ∈ steps init net, s.1 = 2 ^ (u : ℕ) + 2 ^ (v : ℕ)) := by
  have hne : (u : ℕ) ≠ v := fun e => by
    rw [Fin.ext e, hirr] at huv; exact Bool.false_ne_true huv
  have ht := h.2.2 u v huv
  refine ⟨?_, ?_⟩
  · rw [← steps_out] at ht
    obtain ⟨s, hs, e⟩ := List.mem_map.mp ht
    exact ⟨s, hs, e⟩
  · rcases trace_consumed net init _ ht with ⟨w, hw⟩ | hs
    · rw [h.2.1] at hw
      have hw' : 2 ^ (w : ℕ) = 2 ^ (u : ℕ) + 2 ^ (v : ℕ) := hw
      have h1 := popcount_two_pow (w : ℕ)
      rw [hw', popcount_pair hne] at h1
      omega
    · exact hs

/-! ## The graphs `G_{a,b}` -/

/-- `G_{a,b}`: the complete bipartite graph with sides `{i | i < a}` and `{i | a ≤ i < a + b}` plus the apex
`a + b`, adjacent to all other vertices -/
def gAdj (a b : ℕ) (x y : Fin (a + b + 1)) : Bool :=
  decide ((x : ℕ) ≠ y ∧ ((x : ℕ) = a + b ∨ (y : ℕ) = a + b ∨ ((x : ℕ) < a ↔ ¬ (y : ℕ) < a)))

theorem gAdj_iff {a b : ℕ} {x y : Fin (a + b + 1)} : gAdj a b x y = true ↔
    ((x : ℕ) ≠ y ∧ ((x : ℕ) = a + b ∨ (y : ℕ) = a + b ∨ ((x : ℕ) < a ↔ ¬ (y : ℕ) < a))) := by
  unfold gAdj; exact decide_eq_true_iff

theorem gAdj_symm (a b : ℕ) : ∀ x y, gAdj a b x y = gAdj a b y x := fun x y => by
  rw [Bool.eq_iff_iff, gAdj_iff, gAdj_iff]
  constructor <;> intro h <;> omega

theorem gAdj_irrefl (a b : ℕ) : ∀ x, gAdj a b x x = false := fun x => by
  rw [Bool.eq_false_iff, Ne, gAdj_iff]; omega

theorem gAdj_connected (a b : ℕ) : Connected (gAdj a b) :=
  connected_of_hub (gAdj a b) (Fin.last (a + b)) fun x hx => by
    have h1 : (x : ℕ) ≠ a + b := fun e => hx (Fin.ext e)
    have h2 : ((Fin.last (a + b) : Fin (a + b + 1)) : ℕ) = a + b := rfl
    constructor <;> rw [gAdj_iff] <;> omega

/-- every triangle of `G_{a,b}` contains the apex -/
theorem gAdj_triangle {a b : ℕ} {x y w : Fin (a + b + 1)} (h1 : gAdj a b x y = true)
    (h2 : gAdj a b y w = true) (h3 : gAdj a b x w = true) :
    (x : ℕ) = a + b ∨ (y : ℕ) = a + b ∨ (w : ℕ) = a + b := by
  rw [gAdj_iff] at h1 h2 h3; omega

/-- `G_{a,b}` has at most `a * b + (a + b)` edges -/
theorem gEdgeCount_le (a b : ℕ) : edgeCount (gAdj a b) ≤ a * b + (a + b) := by
  classical
  let g : (Fin a × Fin b) ⊕ Fin (a + b) → Fin (a + b + 1) × Fin (a + b + 1) :=
    Sum.elim (fun p => (⟨p.1, by have := p.1.isLt; omega⟩, ⟨a + p.2, by have := p.2.isLt; omega⟩))
      (fun v => (⟨v, by have := v.isLt; omega⟩, ⟨a + b, by omega⟩))
  have hsub : (univ.filter (fun p : Fin (a + b + 1) × Fin (a + b + 1) => p.1 < p.2 ∧ gAdj a b p.1 p.2 = true))
      ⊆ univ.image g := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    obtain ⟨hlt, hadj⟩ := hp
    rw [gAdj_iff] at hadj
    have hlt' := Fin.lt_def.mp hlt
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    rw [mem_image]
    by_cases e : (p.2 : ℕ) = a + b
    · exact ⟨.inr ⟨p.1, by omega⟩, mem_univ _, Prod.ext (Fin.ext rfl) (Fin.ext e.symm)⟩
    · exact ⟨.inl (⟨p.1, by omega⟩, ⟨p.2 - a, by omega⟩), mem_univ _,
        Prod.ext (Fin.ext rfl) (Fin.ext (show a + ((p.2 : ℕ) - a) = p.2 by omega))⟩
  calc edgeCount (gAdj a b) ≤ (univ.image g).card := card_le_card hsub
    _ ≤ (univ : Finset ((Fin a × Fin b) ⊕ Fin (a + b))).card := card_image_le
    _ = a * b + (a + b) := by simp

/-- the masks of the edges between the two sides -/
def abSet (a b : ℕ) : Finset ℕ :=
  (univ : Finset (Fin a × Fin b)).image fun p => 2 ^ (p.1 : ℕ) + 2 ^ (a + (p.2 : ℕ))

theorem abSet_card (a b : ℕ) : (abSet a b).card = a * b := by
  unfold abSet
  rw [card_image_of_injective]
  · simp
  · intro p q e
    have h1 := p.1.isLt
    have h2 := q.1.isLt
    have := pair_inj (by omega) (by omega) e
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem abSet_edge {a b x : ℕ} (hx : x ∈ abSet a b) : ∃ u v : Fin (a + b + 1), gAdj a b u v = true ∧
    x = 2 ^ (u : ℕ) + 2 ^ (v : ℕ) ∧ (u : ℕ) ≠ a + b ∧ (v : ℕ) ≠ a + b := by
  obtain ⟨p, -, rfl⟩ := mem_image.mp hx
  have h1 := p.1.isLt
  have h2 := p.2.isLt
  exact ⟨⟨p.1, by omega⟩, ⟨a + p.2, by omega⟩, gAdj_iff.mpr (by dsimp only; omega), rfl,
    by dsimp only; omega, by dsimp only; omega⟩

/-! ## The bound -/

/-- Main theorem: if `G_{a,b} = K_1 ∨ K_{a,b}` with at least one vertex besides the apex has a perfect network,
then `a * b ≤ 2 * (a + b) - 2`. -/
theorem family_bound {a b : ℕ} (hpos : 0 < a + b) {net : List (Fin (a + b + 1) × Fin (a + b + 1))}
    (h : IsGPN (gAdj a b) net) (hl : net.length = edgeCount (gAdj a b) + (a + b + 1) - 1) :
    a * b + 2 ≤ 2 * (a + b) := by
  have hsym := gAdj_symm a b
  have hirr := gAdj_irrefl a b
  have hc := gAdj_connected a b
  have htri := perfect_triangle hsym hirr hc h hl
  have hne : ∀ {u v : Fin (a + b + 1)}, gAdj a b u v = true → (u : ℕ) ≠ v := fun huv => (gAdj_iff.mp huv).1
  -- the numbers of gates by the pair status of input and output
  have c1 := nb_lower hc h
  have c2 := (edge_pairs (gAdj a b) _ h.2.2).1
  have c3 := nb_add net init
  have c4 := pair_in_out net init
  rw [h.2.1] at c4
  have c5 : pairCount (init : Fin (a + b + 1) → ℕ) = 0 := by simp [pairCount, init, popcount_two_pow]
  have c6 : (steps init net).countP (fun s => popcount s.2.2 = 2) =
      (trace init net).countP (fun x => popcount x = 2) := by
    rw [← steps_out, List.countP_map]; rfl
  have c7 := countP_split (steps init net) (fun s => ¬ popcount s.1 = 2) (fun s => popcount s.1 = 2)
    (fun s _ => Iff.rfl)
  rw [steps_length] at c7
  have c8 := gEdgeCount_le a b
  -- every AB edge is an output and an input
  have i1 : a * b ≤ (steps init net).countP (fun s => AM (a + b) s.2.2) := by
    have key := card_le_countP (steps init net) (fun s => s.2.2) (AM (a + b)) (abSet a b) fun x hx => by
      obtain ⟨u, v, huv, e, hu, hv⟩ := abSet_edge hx
      rw [e]
      exact ⟨(am_pair (hne huv)).mpr ⟨hu, hv⟩, (edge_in_out hirr h huv).1⟩
    rw [abSet_card] at key
    exact key
  have i2 : a * b ≤ (steps init net).countP (fun s => AM (a + b) s.1) := by
    have key := card_le_countP (steps init net) (fun s => s.1) (AM (a + b)) (abSet a b) fun x hx => by
      obtain ⟨u, v, huv, e, hu, hv⟩ := abSet_edge hx
      rw [e]
      exact ⟨(am_pair (hne huv)).mpr ⟨hu, hv⟩, (edge_in_out hirr h huv).2⟩
    rw [abSet_card] at key
    exact key
  -- a gate with an AB edge as output has a z-edge or a non-pair as input
  have i3 := countP_le_add (steps init net) (fun s => ZM (a + b) s.1 ∧ AM (a + b) s.2.2)
    (fun s => ¬ popcount s.1 = 2 ∧ AM (a + b) s.2.2) (fun s => AM (a + b) s.2.2) fun s hs hA => by
      by_cases hP : popcount s.1 = 2
      · left
        obtain ⟨x, y, w, d1, d2, d3, hf, -, ho⟩ := htri s hs hP hA.1
        have t := gAdj_triangle d1 d2 d3
        have hA' := hA
        rw [ho, am_pair (hne d3)] at hA'
        exact ⟨by rw [hf, zm_pair (hne d1)]; omega, hA⟩
      · exact Or.inr ⟨hP, hA⟩
  have i4 := countP_add_le (steps init net) (fun s => ¬ popcount s.1 = 2 ∧ AM (a + b) s.2.2)
    (fun s => ¬ popcount s.1 = 2 ∧ ZM (a + b) s.2.2) (fun s => ¬ popcount s.1 = 2)
    (fun _ _ h => h.1) (fun _ _ h => h.1) (fun _ _ h1 h2 => h1.2.2 h2.2.2)
  have i5 := countP_add_le (steps init net) (fun s => ZM (a + b) s.1 ∧ AM (a + b) s.2.2)
    (fun s => ZM (a + b) s.1 ∧ ¬ AM (a + b) s.2.2) (fun s => ZM (a + b) s.1)
    (fun _ _ h => h.1) (fun _ _ h => h.1) (fun _ _ h1 h2 => h2.2 h1.2)
  have i6 := countP_add_le (steps init net) (fun s => ZM (a + b) s.1) (fun s => AM (a + b) s.1)
    (fun s => popcount s.1 = 2) (fun _ _ h => h.1) (fun _ _ h => h.1) (fun _ _ h1 h2 => h2.2 h1.2)
  -- a z-edge, as an output and as an input
  have ez : gAdj a b ⟨0, by omega⟩ ⟨a + b, by omega⟩ = true := gAdj_iff.mpr (by dsimp only; omega)
  obtain ⟨⟨s0, hs0, e0⟩, ⟨s1, hs1, e1⟩⟩ := edge_in_out hirr h ez
  have hzm : ZM (a + b) (2 ^ 0 + 2 ^ (a + b)) := (zm_pair (by omega)).mpr (Or.inr rfl)
  have hinit : ∀ w, ¬ ZM (a + b) ((init : Fin (a + b + 1) → ℕ) w) := fun w hz => by
    have h1 : popcount ((init : Fin (a + b + 1) → ℕ) w) = 1 := popcount_two_pow _
    have h2 := hz.1
    omega
  -- the first gate with a z-edge as output has a non-pair input
  have i7 : 0 < (steps init net).countP (fun s => ¬ popcount s.1 = 2 ∧ ZM (a + b) s.2.2) := by
    obtain ⟨s, hs, hzo, hnf, hnc⟩ := first_z (a + b) net init hinit ⟨s0, hs0, by rw [e0]; exact hzm⟩
    refine List.countP_pos_iff.mpr ⟨s, hs, decide_eq_true ⟨fun hP => ?_, hzo⟩⟩
    obtain ⟨x, y, w, d1, d2, d3, hf, hcc, ho⟩ := htri s hs hP hzo.1
    rw [hf, zm_pair (hne d1)] at hnf
    rw [hcc, zm_pair (hne d2)] at hnc
    rw [ho, zm_pair (hne d3)] at hzo
    omega
  -- the last gate with a z-edge as input has no AB edge as output
  have i8 : 0 < (steps init net).countP (fun s => ZM (a + b) s.1 ∧ ¬ AM (a + b) s.2.2) := by
    have hst := steps_reverse net h.1 init
    rw [h.2.1] at hst
    obtain ⟨s', hs', hz', hnf', hnc'⟩ := first_z (a + b) net.reverse init hinit
      ⟨(s1.2.2, s1.2.1, s1.1), by rw [hst]; exact List.mem_reverse.mpr (List.mem_map.mpr ⟨s1, hs1, rfl⟩),
        by show ZM (a + b) s1.1; rw [e1]; exact hzm⟩
    rw [hst] at hs'
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs')
    have hz : ZM (a + b) t.1 := hz'
    have hnc : ¬ ZM (a + b) t.2.1 := hnc'
    refine List.countP_pos_iff.mpr ⟨t, ht, decide_eq_true ⟨hz, fun hA => ?_⟩⟩
    obtain ⟨x, y, w, d1, d2, d3, hf, hcc, ho⟩ := htri t ht hz.1 hA.1
    rw [hf, zm_pair (hne d1)] at hz
    rw [hcc, zm_pair (hne d2)] at hnc
    rw [ho, am_pair (hne d3)] at hA
    omega
  omega

/-- Corollary: for `3 ≤ a ≤ b`, a perfect network of `G_{a,b}` exists only for `(a, b) = (3, 3)` and `(3, 4)`. -/
theorem family_three {a b : ℕ} (h3 : 3 ≤ a) (hab : a ≤ b) {net : List (Fin (a + b + 1) × Fin (a + b + 1))}
    (h : IsGPN (gAdj a b) net) (hl : net.length = edgeCount (gAdj a b) + (a + b + 1) - 1) :
    (a = 3 ∧ b = 3) ∨ (a = 3 ∧ b = 4) := by
  have hb := family_bound (by omega) h hl
  have ha : a = 3 := by
    by_contra hne
    have h4 : 4 * b ≤ a * b := Nat.mul_le_mul_right b (by omega)
    omega
  subst ha
  omega

/-! ## Existence for `(3, 3)` and `(3, 4)` -/

/-- 21 gates for `G_{3,3}`: sides `{0, 1, 2}` and `{3, 4, 5}`, apex `6`. This is the network `wNet` of the graph
`W` under the relabelling `0, 4, 5, 1, 2, 3, 6 ↦ 0, 1, 2, 3, 4, 5, 6`, which maps `W` to `G_{3,3}`. -/
def g33Net : List (Fin (3 + 3 + 1) × Fin (3 + 3 + 1)) :=
  [(0,3), (0,4), (0,6), (5,1), (0,5), (6,3), (6,5), (4,6), (0,4), (4,2), (5,1),
   (6,2), (2,5), (3,2), (1,3), (6,1), (4,1), (4,6), (1,3), (3,2), (2,5)]

/-- 26 gates for `G_{3,4}`: sides `{0, 1, 2}` and `{3, 4, 5, 6}`, apex `7` -/
def g34Net : List (Fin (3 + 4 + 1) × Fin (3 + 4 + 1)) :=
  [(0,3), (0,7), (1,4), (5,1), (0,5), (6,2), (0,6), (7,3), (7,5), (5,1), (1,4), (7,6), (6,2),
   (1,6), (2,5), (3,1), (2,3), (4,2), (7,4), (0,4), (0,7), (4,2), (2,3), (2,5), (3,1), (1,6)]

theorem g33Edges : edgeCount (gAdj 3 3) = 15 := by decide

theorem g34Edges : edgeCount (gAdj 3 4) = 19 := by decide

/-- `G_{3,3}` has a perfect network -/
theorem g33_perfect : IsGPN (gAdj 3 3) g33Net ∧ g33Net.length = edgeCount (gAdj 3 3) + (3 + 3 + 1) - 1 := by
  refine ⟨?_, by rw [g33Edges]; rfl⟩
  unfold IsGPN; exact ⟨by decide, by decide, by decide⟩

/-- `G_{3,4}` has a perfect network -/
theorem g34_perfect : IsGPN (gAdj 3 4) g34Net ∧ g34Net.length = edgeCount (gAdj 3 4) + (3 + 4 + 1) - 1 := by
  refine ⟨?_, by rw [g34Edges]; rfl⟩
  unfold IsGPN; exact ⟨by decide, by decide, by decide⟩

/-! ## Non-vacuity -/

/-- the hypotheses of `family_bound` and `family_three` hold for `(3, 4)` with `g34Net`, and the bound is attained
there -/
theorem family_bound_tight : (0 < 3 + 4 ∧ 3 ≤ 3 ∧ 3 ≤ 4) ∧
    (IsGPN (gAdj 3 4) g34Net ∧ g34Net.length = edgeCount (gAdj 3 4) + (3 + 4 + 1) - 1) ∧
    3 * 4 + 2 = 2 * (3 + 4) :=
  ⟨by decide, g34_perfect, by decide⟩

/-- the bound has content: `G_{4,4}` has no perfect network -/
theorem g44_not_perfect (net : List (Fin (4 + 4 + 1) × Fin (4 + 4 + 1))) (h : IsGPN (gAdj 4 4) net) :
    net.length ≠ edgeCount (gAdj 4 4) + (4 + 4 + 1) - 1 := fun hl => by
  have := family_bound (by decide) h hl
  omega

/-- the hypothesis `0 < a + b` of `family_bound` is needed: the one-vertex graph `G_{0,0}` has the empty perfect
network, and `0 * 0 + 2 ≤ 2 * (0 + 0)` fails -/
theorem g00_perfect : IsGPN (gAdj 0 0) [] ∧ ([] : List (Fin (0 + 0 + 1) × Fin (0 + 0 + 1))).length =
    edgeCount (gAdj 0 0) + (0 + 0 + 1) - 1 ∧ ¬ (0 * 0 + 2 ≤ 2 * (0 + 0)) := by
  unfold IsGPN; exact ⟨⟨by decide, by decide, by decide⟩, by decide, by decide⟩

end GraphicParity
