import GraphicParity.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic

/-!
# The structure of perfect graphic parity networks

A graphic parity network of a connected graph with `n` vertices and `m` edges has at least `m + n - 1` gates
(`gate_lower_bound`). A network with exactly `m + n - 1` gates is called perfect. For a perfect network of a
connected graph without loops:

* `perfect_odd`: every term on a target wire that is not a pair `x_a ⊕ x_b` has an odd number of variables;
* `perfect_no_double`: no gate has both its input (the target content before the gate) and its output outside
  the pairs;
* `perfect_triangle`: a gate whose input and output are pairs is a triangle gate: input, control and output are
  the three edges of a triangle of the graph;
* `perfect_triangle_free`: a triangle-free graph with a perfect network has `m = n - 1`.

The proof uses the potential `NB + P - dim E`, where `NB` counts the gates so far whose output is not a pair, `P`
counts the wires that hold a pair, and `E` is the span over `ZMod 2` of the even terms seen so far. The potential
never decreases, and for a perfect network it is constant, both for the network and for its reversal.
-/

namespace GraphicParity

open Module Finset

variable {n : ℕ}

/-! ## Bit masks -/

/-- the number of variables of a term: the number of set bits of the mask (every set bit of `m` has an index
below `m`) -/
def popcount (m : ℕ) : ℕ := ((range m).filter fun i => m.testBit i).card

theorem testBit_of_ge {m i : ℕ} (h : m ≤ i) : m.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) h))

/-- the popcount modulo 2 as a sum over any long enough range -/
theorem popcount_cast {m K : ℕ} (h : m ≤ K) :
    (popcount m : ZMod 2) = ∑ i ∈ range K, if m.testBit i then 1 else 0 := by
  rw [popcount, Finset.natCast_card_filter]
  exact Finset.sum_subset (range_mono h) fun i _ hi => by
    rw [testBit_of_ge (by simpa using hi)]; simp

/-- the parity of the popcount is additive under xor -/
theorem even_popcount_xor (a b : ℕ) :
    Even (popcount (a ^^^ b)) ↔ (Even (popcount a) ↔ Even (popcount b)) := by
  have ha := popcount_cast (m := a) (K := a + b + (a ^^^ b)) (by omega)
  have hb := popcount_cast (m := b) (K := a + b + (a ^^^ b)) (by omega)
  have hx := popcount_cast (m := a ^^^ b) (K := a + b + (a ^^^ b)) (by omega)
  have hs : (popcount (a ^^^ b) : ZMod 2) = popcount a + popcount b := by
    rw [ha, hb, hx, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.testBit_xor]
    cases a.testBit i <;> cases b.testBit i <;> decide
  rw [← ZMod.natCast_eq_zero_iff_even, ← ZMod.natCast_eq_zero_iff_even, ← ZMod.natCast_eq_zero_iff_even, hs]
  generalize (popcount a : ZMod 2) = x
  generalize (popcount b : ZMod 2) = y
  revert x y; decide

/-- the set bits of `2 ^ a + 2 ^ b` -/
theorem testBit_pair {a b : ℕ} (h : a ≠ b) (i : ℕ) :
    (2 ^ a + 2 ^ b).testBit i = true ↔ i = a ∨ i = b := by
  wlog hlt : a < b generalizing a b
  · rw [add_comm, this (Ne.symm h) (by omega)]; tauto
  have e := Nat.two_pow_add_eq_or_of_lt (Nat.pow_lt_pow_right (by norm_num : 1 < 2) hlt) 1
  rw [show 2 ^ a + 2 ^ b = 2 ^ b * 1 + 2 ^ a by ring, e, Nat.testBit_or, mul_one, Nat.testBit_two_pow,
    Nat.testBit_two_pow]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

theorem popcount_two_pow (a : ℕ) : popcount (2 ^ a) = 1 := by
  have : (range (2 ^ a)).filter (fun i => (2 ^ a).testBit i) = {a} := by
    ext i
    simp only [mem_filter, mem_range, Nat.testBit_two_pow, decide_eq_true_eq, mem_singleton]
    constructor
    · rintro ⟨_, h⟩; exact h.symm
    · rintro rfl; exact ⟨Nat.lt_two_pow_self, rfl⟩
  rw [popcount, this, card_singleton]

theorem popcount_pair {a b : ℕ} (h : a ≠ b) : popcount (2 ^ a + 2 ^ b) = 2 := by
  have : (range (2 ^ a + 2 ^ b)).filter (fun i => (2 ^ a + 2 ^ b).testBit i) = {a, b} := by
    ext i
    simp only [mem_filter, mem_range, testBit_pair h, mem_insert, mem_singleton]
    constructor
    · exact fun h => h.2
    · intro hi
      refine ⟨?_, hi⟩
      have h1 := @Nat.lt_two_pow_self a
      have h2 := @Nat.lt_two_pow_self b
      rcases hi with rfl | rfl <;> omega
  rw [popcount, this, card_pair h]

/-- a pair mask determines its two variables -/
theorem pair_inj {a b c d : ℕ} (hab : a ≠ b) (hcd : c ≠ d) (h : 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have k : ∀ i, (i = a ∨ i = b) ↔ (i = c ∨ i = d) := fun i => by
    rw [← testBit_pair hab, ← testBit_pair hcd, h]
  have := k a; have := k b; have := k c; have := k d
  omega

/-- if the symmetric difference of two pairs is a pair, the two pairs share exactly one element and the third
pair consists of the other two -/
theorem pair_xor_cases {a b c d p q : ℕ} (n1 : a ≠ b) (n2 : c ≠ d) (n3 : p ≠ q)
    (key : ∀ i : ℕ, (i = p ∨ i = q) ↔ ¬ ((i = a ∨ i = b) ↔ (i = c ∨ i = d))) :
    (a = c ∧ ((p = b ∧ q = d) ∨ (p = d ∧ q = b))) ∨ (a = d ∧ ((p = b ∧ q = c) ∨ (p = c ∧ q = b))) ∨
      (b = c ∧ ((p = a ∧ q = d) ∨ (p = d ∧ q = a))) ∨ (b = d ∧ ((p = a ∧ q = c) ∨ (p = c ∧ q = a))) := by
  have inAB : ∀ i, (i = a ∨ i = b) → ¬ (i = c ∨ i = d) → (i = p ∨ i = q) :=
    fun i h1 h2 => (key i).mpr fun hh => h2 (hh.mp h1)
  have inCD : ∀ i, (i = c ∨ i = d) → ¬ (i = a ∨ i = b) → (i = p ∨ i = q) :=
    fun i h1 h2 => (key i).mpr fun hh => h2 (hh.mpr h1)
  have out : ∀ i, (i = a ∨ i = b) → (i = c ∨ i = d) → ¬ (i = p ∨ i = q) :=
    fun i h1 h2 h3 => (key i).mp h3 ⟨fun _ => h2, fun _ => h1⟩
  have hp : (p = a ∨ p = b) ∨ (p = c ∨ p = d) := by
    by_contra hh
    exact (key p).mp (Or.inl rfl) ⟨fun h => absurd (Or.inl h) hh, fun h => absurd (Or.inr h) hh⟩
  clear key
  by_cases e1 : a = c
  · have na := out a (Or.inl rfl) (Or.inl e1)
    have nbd : b ≠ d := fun e => by
      have nb := out b (Or.inr rfl) (Or.inr e)
      omega
    have hb := inAB b (Or.inr rfl) (by omega)
    have hd := inCD d (Or.inr rfl) (by omega)
    refine Or.inl ⟨e1, ?_⟩
    omega
  by_cases e2 : a = d
  · have na := out a (Or.inl rfl) (Or.inr e2)
    have nbc : b ≠ c := fun e => by
      have nb := out b (Or.inr rfl) (Or.inl e)
      omega
    have hb := inAB b (Or.inr rfl) (by omega)
    have hc := inCD c (Or.inl rfl) (by omega)
    refine Or.inr (Or.inl ⟨e2, ?_⟩)
    omega
  by_cases e3 : b = c
  · have nb := out b (Or.inr rfl) (Or.inl e3)
    have ha := inAB a (Or.inl rfl) (by omega)
    have hd := inCD d (Or.inr rfl) (by omega)
    refine Or.inr (Or.inr (Or.inl ⟨e3, ?_⟩))
    omega
  by_cases e4 : b = d
  · have nb := out b (Or.inr rfl) (Or.inr e4)
    have ha := inAB a (Or.inl rfl) (by omega)
    have hc := inCD c (Or.inl rfl) (by omega)
    refine Or.inr (Or.inr (Or.inr ⟨e4, ?_⟩))
    omega
  · exfalso
    have ha := inAB a (Or.inl rfl) (by omega)
    have hb := inAB b (Or.inr rfl) (by omega)
    have hc := inCD c (Or.inl rfl) (by omega)
    have hd := inCD d (Or.inr rfl) (by omega)
    omega

/-! ## Terms as vectors over `ZMod 2` -/

/-- the space of terms over the variables `x_0, ..., x_{n-1}` -/
abbrev Vec (n : ℕ) := Fin n → ZMod 2

/-- the vector of a mask -/
def vec (m : ℕ) : Vec n := fun i => if m.testBit i then 1 else 0

theorem vec_xor (a b : ℕ) : (vec (a ^^^ b) : Vec n) = vec a + vec b := by
  funext i
  simp only [vec, Pi.add_apply, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> decide

theorem vec_pair {a b : Fin n} (h : a ≠ b) :
    (vec (2 ^ (a : ℕ) + 2 ^ (b : ℕ)) : Vec n) = Pi.single a 1 + Pi.single b 1 := by
  funext i
  have hv : (a : ℕ) ≠ b := fun e => h (Fin.ext e)
  simp only [vec, testBit_pair hv, Pi.add_apply, Pi.single_apply, Fin.val_inj]
  by_cases h1 : i = a <;> by_cases h2 : i = b
  · exact absurd (h1.symm.trans h2) h
  · simp [h1, h]
  · simp [h2, Ne.symm h]
  · simp [h1, h2]

theorem vec_add_self (x : Vec n) : x + x = 0 := by
  funext i; exact CharTwo.add_self_eq_zero (x i)

theorem finrank_sup_span_le (E : Submodule (ZMod 2) (Vec n)) (v : Vec n) :
    finrank (ZMod 2) ↥(E ⊔ Submodule.span (ZMod 2) {v}) ≤ finrank (ZMod 2) E + 1 := by
  refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ?_ _)
  exact (finrank_span_le_card ({v} : Set (Vec n))).trans (by simp)

/-- the graph `adj` is connected: any two vertices are joined by a walk -/
def Connected (adj : Fin n → Fin n → Bool) : Prop :=
  ∀ a b, Relation.ReflTransGen (fun x y => adj x y = true) a b

/-- a subspace that contains all edge vectors of a connected graph has dimension at least `n - 1` -/
theorem connected_finrank {adj : Fin n → Fin n → Bool} (hc : Connected adj) (S : Submodule (ZMod 2) (Vec n))
    (hS : ∀ a b, a ≠ b → adj a b = true → (vec (2 ^ (a : ℕ) + 2 ^ (b : ℕ)) : Vec n) ∈ S) :
    n ≤ finrank (ZMod 2) S + 1 := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · exact Nat.zero_le _
  obtain ⟨v⟩ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h1 : ∀ a, (Pi.single a 1 + Pi.single v 1 : Vec n) ∈ S := by
    intro a
    have p := hc v a
    induction p with
    | refl => rw [vec_add_self]; exact S.zero_mem
    | @tail b c _ hbc ih =>
      by_cases e : b = c
      · subst e; exact ih
      · have h := S.add_mem (hS b c e hbc) ih
        rw [vec_pair e] at h
        have e2 : (Pi.single b 1 + Pi.single c 1 + (Pi.single b 1 + Pi.single v 1) : Vec n) =
            Pi.single c 1 + Pi.single v 1 + (Pi.single b 1 + Pi.single b 1) := by abel
        rwa [e2, vec_add_self, add_zero] at h
  have h2 : S ⊔ Submodule.span (ZMod 2) {(Pi.single v 1 : Vec n)} = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun (ZMod 2) (Fin n)).span_eq, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    have hv : (Pi.single v 1 : Vec n) ∈ Submodule.span (ZMod 2) {(Pi.single v 1 : Vec n)} :=
      Submodule.mem_span_singleton_self _
    have h := (S ⊔ Submodule.span (ZMod 2) {(Pi.single v 1 : Vec n)}).add_mem
      (Submodule.mem_sup_left (h1 a)) (Submodule.mem_sup_right hv)
    rw [add_assoc, vec_add_self, add_zero] at h
    simpa [Pi.basisFun_apply] using h
  have h3 := finrank_sup_span_le S (Pi.single v 1)
  rw [h2, finrank_top, Module.finrank_fin_fun] at h3
  exact h3

/-! ## Gates with their input, control and output -/

/-- the gates of a circuit as triples (input, control, output): the content of the target wire before the gate,
the content of the control wire, and the new content of the target wire -/
def steps : (Fin n → ℕ) → List (Fin n × Fin n) → List (ℕ × ℕ × ℕ)
  | _, [] => []
  | r, g :: gs => (r g.2, r g.1, r g.2 ^^^ r g.1) :: steps (apply r g) gs

theorem apply_target (r : Fin n → ℕ) (g : Fin n × Fin n) : apply r g g.2 = r g.2 ^^^ r g.1 := by
  simp [apply]

theorem apply_other (r : Fin n → ℕ) (g : Fin n × Fin n) {w : Fin n} (h : w ≠ g.2) : apply r g w = r w := by
  simp [apply, h]

/-- the outputs of the gates are the terms of `trace` -/
theorem steps_out (net : List (Fin n × Fin n)) :
    ∀ r : Fin n → ℕ, (steps r net).map (fun s => s.2.2) = trace r net := by
  induction net with
  | nil => intro r; rfl
  | cons g gs ih => intro r; simp [steps, trace, ih, apply_target]

theorem steps_length (net : List (Fin n × Fin n)) : ∀ r : Fin n → ℕ, (steps r net).length = net.length := by
  induction net with
  | nil => intro r; rfl
  | cons g gs ih => intro r; simp [steps, ih]

/-- the output of a gate is the xor of its input and its control -/
theorem steps_xor (net : List (Fin n × Fin n)) :
    ∀ r : Fin n → ℕ, ∀ s ∈ steps r net, s.2.2 = s.1 ^^^ s.2.1 := by
  induction net with
  | nil => intro r s hs; simp [steps] at hs
  | cons g gs ih =>
    intro r s hs
    simp only [steps, List.mem_cons] at hs
    rcases hs with rfl | hs
    · rfl
    · exact ih _ s hs

/-! ## The potential -/

/-- add the term `o` to the subspace if it is even -/
def grow (E : Submodule (ZMod 2) (Vec n)) (o : ℕ) : Submodule (ZMod 2) (Vec n) :=
  if Even (popcount o) then E ⊔ Submodule.span (ZMod 2) {vec o} else E

/-- the subspace `E` together with all even outputs of the circuit -/
def evenSpan : Submodule (ZMod 2) (Vec n) → (Fin n → ℕ) → List (Fin n × Fin n) → Submodule (ZMod 2) (Vec n)
  | E, _, [] => E
  | E, r, g :: gs => evenSpan (grow E (r g.2 ^^^ r g.1)) (apply r g) gs

/-- the number of wires that hold a pair -/
def pairCount (r : Fin n → ℕ) : ℕ := (univ.filter fun w => popcount (r w) = 2).card

/-- the number of gates whose output is not a pair -/
def nb (r : Fin n → ℕ) (net : List (Fin n × Fin n)) : ℕ :=
  (steps r net).countP (fun s => popcount s.2.2 ≠ 2)

/-- every even term on a wire lies in `E` -/
def Inv (E : Submodule (ZMod 2) (Vec n)) (r : Fin n → ℕ) : Prop :=
  ∀ w, Even (popcount (r w)) → vec (r w) ∈ E

theorem grow_of_even (E : Submodule (ZMod 2) (Vec n)) {o : ℕ} (h : Even (popcount o)) :
    grow E o = E ⊔ Submodule.span (ZMod 2) {vec o} := by
  simp [grow, h]

theorem grow_of_odd (E : Submodule (ZMod 2) (Vec n)) {o : ℕ} (h : ¬ Even (popcount o)) : grow E o = E := by
  simp [grow, h]

theorem le_grow (E : Submodule (ZMod 2) (Vec n)) (o : ℕ) : E ≤ grow E o := by
  by_cases h : Even (popcount o)
  · rw [grow_of_even E h]; exact le_sup_left
  · rw [grow_of_odd E h]

theorem mem_grow (E : Submodule (ZMod 2) (Vec n)) {o : ℕ} (h : Even (popcount o)) : vec o ∈ grow E o := by
  rw [grow_of_even E h]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)

theorem grow_of_mem {E : Submodule (ZMod 2) (Vec n)} {o : ℕ} (h : vec o ∈ E) : grow E o = E := by
  by_cases h' : Even (popcount o)
  · rw [grow_of_even E h']; exact sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr h)
  · exact grow_of_odd E h'

theorem finrank_grow_le (E : Submodule (ZMod 2) (Vec n)) (o : ℕ) :
    finrank (ZMod 2) (grow E o) ≤ finrank (ZMod 2) E + 1 := by
  by_cases h : Even (popcount o)
  · rw [grow_of_even E h]; exact finrank_sup_span_le E _
  · rw [grow_of_odd E h]; exact Nat.le_succ _

theorem inv_step {E : Submodule (ZMod 2) (Vec n)} {r : Fin n → ℕ} (h : Inv E r) (g : Fin n × Fin n) :
    Inv (grow E (r g.2 ^^^ r g.1)) (apply r g) := by
  intro w hw
  by_cases e : w = g.2
  · subst e; rw [apply_target] at hw ⊢; exact mem_grow _ hw
  · rw [apply_other r g e] at hw ⊢; exact le_grow _ _ (h w hw)

/-- a gate changes the number of pair wires by the pair status of its output minus that of its input -/
theorem pairCount_apply (r : Fin n → ℕ) (g : Fin n × Fin n) :
    pairCount (apply r g) + (if popcount (r g.2) = 2 then 1 else 0) =
      pairCount r + (if popcount (r g.2 ^^^ r g.1) = 2 then 1 else 0) := by
  unfold pairCount
  rw [card_filter, card_filter, ← add_sum_erase univ _ (mem_univ g.2),
    ← add_sum_erase univ (fun w => if popcount (r w) = 2 then 1 else 0) (mem_univ g.2)]
  have : ∑ w ∈ univ.erase g.2, (if popcount (apply r g w) = 2 then 1 else 0) =
      ∑ w ∈ univ.erase g.2, (if popcount (r w) = 2 then 1 else 0) :=
    sum_congr rfl fun w hw => by rw [apply_other r g (ne_of_mem_erase hw)]
  rw [this, apply_target]
  split_ifs <;> omega

/-- if the input and the output of a gate are even, the output already lies in `E` -/
theorem step_grow {E : Submodule (ZMod 2) (Vec n)} {r : Fin n → ℕ} (h : Inv E r) (g : Fin n × Fin n)
    (hf : Even (popcount (r g.2))) (ho : Even (popcount (r g.2 ^^^ r g.1))) :
    grow E (r g.2 ^^^ r g.1) = E := by
  have hc : Even (popcount (r g.1)) := ((even_popcount_xor _ _).mp ho).mp hf
  apply grow_of_mem
  rw [vec_xor]; exact E.add_mem (h _ hf) (h _ hc)

/-- one gate does not decrease the potential -/
theorem step_le {E : Submodule (ZMod 2) (Vec n)} {r : Fin n → ℕ} (h : Inv E r) (g : Fin n × Fin n) :
    finrank (ZMod 2) (grow E (r g.2 ^^^ r g.1)) + pairCount r ≤
      finrank (ZMod 2) E + (if popcount (r g.2 ^^^ r g.1) = 2 then 0 else 1) + pairCount (apply r g) := by
  have hc := pairCount_apply r g
  have ha := finrank_grow_le E (r g.2 ^^^ r g.1)
  by_cases hf : popcount (r g.2) = 2
  · have he : grow E (r g.2 ^^^ r g.1) = E := by
      by_cases ho : Even (popcount (r g.2 ^^^ r g.1))
      · exact step_grow h g (by rw [hf]; exact even_two) ho
      · exact grow_of_odd E ho
    rw [he]; simp only [hf, ↓reduceIte] at hc
    split_ifs at hc ⊢ <;> omega
  · simp only [hf, ↓reduceIte] at hc
    split_ifs at hc ⊢ <;> omega

/-- a gate with a non-pair input that keeps the potential has an odd input and an even output -/
theorem step_tight {E : Submodule (ZMod 2) (Vec n)} {r : Fin n → ℕ} (h : Inv E r) (g : Fin n × Fin n)
    (hf : popcount (r g.2) ≠ 2)
    (ht : finrank (ZMod 2) E + (if popcount (r g.2 ^^^ r g.1) = 2 then 0 else 1) + pairCount (apply r g) ≤
      finrank (ZMod 2) (grow E (r g.2 ^^^ r g.1)) + pairCount r) :
    ¬ Even (popcount (r g.2)) ∧ Even (popcount (r g.2 ^^^ r g.1)) := by
  have hc := pairCount_apply r g
  simp only [hf, ↓reduceIte] at hc
  have hne : grow E (r g.2 ^^^ r g.1) ≠ E := by
    intro he; rw [he] at ht
    split_ifs at hc ht <;> omega
  have ho : Even (popcount (r g.2 ^^^ r g.1)) := by
    by_contra ho; exact hne (grow_of_odd E ho)
  exact ⟨fun hfe => hne (step_grow h g hfe ho), ho⟩

theorem nb_cons (r : Fin n → ℕ) (g : Fin n × Fin n) (gs : List (Fin n × Fin n)) :
    nb r (g :: gs) = (if popcount (r g.2 ^^^ r g.1) = 2 then 0 else 1) + nb (apply r g) gs := by
  simp only [nb, steps, List.countP_cons, decide_eq_true_eq]
  by_cases h : popcount (r g.2 ^^^ r g.1) = 2 <;> simp [h, add_comm]

/-- the potential `NB + P - dim E` does not decrease along a circuit -/
theorem potential_le (net : List (Fin n × Fin n)) :
    ∀ (E : Submodule (ZMod 2) (Vec n)) (r : Fin n → ℕ), Inv E r →
      finrank (ZMod 2) (evenSpan E r net) + pairCount r ≤
        finrank (ZMod 2) E + nb r net + pairCount (run r net) := by
  induction net with
  | nil =>
    intro E r _
    show finrank (ZMod 2) E + pairCount r ≤ finrank (ZMod 2) E + 0 + pairCount r
    omega
  | cons g gs ih =>
    intro E r h
    have h1 := step_le h g
    have h2 := ih _ _ (inv_step h g)
    show finrank (ZMod 2) (evenSpan (grow E (r g.2 ^^^ r g.1)) (apply r g) gs) + pairCount r ≤
      finrank (ZMod 2) E + nb r (g :: gs) + pairCount (run (apply r g) gs)
    rw [nb_cons]
    omega

/-- if the potential is the same at both ends, every gate with a non-pair input has an odd input and an even
output -/
theorem tight (net : List (Fin n × Fin n)) :
    ∀ (E : Submodule (ZMod 2) (Vec n)) (r : Fin n → ℕ), Inv E r →
      finrank (ZMod 2) E + nb r net + pairCount (run r net) ≤
        finrank (ZMod 2) (evenSpan E r net) + pairCount r →
      ∀ s ∈ steps r net, popcount s.1 ≠ 2 → ¬ Even (popcount s.1) ∧ Even (popcount s.2.2) := by
  induction net with
  | nil => intro E r _ _ s hs; simp [steps] at hs
  | cons g gs ih =>
    intro E r h ht s hs
    have h1 := step_le h g
    have h2 := potential_le gs _ _ (inv_step h g)
    have ht' : finrank (ZMod 2) E + nb r (g :: gs) + pairCount (run (apply r g) gs) ≤
        finrank (ZMod 2) (evenSpan (grow E (r g.2 ^^^ r g.1)) (apply r g) gs) + pairCount r := ht
    rw [nb_cons] at ht'
    simp only [steps, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact fun hf => step_tight h g hf (by omega)
    · exact ih _ _ (inv_step h g) (by omega) s hs

theorem le_evenSpan (net : List (Fin n × Fin n)) :
    ∀ (E : Submodule (ZMod 2) (Vec n)) (r : Fin n → ℕ), E ≤ evenSpan E r net := by
  induction net with
  | nil => intro E r; exact le_rfl
  | cons g gs ih => intro E r; exact (le_grow _ _).trans (ih _ _)

/-- every even output lies in the final subspace -/
theorem mem_evenSpan (net : List (Fin n × Fin n)) :
    ∀ (E : Submodule (ZMod 2) (Vec n)) (r : Fin n → ℕ), ∀ x ∈ trace r net, Even (popcount x) →
      vec x ∈ evenSpan E r net := by
  induction net with
  | nil => intro E r x hx; simp [trace] at hx
  | cons g gs ih =>
    intro E r x hx he
    simp only [trace, List.mem_cons, apply_target] at hx
    rcases hx with rfl | hx
    · exact le_evenSpan gs _ _ (mem_grow _ he)
    · exact ih _ _ x hx he

/-! ## Counting -/

/-- the number of pair outputs is at least the number of edges, and in the case of equality every pair output
is an edge -/
theorem edge_pairs (adj : Fin n → Fin n → Bool) (T : List ℕ)
    (hT : ∀ a b, adj a b = true → 2 ^ (a : ℕ) + 2 ^ (b : ℕ) ∈ T) :
    edgeCount adj ≤ T.countP (fun x => popcount x = 2) ∧
    (T.countP (fun x => popcount x = 2) ≤ edgeCount adj → ∀ x ∈ T, popcount x = 2 →
      ∃ a b : Fin n, adj a b = true ∧ x = 2 ^ (a : ℕ) + 2 ^ (b : ℕ)) := by
  classical
  let P := univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ adj p.1 p.2 = true)
  let S := P.image (fun p => 2 ^ (p.1 : ℕ) + 2 ^ (p.2 : ℕ))
  let L := T.filter (fun x => popcount x = 2)
  have hPm : ∀ p, p ∈ P ↔ p.1 < p.2 ∧ adj p.1 p.2 = true := fun p => by simp [P]
  have hcard : S.card = edgeCount adj := by
    refine card_image_of_injOn fun p hp q hq e => ?_
    have h1 := Fin.lt_def.mp ((hPm p).mp hp).1
    have h2 := Fin.lt_def.mp ((hPm q).mp hq).1
    have := pair_inj (Nat.ne_of_lt h1) (Nat.ne_of_lt h2) e
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hsub : S ⊆ L.toFinset := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    have hp' := (hPm p).mp hp
    simp only [L, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨hT _ _ hp'.2, popcount_pair (Nat.ne_of_lt (Fin.lt_def.mp hp'.1))⟩
  have hlen : L.toFinset.card ≤ L.length := List.toFinset_card_le L
  have hcp : T.countP (fun x => popcount x = 2) = L.length := List.countP_eq_length_filter
  have hle := card_le_card hsub
  refine ⟨by omega, fun hle' x hx hx2 => ?_⟩
  have heq : S = L.toFinset := eq_of_subset_of_card_le hsub (by omega)
  have hxS : x ∈ S := by rw [heq]; simp [L, hx, hx2]
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hxS
  exact ⟨p.1, p.2, ((hPm p).mp hp).2, rfl⟩

theorem nb_add (net : List (Fin n × Fin n)) :
    ∀ r : Fin n → ℕ, nb r net + (trace r net).countP (fun x => popcount x = 2) = net.length := by
  induction net with
  | nil => intro r; simp [nb, steps, trace]
  | cons g gs ih =>
    intro r
    have := ih (apply r g)
    rw [nb_cons]
    simp only [trace, List.countP_cons, apply_target, List.length_cons, decide_eq_true_eq]
    split_ifs <;> omega

/-- the pair inputs and the pair outputs of a circuit balance with the pair wires at its two ends -/
theorem pair_in_out (net : List (Fin n × Fin n)) :
    ∀ r : Fin n → ℕ, (steps r net).countP (fun s => popcount s.1 = 2) + pairCount (run r net) =
      (steps r net).countP (fun s => popcount s.2.2 = 2) + pairCount r := by
  induction net with
  | nil => intro r; simp [steps, run]
  | cons g gs ih =>
    intro r
    have h1 := ih (apply r g)
    have h2 := pairCount_apply r g
    simp only [steps, run, List.countP_cons, decide_eq_true_eq]
    split_ifs at h2 ⊢ <;> omega

theorem countP_split {α : Type*} (l : List α) (p q : α → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ s ∈ l, p s ↔ ¬ q s) : l.countP p + l.countP q = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h1 := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    have ha := h a List.mem_cons_self
    simp only [List.countP_cons, List.length_cons, decide_eq_true_eq]
    by_cases hq : q a
    · have hp : ¬ p a := fun hp => ha.mp hp hq
      simp only [hp, hq, ↓reduceIte]; omega
    · have hp : p a := ha.mpr hq
      simp only [hp, hq, ↓reduceIte]; omega

/-! ## The lower bound and perfect networks -/

theorem init_inv : Inv (⊥ : Submodule (ZMod 2) (Vec n)) init := by
  intro w hw
  have h1 : popcount ((init : Fin n → ℕ) w) = 1 := popcount_two_pow _
  rw [h1] at hw; exact absurd hw (by decide)

theorem span_bound {adj : Fin n → Fin n → Bool} (hc : Connected adj) {net : List (Fin n × Fin n)}
    (h : IsGPN adj net) :
    n ≤ finrank (ZMod 2) (evenSpan (⊥ : Submodule (ZMod 2) (Vec n)) init net) + 1 :=
  connected_finrank hc _ fun a b hab hadj =>
    mem_evenSpan net _ _ _ (h.2.2 a b hadj)
      (by rw [popcount_pair (fun e => hab (Fin.ext e))]; exact even_two)

/-- a graphic parity network of a connected graph has at least `n - 1` gates whose output is not a pair -/
theorem nb_lower {adj : Fin n → Fin n → Bool} (hc : Connected adj) {net : List (Fin n × Fin n)}
    (h : IsGPN adj net) : n ≤ nb init net + 1 := by
  have h1 := potential_le net ⊥ init init_inv
  have h2 := span_bound hc h
  rw [h.2.1, finrank_bot] at h1
  omega

/-- Lower bound: a graphic parity network of a connected graph with `m` edges has at least `m + n - 1` gates -/
theorem gate_lower_bound {adj : Fin n → Fin n → Bool} (hc : Connected adj) {net : List (Fin n × Fin n)}
    (h : IsGPN adj net) : edgeCount adj + n - 1 ≤ net.length := by
  have h1 := nb_lower hc h
  have h2 := (edge_pairs adj _ h.2.2).1
  have h3 := nb_add net init
  omega

/-- in a perfect network every gate with a non-pair input has an odd input and an even output -/
theorem forward {adj : Fin n → Fin n → Bool} (hc : Connected adj) {net : List (Fin n × Fin n)}
    (h : IsGPN adj net) (hl : net.length = edgeCount adj + n - 1) :
    ∀ s ∈ steps init net, popcount s.1 ≠ 2 → ¬ Even (popcount s.1) ∧ Even (popcount s.2.2) := by
  have h2 := span_bound hc h
  have h3 := (edge_pairs adj _ h.2.2).1
  have h4 := nb_add net init
  refine tight net ⊥ init init_inv ?_
  rw [h.2.1, finrank_bot]
  omega

/-! ## The reversed network -/

theorem apply_apply (r : Fin n → ℕ) {g : Fin n × Fin n} (hg : g.1 ≠ g.2) : apply (apply r g) g = r := by
  funext w
  by_cases e : w = g.2
  · subst e; rw [apply_target, apply_target, apply_other r g hg, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  · rw [apply_other _ g e, apply_other r g e]

theorem run_append (l₁ l₂ : List (Fin n × Fin n)) :
    ∀ r : Fin n → ℕ, run r (l₁ ++ l₂) = run (run r l₁) l₂ := by
  induction l₁ with
  | nil => intro r; rfl
  | cons g gs ih => intro r; simp [run, ih]

theorem steps_append (l₁ l₂ : List (Fin n × Fin n)) :
    ∀ r : Fin n → ℕ, steps r (l₁ ++ l₂) = steps r l₁ ++ steps (run r l₁) l₂ := by
  induction l₁ with
  | nil => intro r; rfl
  | cons g gs ih => intro r; simp [steps, run, ih]

/-- the reversed circuit undoes the circuit -/
theorem run_reverse (net : List (Fin n × Fin n)) :
    (∀ g ∈ net, g.1 ≠ g.2) → ∀ r : Fin n → ℕ, run (run r net) net.reverse = r := by
  induction net with
  | nil => intro _ r; rfl
  | cons g gs ih =>
    intro h r
    rw [List.reverse_cons, run_append]
    simp only [run]
    rw [ih (fun g hg => h g (List.mem_cons_of_mem _ hg)), apply_apply r (h g List.mem_cons_self)]

/-- the gates of the reversed circuit are the gates of the circuit in reverse order, with input and output
exchanged -/
theorem steps_reverse (net : List (Fin n × Fin n)) :
    (∀ g ∈ net, g.1 ≠ g.2) → ∀ r : Fin n → ℕ,
      steps (run r net) net.reverse = ((steps r net).map fun s => (s.2.2, s.2.1, s.1)).reverse := by
  induction net with
  | nil => intro _ r; rfl
  | cons g gs ih =>
    intro h r
    have hg := h g List.mem_cons_self
    have hgs := fun g hg => h g (List.mem_cons_of_mem _ hg)
    rw [List.reverse_cons, steps_append]
    simp only [run, steps, List.map_cons, List.reverse_cons]
    rw [ih hgs, run_reverse gs hgs, apply_target, apply_other r g hg, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- a term on a wire stays on a wire or is the input of a later gate -/
theorem wire_consumed (net : List (Fin n × Fin n)) :
    ∀ (r : Fin n → ℕ) (x : ℕ), (∃ w, r w = x) →
      (∃ w, run r net w = x) ∨ ∃ s ∈ steps r net, s.1 = x := by
  induction net with
  | nil => intro r x h; exact Or.inl h
  | cons g gs ih =>
    rintro r x ⟨w, rfl⟩
    by_cases e : w = g.2
    · subst e; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    · rcases ih (apply r g) (r w) ⟨w, apply_other r g e⟩ with h | ⟨s, hs, hx⟩
      · exact Or.inl h
      · exact Or.inr ⟨s, List.mem_cons_of_mem _ hs, hx⟩

/-- an output stays on a wire or is the input of a later gate -/
theorem trace_consumed (net : List (Fin n × Fin n)) :
    ∀ (r : Fin n → ℕ) (x : ℕ), x ∈ trace r net →
      (∃ w, run r net w = x) ∨ ∃ s ∈ steps r net, s.1 = x := by
  induction net with
  | nil => intro r x h; simp [trace] at h
  | cons g gs ih =>
    intro r x hx
    simp only [trace, List.mem_cons] at hx
    have key : (∃ w, run (apply r g) gs w = x) ∨ ∃ s ∈ steps (apply r g) gs, s.1 = x := by
      rcases hx with rfl | hx
      · exact wire_consumed gs _ _ ⟨g.2, rfl⟩
      · exact ih _ _ hx
    rcases key with h | ⟨s, hs, hx⟩
    · exact Or.inl h
    · exact Or.inr ⟨s, List.mem_cons_of_mem _ hs, hx⟩

/-- the reversal of a graphic parity network of a graph without loops is a graphic parity network of the same
graph -/
theorem isGPN_reverse {adj : Fin n → Fin n → Bool} (hirr : ∀ a, adj a a = false)
    {net : List (Fin n × Fin n)} (h : IsGPN adj net) : IsGPN adj net.reverse := by
  have hrun := run_reverse net h.1 init
  rw [h.2.1] at hrun
  have hst := steps_reverse net h.1 init
  rw [h.2.1] at hst
  refine ⟨fun g hg => h.1 g (List.mem_reverse.mp hg), hrun, fun a b hab => ?_⟩
  have hne : (a : ℕ) ≠ b := fun e => by
    rw [Fin.ext e, hirr] at hab; exact Bool.false_ne_true hab
  rcases trace_consumed net init _ (h.2.2 a b hab) with ⟨w, hw⟩ | ⟨s, hs, hx⟩
  · rw [h.2.1] at hw
    have hw' : 2 ^ (w : ℕ) = 2 ^ (a : ℕ) + 2 ^ (b : ℕ) := hw
    have h1 := popcount_two_pow (w : ℕ)
    rw [hw', popcount_pair hne] at h1
    omega
  · rw [← steps_out, hst, ← hx]
    simp only [List.map_reverse, List.map_map, List.mem_reverse, List.mem_map]
    exact ⟨s, hs, rfl⟩

/-- in a perfect network of a connected graph without loops, a non-pair input is odd with an even output, and a
non-pair output is odd with an even input -/
theorem perfect_steps {adj : Fin n → Fin n → Bool} (hirr : ∀ a, adj a a = false) (hc : Connected adj)
    {net : List (Fin n × Fin n)} (h : IsGPN adj net) (hl : net.length = edgeCount adj + n - 1) :
    ∀ s ∈ steps init net,
      (popcount s.1 ≠ 2 → ¬ Even (popcount s.1) ∧ Even (popcount s.2.2)) ∧
      (popcount s.2.2 ≠ 2 → ¬ Even (popcount s.2.2) ∧ Even (popcount s.1)) := by
  intro s hs
  refine ⟨forward hc h hl s hs, ?_⟩
  have hr := forward hc (isGPN_reverse hirr h) (by rw [List.length_reverse]; exact hl)
  have hst := steps_reverse net h.1 init
  rw [h.2.1] at hst
  rw [hst] at hr
  exact hr (s.2.2, s.2.1, s.1) (List.mem_reverse.mpr (List.mem_map.mpr ⟨s, hs, rfl⟩))

/-! ## Main theorems -/

/-- (ii) In a perfect network of a connected graph without loops, every term on a target wire that is not a
pair has an odd number of variables. -/
theorem perfect_odd {adj : Fin n → Fin n → Bool} (hirr : ∀ a, adj a a = false) (hc : Connected adj)
    {net : List (Fin n × Fin n)} (h : IsGPN adj net) (hl : net.length = edgeCount adj + n - 1) :
    ∀ x ∈ trace init net, popcount x ≠ 2 → Odd (popcount x) := by
  intro x hx h2
  rw [← steps_out] at hx
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
  exact Nat.not_even_iff_odd.mp ((perfect_steps hirr hc h hl s hs).2 h2).1

/-- (i) In a perfect network of a connected graph without loops, no gate has a non-pair input and a non-pair
output. -/
theorem perfect_no_double {adj : Fin n → Fin n → Bool} (hirr : ∀ a, adj a a = false) (hc : Connected adj)
    {net : List (Fin n × Fin n)} (h : IsGPN adj net) (hl : net.length = edgeCount adj + n - 1) :
    ∀ s ∈ steps init net, popcount s.1 = 2 ∨ popcount s.2.2 = 2 := by
  intro s hs
  by_contra hcon
  obtain ⟨h1, h2⟩ := not_or.mp hcon
  have hp := perfect_steps hirr hc h hl s hs
  exact (hp.2 h2).1 (hp.1 h1).2

/-- the wires read by the gates satisfy every property that holds for the initial wires and for all outputs -/
theorem wires_of_outputs (G : ℕ → Prop) (net : List (Fin n × Fin n)) :
    ∀ r : Fin n → ℕ, (∀ w, G (r w)) → (∀ s ∈ steps r net, G s.2.2) →
      ∀ s ∈ steps r net, G s.1 ∧ G s.2.1 := by
  induction net with
  | nil => intro r _ _ s hs; simp [steps] at hs
  | cons g gs ih =>
    intro r hr ho s hs
    simp only [steps, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact ⟨hr _, hr _⟩
    · refine ih (apply r g) (fun w => ?_) (fun s hs => ho s (List.mem_cons_of_mem _ hs)) s hs
      by_cases e : w = g.2
      · subst e; rw [apply_target]
        exact ho (r g.2, r g.1, r g.2 ^^^ r g.1) List.mem_cons_self
      · rw [apply_other r g e]; exact hr w

/-- (iii) In a perfect network of a connected graph without loops, a gate whose input and output are pairs is a
triangle gate: its input, control and output are the edges `xy`, `yz` and `xz` of a triangle. -/
theorem perfect_triangle {adj : Fin n → Fin n → Bool} (hsym : ∀ a b, adj a b = adj b a)
    (hirr : ∀ a, adj a a = false) (hc : Connected adj)
    {net : List (Fin n × Fin n)} (h : IsGPN adj net) (hl : net.length = edgeCount adj + n - 1) :
    ∀ s ∈ steps init net, popcount s.1 = 2 → popcount s.2.2 = 2 →
      ∃ x y z : Fin n, adj x y = true ∧ adj y z = true ∧ adj x z = true ∧
        s.1 = 2 ^ (x : ℕ) + 2 ^ (y : ℕ) ∧ s.2.1 = 2 ^ (y : ℕ) + 2 ^ (z : ℕ) ∧
        s.2.2 = 2 ^ (x : ℕ) + 2 ^ (z : ℕ) := by
  intro s hs hf ho
  let G : ℕ → Prop := fun x =>
    (popcount x = 2 → ∃ a b : Fin n, adj a b = true ∧ x = 2 ^ (a : ℕ) + 2 ^ (b : ℕ)) ∧
      (popcount x = 2 ∨ ¬ Even (popcount x))
  have hcp : (trace init net).countP (fun x => popcount x = 2) ≤ edgeCount adj := by
    have h1 := nb_lower hc h
    have h3 := nb_add net init
    omega
  have hedge := (edge_pairs adj _ h.2.2).2 hcp
  have hG0 : ∀ w, G ((init : Fin n → ℕ) w) := fun w => by
    have h1 : popcount ((init : Fin n → ℕ) w) = 1 := popcount_two_pow _
    exact ⟨fun h => by omega, Or.inr (by rw [h1]; decide)⟩
  have hGo : ∀ s ∈ steps init net, G s.2.2 := fun s hs => by
    have hx : s.2.2 ∈ trace init net := by
      rw [← steps_out]; exact List.mem_map.mpr ⟨s, hs, rfl⟩
    refine ⟨hedge _ hx, ?_⟩
    by_cases h2 : popcount s.2.2 = 2
    · exact Or.inl h2
    · exact Or.inr ((perfect_steps hirr hc h hl s hs).2 h2).1
  have hGs := wires_of_outputs G net init hG0 hGo s hs
  have hGoo := hGo s hs
  have hx := steps_xor net init s hs
  obtain ⟨f, cc, o⟩ := s
  have hGf : G f := hGs.1
  have hGc : G cc := hGs.2
  have hGo' : G o := hGoo
  have hx' : o = f ^^^ cc := hx
  have hf' : popcount f = 2 := hf
  have ho' : popcount o = 2 := ho
  show ∃ x y z : Fin n, adj x y = true ∧ adj y z = true ∧ adj x z = true ∧
    f = 2 ^ (x : ℕ) + 2 ^ (y : ℕ) ∧ cc = 2 ^ (y : ℕ) + 2 ^ (z : ℕ) ∧ o = 2 ^ (x : ℕ) + 2 ^ (z : ℕ)
  have hce : Even (popcount cc) := by
    have e := even_popcount_xor f cc
    rw [← hx', ho', hf'] at e
    exact (e.mp even_two).mp even_two
  have hc2 : popcount cc = 2 := hGc.2.resolve_right (not_not.mpr hce)
  obtain ⟨a, b, hab, hfa⟩ := hGf.1 hf'
  obtain ⟨c, d, hcd, hca⟩ := hGc.1 hc2
  obtain ⟨p, q, hpq, hoa⟩ := hGo'.1 ho'
  have ne : ∀ {u v : Fin n}, adj u v = true → (u : ℕ) ≠ v := fun {u v} huv e => by
    rw [Fin.ext e, hirr] at huv; exact Bool.false_ne_true huv
  have key : ∀ i : ℕ, (i = p ∨ i = q) ↔ ¬ ((i = a ∨ i = b) ↔ (i = c ∨ i = d)) := fun i => by
    rw [← testBit_pair (ne hpq), ← testBit_pair (ne hab), ← testBit_pair (ne hcd), ← hoa, ← hfa, ← hca,
      hx', Nat.testBit_xor]
    cases f.testBit i <;> cases cc.testBit i <;> simp
  have mk : ∀ x y z u v : Fin n, adj x y = true → adj y z = true → adj u v = true →
      (((u : ℕ) = x ∧ (v : ℕ) = z) ∨ ((u : ℕ) = z ∧ (v : ℕ) = x)) →
      f = 2 ^ (x : ℕ) + 2 ^ (y : ℕ) → cc = 2 ^ (y : ℕ) + 2 ^ (z : ℕ) → o = 2 ^ (u : ℕ) + 2 ^ (v : ℕ) →
      ∃ x y z : Fin n, adj x y = true ∧ adj y z = true ∧ adj x z = true ∧
        f = 2 ^ (x : ℕ) + 2 ^ (y : ℕ) ∧ cc = 2 ^ (y : ℕ) + 2 ^ (z : ℕ) ∧ o = 2 ^ (x : ℕ) + 2 ^ (z : ℕ) := by
    intro x y z u v h1 h2 h3 hd e1 e2 e3
    refine ⟨x, y, z, h1, h2, ?_, e1, e2, ?_⟩
    · rcases hd with ⟨d1, d2⟩ | ⟨d1, d2⟩
      · rw [← Fin.ext d1, ← Fin.ext d2]; exact h3
      · rw [← Fin.ext d1, ← Fin.ext d2, hsym]; exact h3
    · rcases hd with ⟨d1, d2⟩ | ⟨d1, d2⟩
      · rw [e3, d1, d2]
      · rw [e3, d1, d2, add_comm]
  have D := pair_xor_cases (ne hab) (ne hcd) (ne hpq) key
  rcases D with ⟨e, hd⟩ | ⟨e, hd⟩ | ⟨e, hd⟩ | ⟨e, hd⟩
  · have E : a = c := Fin.ext e
    exact mk b a d p q (by rw [hsym]; exact hab) (by rw [E]; exact hcd) hpq hd (by rw [hfa, add_comm])
      (by rw [hca, E]) hoa
  · have E : a = d := Fin.ext e
    exact mk b a c p q (by rw [hsym]; exact hab) (by rw [E, hsym]; exact hcd) hpq hd
      (by rw [hfa, add_comm]) (by rw [hca, E, add_comm]) hoa
  · have E : b = c := Fin.ext e
    exact mk a b d p q hab (by rw [E]; exact hcd) hpq hd hfa (by rw [hca, E]) hoa
  · have E : b = d := Fin.ext e
    exact mk a b c p q hab (by rw [E, hsym]; exact hcd) hpq hd hfa (by rw [hca, E, add_comm]) hoa

/-- Corollary: a connected triangle-free graph without loops that has a perfect network has `n - 1` edges. -/
theorem perfect_triangle_free {adj : Fin n → Fin n → Bool} (hsym : ∀ a b, adj a b = adj b a)
    (hirr : ∀ a, adj a a = false) (hc : Connected adj)
    (htf : ∀ x y z, adj x y = true → adj y z = true → adj x z = true → False)
    {net : List (Fin n × Fin n)} (h : IsGPN adj net) (hl : net.length = edgeCount adj + n - 1) :
    edgeCount adj = n - 1 := by
  have hio : ∀ s ∈ steps init net, (popcount s.1 = 2 ↔ ¬ popcount s.2.2 = 2) := fun s hs => by
    constructor
    · intro hf ho
      obtain ⟨x, y, z, h1, h2, h3, _⟩ := perfect_triangle hsym hirr hc h hl s hs hf ho
      exact htf x y z h1 h2 h3
    · intro ho; exact (perfect_no_double hirr hc h hl s hs).resolve_right ho
  have hin := pair_in_out net init
  rw [h.2.1] at hin
  have hlen := countP_split (steps init net) (fun s => popcount s.1 = 2) (fun s => popcount s.2.2 = 2) hio
  rw [steps_length] at hlen
  have hout : (steps init net).countP (fun s => popcount s.2.2 = 2) =
      (trace init net).countP (fun x => popcount x = 2) := by
    rw [← steps_out, List.countP_map]; rfl
  have h1 := nb_lower hc h
  have h3 := nb_add net init
  have h4 := (edge_pairs adj _ h.2.2).1
  omega

/-! ## Non-vacuity -/

/-- a graph with a vertex adjacent to all others is connected -/
theorem connected_of_hub (adj : Fin n → Fin n → Bool) (c : Fin n)
    (h : ∀ a, a ≠ c → adj a c = true ∧ adj c a = true) : Connected adj := by
  intro a b
  have ha : Relation.ReflTransGen (fun x y => adj x y = true) a c := by
    by_cases e : a = c
    · subst e; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (h a e).1
  have hb : Relation.ReflTransGen (fun x y => adj x y = true) c b := by
    by_cases e : b = c
    · subst e; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (h b e).2
  exact ha.trans hb

/-- the triangle -/
def k3 (a b : Fin 3) : Bool := decide (a ≠ b)

/-- a perfect network of the triangle: 5 gates -/
def k3Net : List (Fin 3 × Fin 3) := [(1, 2), (0, 1), (1, 2), (0, 1), (0, 2)]

/-- a network of the triangle with 6 gates -/
def k3Long : List (Fin 3 × Fin 3) := [(0, 1), (1, 2), (0, 2), (1, 2), (0, 2), (0, 1)]

/-- the path on 3 vertices -/
def p3 (a b : Fin 3) : Bool := decide ((a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a)

/-- a perfect network of the path: 4 gates -/
def p3Net : List (Fin 3 × Fin 3) := [(0, 1), (2, 1), (0, 1), (2, 1)]

/-- the hypotheses of the main theorems hold for the triangle with `k3Net` -/
theorem k3_perfect : (∀ a b, k3 a b = k3 b a) ∧ (∀ a, k3 a a = false) ∧ Connected k3 ∧ IsGPN k3 k3Net ∧
    k3Net.length = edgeCount k3 + 3 - 1 :=
  ⟨by decide, by decide, connected_of_hub k3 0 (by decide), by unfold IsGPN; exact ⟨by decide, by decide, by decide⟩,
    by decide⟩

/-- `perfect_triangle` has content: `k3Net` contains a gate with pair input and pair output -/
theorem k3Net_pair_gate : ∃ s ∈ steps init k3Net, popcount s.1 = 2 ∧ popcount s.2.2 = 2 := by decide

/-- `perfect_no_double` and `perfect_odd` have content: the conclusion of `perfect_no_double` fails for the
network `k3Long` of the triangle, which has one gate more -/
theorem k3Long_double : IsGPN k3 k3Long ∧ ∃ s ∈ steps init k3Long, popcount s.1 ≠ 2 ∧ popcount s.2.2 ≠ 2 :=
  ⟨by unfold IsGPN; exact ⟨by decide, by decide, by decide⟩, by decide⟩

/-- the hypotheses of the main theorems hold for the graph `W` with `wNet` -/
theorem w_perfect : (∀ a b, wAdj a b = wAdj b a) ∧ (∀ a, wAdj a a = false) ∧ Connected wAdj ∧
    IsGPN wAdj wNet ∧ wNet.length = edgeCount wAdj + 7 - 1 :=
  ⟨wAdj_symm_irrefl.1, wAdj_symm_irrefl.2, connected_of_hub wAdj 6 (by decide), wNet_isGPN, wNet_length⟩

/-- the hypotheses of `perfect_triangle_free` hold for the path on 3 vertices with `p3Net` -/
theorem p3_perfect : (∀ a b, p3 a b = p3 b a) ∧ (∀ a, p3 a a = false) ∧ Connected p3 ∧
    (∀ x y z, p3 x y = true → p3 y z = true → p3 x z = true → False) ∧ IsGPN p3 p3Net ∧
    p3Net.length = edgeCount p3 + 3 - 1 :=
  ⟨by decide, by decide, connected_of_hub p3 1 (by decide), by decide,
    by unfold IsGPN; exact ⟨by decide, by decide, by decide⟩, by decide⟩

/-- the triangle has 3 edges, so the conclusion of `perfect_triangle_free` fails without its hypothesis on
triangles -/
theorem k3_edges : edgeCount k3 ≠ 3 - 1 := by decide

end GraphicParity
