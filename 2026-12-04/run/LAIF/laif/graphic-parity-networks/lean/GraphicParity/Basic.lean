import Mathlib.Data.Fintype.Lattice
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Prod

/-!
# A perpane graph without a perfect cancellation ordering

Graphic parity networks and perfect cancellation orderings as in arXiv:2509.10070, Sections 2 and 2.2.
Wires are `Fin n`; the content of a wire is a bit mask over the input variables (bit `i` is `x_i`), and a gate
`(c, t)` is a CNOT with control `c` and target `t`, which replaces the mask of `t` by its xor with the mask of `c`.

The graph `W` is `K_{3,3}` with sides `{0, 4, 5}` and `{1, 2, 3}` plus the vertex `6`, adjacent to all others.
`main` states: `W` has a graphic parity network of `m + n - 1 = 21` gates, and no perfect cancellation ordering.
-/

namespace GraphicParity

variable {n : ℕ}

/-- one CNOT gate `(control, target)` -/
def apply (r : Fin n → ℕ) (g : Fin n × Fin n) : Fin n → ℕ :=
  Function.update r g.2 (r g.2 ^^^ r g.1)

/-- the input state: wire `i` holds `x_i` -/
def init : Fin n → ℕ := fun i => 2 ^ (i : ℕ)

/-- the final wire contents -/
def run : (Fin n → ℕ) → List (Fin n × Fin n) → (Fin n → ℕ)
  | r, [] => r
  | r, g :: gs => run (apply r g) gs

/-- the new term on the target wire after each gate -/
def trace : (Fin n → ℕ) → List (Fin n × Fin n) → List ℕ
  | _, [] => []
  | r, g :: gs => (apply r g) g.2 :: trace (apply r g) gs

/-- a graphic parity network for the graph `adj`: every gate has distinct wires, every edge term `x_a ⊕ x_b`
appears on some target wire, and every wire holds its input at the end -/
def IsGPN (adj : Fin n → Fin n → Bool) (net : List (Fin n × Fin n)) : Prop :=
  (∀ g ∈ net, g.1 ≠ g.2) ∧ run init net = init ∧
    ∀ a b : Fin n, adj a b = true → 2 ^ (a : ℕ) + 2 ^ (b : ℕ) ∈ trace init net

/-- number of edges -/
def edgeCount (adj : Fin n → Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ adj p.1 p.2 = true)).card

/-- `a` and `b` lie in the same component of `G - v` -/
def SameComp (adj : Fin n → Fin n → Bool) (v : Fin n) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen (fun x y => adj x y = true ∧ x ≠ v ∧ y ≠ v)

/-- `u` is a neighbour of `v` that comes after `v` -/
def Later (adj : Fin n → Fin n → Bool) (pos : Fin n → ℕ) (v u : Fin n) : Prop :=
  adj v u = true ∧ pos v < pos u

/-- perfect cancellation ordering (arXiv:2509.10070, Sec. 2.2), given by the positions `pos` of the vertices:
for every `v` and every component `C` of `G - v`, any two later neighbours of `v` in `C` that are consecutive
among the later neighbours of `v` in `C` are adjacent -/
def IsPCO (adj : Fin n → Fin n → Bool) (pos : Fin n → ℕ) : Prop :=
  Function.Injective pos ∧
    ∀ v a b, Later adj pos v a → Later adj pos v b → SameComp adj v a b → pos a < pos b →
      (∀ c, Later adj pos v c → SameComp adj v a c → ¬ (pos a < pos c ∧ pos c < pos b)) → adj a b = true

/-- consecutive non-adjacent later neighbours violate the ordering: some later neighbour lies between them -/
theorem between {adj : Fin n → Fin n → Bool} {pos : Fin n → ℕ} (h : IsPCO adj pos) {v a b : Fin n}
    (ha : Later adj pos v a) (hb : Later adj pos v b) (hab : SameComp adj v a b) (hlt : pos a < pos b)
    (hn : adj a b = false) : ∃ c, Later adj pos v c ∧ pos a < pos c ∧ pos c < pos b := by
  by_contra hc
  push Not at hc
  have := h.2 v a b ha hb hab hlt (fun c hc' _ hbt => by have := hc c hc' hbt.1; omega)
  simp [hn] at this

/-- three pairwise non-adjacent later neighbours of `v` in one component, in increasing order, with at most one
further later neighbour `z`, contradict a perfect cancellation ordering: `z` would have to lie in both gaps -/
theorem three {adj : Fin n → Fin n → Bool} {pos : Fin n → ℕ} (h : IsPCO adj pos) {v y₁ y₂ y₃ z : Fin n}
    (h₁ : Later adj pos v y₁) (h₂ : Later adj pos v y₂) (h₃ : Later adj pos v y₃)
    (s₁₂ : SameComp adj v y₁ y₂) (s₂₃ : SameComp adj v y₂ y₃)
    (n₁₂ : adj y₁ y₂ = false) (n₂₃ : adj y₂ y₃ = false)
    (hall : ∀ c, Later adj pos v c → c = y₁ ∨ c = y₂ ∨ c = y₃ ∨ c = z)
    (o₁ : pos y₁ < pos y₂) (o₂ : pos y₂ < pos y₃) : False := by
  obtain ⟨c, hc, hc₁, hc₂⟩ := between h h₁ h₂ s₁₂ o₁ n₁₂
  obtain ⟨d, hd, hd₁, hd₂⟩ := between h h₂ h₃ s₂₃ o₂ n₂₃
  rcases hall c hc with rfl | rfl | rfl | rfl <;> rcases hall d hd with rfl | rfl | rfl | rfl <;> omega

/-! ## The graph `W` -/

/-- side of `K_{3,3}`: `true` for `{0, 4, 5}` -/
def side (a : Fin 7) : Bool := a = 0 || a = 4 || a = 5

/-- `W`: `K_{3,3}` plus the universal vertex `6` (7 vertices, 15 edges) -/
def wAdj (a b : Fin 7) : Bool := a ≠ b && (a = 6 || b = 6 || side a != side b)

/-- the other side of `v ∈ K_{3,3}` -/
def opp (v : Fin 7) : Fin 7 × Fin 7 × Fin 7 := if side v then (1, 2, 3) else (0, 4, 5)

/-- the 21 gates `(control, target)` -/
def wNet : List (Fin 7 × Fin 7) :=
  [(0,1), (0,2), (0,6), (3,4), (0,3), (6,1), (6,3), (2,6), (0,2), (2,5), (3,4),
   (6,5), (5,3), (1,5), (4,1), (6,4), (2,4), (2,6), (4,1), (1,5), (5,3)]

theorem wAdj_symm_irrefl : (∀ a b, wAdj a b = wAdj b a) ∧ ∀ a, wAdj a a = false := by decide

theorem wEdges : edgeCount wAdj = 15 := by decide

theorem wNet_isGPN : IsGPN wAdj wNet := by
  unfold IsGPN; exact ⟨by decide, by decide, by decide⟩

theorem wNet_length : wNet.length = edgeCount wAdj + 7 - 1 := by
  rw [wEdges]; rfl

/-- the facts about `K_{3,3}` used below, checked for each `v ≠ 6` -/
theorem opp_facts : ∀ v : Fin 7, v ≠ 6 →
    let y₁ := (opp v).1; let y₂ := (opp v).2.1; let y₃ := (opp v).2.2
    (wAdj v y₁ ∧ wAdj v y₂ ∧ wAdj v y₃) ∧
    (wAdj y₁ y₂ = false ∧ wAdj y₂ y₁ = false ∧ wAdj y₂ y₃ = false ∧ wAdj y₃ y₂ = false ∧
      wAdj y₁ y₃ = false ∧ wAdj y₃ y₁ = false) ∧
    (y₁ ≠ 6 ∧ y₂ ≠ 6 ∧ y₃ ≠ 6) ∧ (y₁ ≠ y₂ ∧ y₂ ≠ y₃ ∧ y₁ ≠ y₃) ∧
    (∀ u, wAdj v u = true → u = y₁ ∨ u = y₂ ∨ u = y₃ ∨ u = 6) := by
  decide

theorem ne_of_adj {a b : Fin 7} (h : wAdj a b = true) : a ≠ b := by
  intro e; subst e; simp [wAdj_symm_irrefl.2 a] at h

theorem via6 {v a b : Fin 7} (hv : v ≠ 6) (ha : a ≠ 6) (hb : b ≠ 6) (hav : a ≠ v) (hbv : b ≠ v) :
    SameComp wAdj v a b := by
  have h6 : ∀ x : Fin 7, x ≠ 6 → wAdj x 6 = true ∧ wAdj 6 x = true := by decide
  exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single ⟨(h6 a ha).1, hav, hv.symm⟩)
    ⟨(h6 b hb).2, hv.symm, hbv⟩

/-- if the three vertices of the other side of `v ∈ K_{3,3}` all come after `v`, the ordering fails -/
theorem fail_at {pos : Fin 7 → ℕ} (h : IsPCO wAdj pos) {v : Fin 7} (hv : v ≠ 6)
    (hl : ∀ u, u ≠ 6 → wAdj v u = true → pos v < pos u) : False := by
  obtain ⟨⟨a₁, a₂, a₃⟩, ⟨n₁₂, n₂₁, n₂₃, n₃₂, n₁₃, n₃₁⟩, ⟨e₁, e₂, e₃⟩, ⟨d₁₂, d₂₃, d₁₃⟩, hall⟩ := opp_facts v hv
  generalize (opp v).1 = y₁ at *
  generalize (opp v).2.1 = y₂ at *
  generalize (opp v).2.2 = y₃ at *
  have L : ∀ y, y ≠ 6 → wAdj v y = true → Later wAdj pos v y := fun y hy hy' => ⟨hy', hl y hy hy'⟩
  have S : ∀ a b, a ≠ 6 → b ≠ 6 → wAdj v a = true → wAdj v b = true → SameComp wAdj v a b :=
    fun a b ha hb ha' hb' => via6 hv ha hb (ne_of_adj ha').symm (ne_of_adj hb').symm
  have L₁ := L y₁ e₁ a₁; have L₂ := L y₂ e₂ a₂; have L₃ := L y₃ e₃ a₃
  have hall' : ∀ c, Later wAdj pos v c → c = y₁ ∨ c = y₂ ∨ c = y₃ ∨ c = 6 := fun c hc => hall c hc.1
  have p₁₂ : pos y₁ ≠ pos y₂ := fun e => d₁₂ (h.1 e)
  have p₂₃ : pos y₂ ≠ pos y₃ := fun e => d₂₃ (h.1 e)
  have p₁₃ : pos y₁ ≠ pos y₃ := fun e => d₁₃ (h.1 e)
  rcases Nat.lt_or_gt_of_ne p₁₂ with o₁₂ | o₁₂ <;> rcases Nat.lt_or_gt_of_ne p₂₃ with o₂₃ | o₂₃ <;>
    rcases Nat.lt_or_gt_of_ne p₁₃ with o₁₃ | o₁₃
  all_goals first
    | omega
    | exact three (z := 6) h L₁ L₂ L₃ (S _ _ e₁ e₂ a₁ a₂) (S _ _ e₂ e₃ a₂ a₃) n₁₂ n₂₃
        (fun c hc => by rcases hall' c hc with e | e | e | e <;> simp only [e, true_or, or_true]) o₁₂ o₂₃
    | exact three (z := 6) h L₁ L₃ L₂ (S _ _ e₁ e₃ a₁ a₃) (S _ _ e₃ e₂ a₃ a₂) n₁₃ n₃₂
        (fun c hc => by rcases hall' c hc with e | e | e | e <;> simp only [e, true_or, or_true]) o₁₃ o₂₃
    | exact three (z := 6) h L₂ L₁ L₃ (S _ _ e₂ e₁ a₂ a₁) (S _ _ e₁ e₃ a₁ a₃) n₂₁ n₁₃
        (fun c hc => by rcases hall' c hc with e | e | e | e <;> simp only [e, true_or, or_true]) o₁₂ o₁₃
    | exact three (z := 6) h L₂ L₃ L₁ (S _ _ e₂ e₃ a₂ a₃) (S _ _ e₃ e₁ a₃ a₁) n₂₃ n₃₁
        (fun c hc => by rcases hall' c hc with e | e | e | e <;> simp only [e, true_or, or_true]) o₂₃ o₁₃
    | exact three (z := 6) h L₃ L₁ L₂ (S _ _ e₃ e₁ a₃ a₁) (S _ _ e₁ e₂ a₁ a₂) n₃₁ n₁₂
        (fun c hc => by rcases hall' c hc with e | e | e | e <;> simp only [e, true_or, or_true]) o₁₃ o₁₂
    | exact three (z := 6) h L₃ L₂ L₁ (S _ _ e₃ e₂ a₃ a₂) (S _ _ e₂ e₁ a₂ a₁) n₃₂ n₂₁
        (fun c hc => by rcases hall' c hc with e | e | e | e <;> simp only [e, true_or, or_true]) o₂₃ o₁₂

/-- `W` has no perfect cancellation ordering: the first vertex, or the second if the first is `6`, has the three
vertices of the other side of `K_{3,3}` as later neighbours -/
theorem no_pco : ∀ pos : Fin 7 → ℕ, ¬ IsPCO wAdj pos := by
  intro pos h
  obtain ⟨f, hf⟩ := Finite.exists_min pos
  by_cases hf6 : f = 6
  · have : Nonempty {x : Fin 7 // x ≠ 6} := ⟨⟨0, by decide⟩⟩
    obtain ⟨s, hs⟩ := Finite.exists_min (fun x : {x : Fin 7 // x ≠ 6} => pos x)
    exact fail_at h s.2 fun u hu hsu =>
      lt_of_le_of_ne (hs ⟨u, hu⟩) fun e => ne_of_adj hsu (h.1 e)
  · exact fail_at h hf6 fun u _ hu => lt_of_le_of_ne (hf u) fun e => ne_of_adj hu (h.1 e)

/-- Main theorem: `W` is perpane (a graphic parity network with `m + n - 1` gates, the lower bound of
arXiv:2509.10070, Thm 1.1) and is not a perfect cancellation graph, a counterexample to Conjecture 1 there -/
theorem main : IsGPN wAdj wNet ∧ wNet.length = edgeCount wAdj + 7 - 1 ∧ ∀ pos, ¬ IsPCO wAdj pos :=
  ⟨wNet_isGPN, wNet_length, no_pco⟩

/-! ## Non-vacuity -/

/-- the ordering notion has content: the triangle with the identity order is a perfect cancellation ordering -/
theorem pco_triangle : IsPCO (fun a b : Fin 3 => decide (a ≠ b)) (fun i => (i : ℕ)) := by
  refine ⟨Fin.val_injective, fun v a b _ _ _ hlt _ => ?_⟩
  simp only [decide_eq_true_eq]; intro e; subst e; omega

/-- the network notion has content: the empty circuit is no graphic parity network for `W` -/
theorem not_gpn_nil : ¬ IsGPN wAdj [] := by
  unfold IsGPN; decide

/-- dropping the last gate breaks the network -/
theorem not_gpn_dropLast : ¬ IsGPN wAdj wNet.dropLast := by
  unfold IsGPN; decide

end GraphicParity
