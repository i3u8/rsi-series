import Mathlib

/-!
# Rank counting for recurrent threshold networks with a fixed input

A network of neurons `ι` receives a fixed input `x : X` and an index `y : Y`. With the randomness
fixed, neuron `u` fires in round `τ + 1` exactly when `c τ y s u ≤ θ u x`, where `s` is the firing
pattern of round `τ` and `θ u x` is the potential that `u` receives from the input. The input
acts on `u` only through the position of `θ u x` among the thresholds, and this bounds the number
of inputs that the network can tell apart.
-/

noncomputable section

namespace NeuroRam

open Finset

/-- A recurrent threshold network with fixed randomness. -/
structure Net (ι X Y : Type*) where
  /-- potential of neuron `u` from the input `x` -/
  θ : ι → X → ℝ
  /-- threshold of neuron `u` in round `τ + 1`, given the index and the pattern of round `τ` -/
  c : ℕ → Y → (ι → Bool) → ι → ℝ

variable {ι X Y : Type*}

/-- One round. -/
def Net.step (N : Net ι X Y) (τ : ℕ) (x : X) (y : Y) (s : ι → Bool) : ι → Bool :=
  fun u => decide (N.c τ y s u ≤ N.θ u x)

/-- Firing pattern of round `τ`; all neurons are silent in round 0. -/
def Net.state (N : Net ι X Y) (x : X) (y : Y) : ℕ → (ι → Bool)
  | 0 => fun _ => false
  | τ + 1 => N.step τ x y (N.state x y τ)

/-- Two inputs lie on the same side of every threshold of the first `t` rounds. -/
def Net.Same (N : Net ι X Y) (t : ℕ) (x x' : X) : Prop :=
  ∀ τ < t, ∀ y s u, (N.c τ y s u ≤ N.θ u x ↔ N.c τ y s u ≤ N.θ u x')

/-- Ranks decide: inputs on the same side of all thresholds have the same firing patterns. -/
theorem state_eq (N : Net ι X Y) (t : ℕ) (x x' : X) (h : N.Same t x x') (y : Y) :
    ∀ τ ≤ t, N.state x y τ = N.state x' y τ := by
  intro τ
  induction τ with
  | zero => intro _; rfl
  | succ τ ih =>
    intro hτ
    have ih' := ih (by omega)
    funext u
    simp only [Net.state, Net.step]
    rw [ih']
    exact decide_eq_decide.mpr (h τ (by omega) y _ u)

/-- The elements of a finite set below `a` are determined by their number. -/
theorem filter_eq_of_card_eq (T : Finset ℝ) (a a' : ℝ)
    (h : (T.filter (· ≤ a)).card = (T.filter (· ≤ a')).card) :
    T.filter (· ≤ a) = T.filter (· ≤ a') := by
  rcases le_total a a' with h1 | h1
  · exact Finset.eq_of_subset_of_card_le
      (fun c hc => by
        simp only [mem_filter] at hc ⊢
        exact ⟨hc.1, hc.2.trans h1⟩) h.ge
  · exact (Finset.eq_of_subset_of_card_le
      (fun c hc => by
        simp only [mem_filter] at hc ⊢
        exact ⟨hc.1, hc.2.trans h1⟩) h.le).symm

/-- The rank vector of an input with respect to threshold sets `T u`. -/
def rank (N : Net ι X Y) (T : ι → Finset ℝ) (x : X) : ι → ℕ :=
  fun u => ((T u).filter (· ≤ N.θ u x)).card

/-- Equal rank vectors put two inputs on the same side of all thresholds. -/
theorem same_of_rank (N : Net ι X Y) (T : ι → Finset ℝ) (t : ℕ)
    (hT : ∀ τ < t, ∀ y s u, N.c τ y s u ∈ T u) (x x' : X) (h : rank N T x = rank N T x') :
    N.Same t x x' := by
  intro τ hτ y s u
  have hf := filter_eq_of_card_eq (T u) (N.θ u x) (N.θ u x') (congrFun h u)
  have hm := hT τ hτ y s u
  constructor
  · intro hc
    have h1 : N.c τ y s u ∈ (T u).filter (· ≤ N.θ u x) := mem_filter.mpr ⟨hm, hc⟩
    rw [hf] at h1
    exact (mem_filter.mp h1).2
  · intro hc
    have h1 : N.c τ y s u ∈ (T u).filter (· ≤ N.θ u x') := mem_filter.mpr ⟨hm, hc⟩
    rw [← hf] at h1
    exact (mem_filter.mp h1).2

/-- Counting: a set of inputs that the output neuron `out` tells apart pairwise in round `t`
has at most `∏ u, (|T u| + 1)` elements. -/
theorem card_le_prod [Fintype ι] [DecidableEq ι] (N : Net ι X Y) (T : ι → Finset ℝ) (t : ℕ)
    (hT : ∀ τ < t, ∀ y s u, N.c τ y s u ∈ T u) (out : ι) (G : Finset X)
    (hG : ∀ x ∈ G, ∀ x' ∈ G, x ≠ x' → ∃ y, N.state x y t out ≠ N.state x' y t out) :
    G.card ≤ ∏ u, ((T u).card + 1) := by
  have hinj : Set.InjOn (rank N T) (G : Set X) := by
    intro x hx x' hx' h
    by_contra hne
    obtain ⟨y, hy⟩ := hG x (Finset.mem_coe.mp hx) x' (Finset.mem_coe.mp hx') hne
    exact hy (congrFun (state_eq N t x x' (same_of_rank N T t hT x x' h) y t le_rfl) out)
  have hmap : ∀ x ∈ G, rank N T x ∈ Fintype.piFinset (fun u => range ((T u).card + 1)) := by
    intro x _
    rw [Fintype.mem_piFinset]
    intro u
    rw [mem_range]
    exact Nat.lt_succ_of_le (card_filter_le _ _)
  calc G.card ≤ (Fintype.piFinset (fun u => range ((T u).card + 1))).card :=
        card_le_card_of_injOn (rank N T) hmap hinj
    _ = ∏ u, ((T u).card + 1) := by simp [Fintype.card_piFinset]

/-- With at most `M` thresholds per neuron, at most `(M + 1) ^ |ι|` inputs are told apart. -/
theorem card_le_pow [Fintype ι] [DecidableEq ι] (N : Net ι X Y) (T : ι → Finset ℝ) (t M : ℕ)
    (hT : ∀ τ < t, ∀ y s u, N.c τ y s u ∈ T u) (hM : ∀ u, (T u).card ≤ M) (out : ι)
    (G : Finset X)
    (hG : ∀ x ∈ G, ∀ x' ∈ G, x ≠ x' → ∃ y, N.state x y t out ≠ N.state x' y t out) :
    G.card ≤ (M + 1) ^ Fintype.card ι := by
  refine (card_le_prod N T t hT out G hG).trans ?_
  calc ∏ u, ((T u).card + 1) ≤ ∏ _u : ι, (M + 1) :=
        Finset.prod_le_prod' (fun u _ => Nat.succ_le_succ (hM u))
    _ = (M + 1) ^ Fintype.card ι := by simp

end NeuroRam
