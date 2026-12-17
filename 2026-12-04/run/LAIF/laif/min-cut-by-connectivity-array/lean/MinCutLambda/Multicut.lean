import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max

/-!
# Partitions below the cap of a cut certificate

A multigraph is given by a finite set of edge indices `E` with endpoints `ends e`. A subset `H ⊆ E` is a
`k`-certificate if every vertex set has at least `min k c` edges of `H` across it, where `c` counts the edges
of `E` across it. For a labelling `g` of the vertices, `cost S g` is the set of edges of `S` whose ends get
different labels.

* `cost_eq_of_lt`: if `H` is a `k`-certificate and fewer than `k` edges of `H` join different labels, then
  `H` and `E` have the same such edges. So a cheap partition in the certificate has the same cost in the
  multigraph.
* `min_cost_eq`: if some feasible labelling has cost below `k` in the multigraph, the least cost over a
  family of labellings is the same in `H` and in `E`.
-/

namespace MinCutLambda

variable {ι V L : Type*} [DecidableEq V] [DecidableEq L]

/-- Edges of `S` with exactly one end in `X`. -/
def cross (ends : ι → V × V) (S : Finset ι) (X : Finset V) : Finset ι :=
  S.filter (fun e => ((ends e).1 ∈ X ∧ (ends e).2 ∉ X) ∨ ((ends e).1 ∉ X ∧ (ends e).2 ∈ X))

/-- Edges of `S` whose ends get different labels under `g`. -/
def cost (ends : ι → V × V) (S : Finset ι) (g : V → L) : Finset ι :=
  S.filter (fun e => g (ends e).1 ≠ g (ends e).2)

/-- `H ⊆ E` keeps at least `min k c` edges across every set with `c` edges across it in `E`. -/
def IsCert (ends : ι → V × V) (E H : Finset ι) (k : ℕ) : Prop :=
  H ⊆ E ∧ ∀ X : Finset V, min k (cross ends E X).card ≤ (cross ends H X).card

theorem cost_mono (ends : ι → V × V) {H E : Finset ι} (h : H ⊆ E) (g : V → L) :
    cost ends H g ⊆ cost ends E g := Finset.filter_subset_filter _ h

/-- Below the cap, the certificate and the multigraph have the same edges between different labels. -/
theorem cost_eq_of_lt [Fintype V] (ends : ι → V × V) {E H : Finset ι} {k : ℕ} (hc : IsCert ends E H k)
    (g : V → L) (hk : (cost ends H g).card < k) : cost ends H g = cost ends E g := by
  apply Finset.Subset.antisymm (cost_mono ends hc.1 g)
  intro e he
  obtain ⟨heE, hne⟩ := Finset.mem_filter.1 he
  set X : Finset V := Finset.univ.filter (fun v => g v = g (ends e).1) with hX
  -- every edge of `H` across `X` joins different labels
  have hsub : cross ends H X ⊆ cost ends H g := by
    intro f hf
    obtain ⟨hfH, hfx⟩ := Finset.mem_filter.1 hf
    refine Finset.mem_filter.2 ⟨hfH, ?_⟩
    simp only [hX, Finset.mem_filter, Finset.mem_univ, true_and] at hfx
    rcases hfx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · intro h; exact h2 (h ▸ h1)
    · intro h; exact h1 (h.symm ▸ h2)
  have hHE : cross ends H X ⊆ cross ends E X := Finset.filter_subset_filter _ hc.1
  have hlt : (cross ends H X).card < k := lt_of_le_of_lt (Finset.card_le_card hsub) hk
  have hcard : (cross ends E X).card ≤ (cross ends H X).card := by
    have := hc.2 X
    rcases le_total k (cross ends E X).card with h | h
    · rw [min_eq_left h] at this; omega
    · rwa [min_eq_right h] at this
  have heq : cross ends H X = cross ends E X := Finset.eq_of_subset_of_card_le hHE hcard
  have heX : e ∈ cross ends E X := by
    refine Finset.mem_filter.2 ⟨heE, Or.inl ⟨?_, ?_⟩⟩
    · simp [hX]
    · simp only [hX, Finset.mem_filter, Finset.mem_univ, true_and]; exact fun h => hne h.symm
  rw [← heq] at heX
  exact hsub heX

/-- If some labelling of a family costs less than `k` in `E`, a labelling of least cost in `H` has the
same cost in `E` and has least cost in `E` too. -/
theorem min_cost_eq [Fintype V] (ends : ι → V × V) {E H : Finset ι} {k : ℕ} (hc : IsCert ends E H k)
    (G : Finset (V → L)) (g₀ : V → L) (hg₀ : g₀ ∈ G) (hlow : (cost ends E g₀).card < k) :
    ∃ g ∈ G, (cost ends H g).card = (cost ends E g).card ∧
      ∀ g' ∈ G, (cost ends E g).card ≤ (cost ends E g').card := by
  obtain ⟨g, hg, hmin⟩ := Finset.exists_min_image G (fun g => (cost ends H g).card) ⟨g₀, hg₀⟩
  have hle : ∀ g' : V → L, (cost ends H g').card ≤ (cost ends E g').card :=
    fun g' => Finset.card_le_card (cost_mono ends hc.1 g')
  have hk : (cost ends H g).card < k := lt_of_le_of_lt (le_trans (hmin g₀ hg₀) (hle g₀)) hlow
  have heq := cost_eq_of_lt ends hc g hk
  refine ⟨g, hg, by rw [heq], fun g' hg' => ?_⟩
  rw [← heq]; exact le_trans (hmin g' hg') (hle g')

end MinCutLambda
