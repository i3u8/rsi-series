import Mathlib

/-!
# Pointwise drift of the fluid volume (Lemma 2)

A finite network with nodes `V`, edges `E`, `tail`, `head : E → V` and sink `t`. At one time point of a fluid
instantaneous dynamic equilibrium, `a e` and `d e` are the arrival and departure rates of the queue of edge `e`,
`ν e` its capacity, `u v` the network inflow rate at `v`, `q e` says that edge `e` holds a positive queue, and `Z`
is the set of nodes with fluid label `0`. The hypotheses are the facts used in Lemma 2:

* `hcons`: flow conservation at every node other than `t`;
* `hsink`: edges leaving `t` receive nothing;
* `hq`: a queued edge departs at capacity;
* `hnq`: an edge without queue has arrival rate equal to departure rate;
* `hinact`: an edge leaving `Z` that is not a zero-queue edge inside `Z` is inactive and receives nothing;
* `hcut`: an edge entering `Z` from outside is queued.

`sink_rate`: the rate into the sink is the inflow inside `Z` (without `t`) plus the capacities of the queued
edges ending in `Z`. `drift_eq` and `drift_le`: the volume derivative `∑ u - (rate into the sink)` equals the
inflow outside `Z` minus those capacities, and it is at most `-γ` when the edges entering `Z` have capacity at
least the inflow outside `Z` plus `γ`. `drift_le_nonvacuous` shows that all hypotheses of `drift_le` hold together on a
two-node network with `γ = 1/2`.
-/

open Finset

namespace IdeDrift

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

theorem fiber_sum (S : Finset V) (g : E → V) (f : E → ℝ) :
    ∑ v ∈ S, ∑ e with g e = v, f e = ∑ e with g e ∈ S, f e := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Finset.sum_ite_eq]

theorem sink_rate (tail head : E → V) (t : V) (Z : Finset V) (q : E → Prop) [DecidablePred q]
    (a d ν : E → ℝ) (u : V → ℝ) (ht : t ∈ Z)
    (hcons : ∀ v, v ≠ t → ∑ e with tail e = v, a e = ∑ e with head e = v, d e + u v)
    (hsink : ∀ e, tail e = t → a e = 0)
    (hq : ∀ e, q e → d e = ν e)
    (hnq : ∀ e, ¬ q e → a e = d e)
    (hinact : ∀ e, tail e ∈ Z → (head e ∉ Z ∨ q e) → a e = 0)
    (hcut : ∀ e, tail e ∉ Z → head e ∈ Z → q e) :
    ∑ e with head e = t, d e = ∑ v ∈ Z.erase t, u v + ∑ e with (head e ∈ Z ∧ q e), ν e := by
  -- summed conservation over Z \ {t}
  have hA : ∑ e with tail e ∈ Z.erase t, a e = ∑ e with head e ∈ Z.erase t, d e + ∑ v ∈ Z.erase t, u v := by
    rw [← fiber_sum, ← fiber_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun v hv => hcons v (Finset.ne_of_mem_erase hv))
  -- edgewise identity
  have key : ∀ e : E, ((if head e = t then d e else 0) - (if head e ∈ Z ∧ q e then ν e else 0)) =
      ((if tail e ∈ Z.erase t then a e else 0) - (if head e ∈ Z.erase t then d e else 0)) := by
    intro e
    by_cases hT : tail e ∈ Z
    · by_cases hTt : tail e = t
      · have ha : a e = 0 := hsink e hTt
        by_cases hH : head e ∈ Z
        · by_cases hQ : q e
          · have := hq e hQ
            by_cases hHt : head e = t <;> simp [Finset.mem_erase, ht, hTt, hH, hQ, hHt, ha, this]
          · have hd : d e = 0 := by rw [← hnq e hQ, ha]
            by_cases hHt : head e = t <;> simp [Finset.mem_erase, ht, hTt, hH, hQ, hHt, ha, hd]
        · have hHt : head e ≠ t := fun h => hH (h ▸ ht)
          simp [Finset.mem_erase, ht, hTt, hH, hHt]
      · by_cases hH : head e ∈ Z
        · by_cases hQ : q e
          · have ha : a e = 0 := hinact e hT (Or.inr hQ)
            have := hq e hQ
            by_cases hHt : head e = t <;> simp [Finset.mem_erase, ht, hT, hTt, hH, hQ, hHt, ha, this]
          · have := hnq e hQ
            by_cases hHt : head e = t <;> simp [Finset.mem_erase, ht, hT, hTt, hH, hQ, hHt, this]
        · have ha : a e = 0 := hinact e hT (Or.inl hH)
          have hHt : head e ≠ t := fun h => hH (h ▸ ht)
          simp [Finset.mem_erase, ht, hT, hTt, hH, hHt, ha]
    · have hTt : tail e ≠ t := fun h => hT (h ▸ ht)
      by_cases hH : head e ∈ Z
      · have hQ := hcut e hT hH
        have := hq e hQ
        by_cases hHt : head e = t <;> simp [Finset.mem_erase, ht, hT, hTt, hH, hQ, hHt, this]
      · have hHt : head e ≠ t := fun h => hH (h ▸ ht)
        simp [Finset.mem_erase, ht, hT, hH, hHt]
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset E)) rfl (fun e _ => key e)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_filter] at hsum
  linarith

theorem drift_eq (tail head : E → V) (t : V) (Z : Finset V) (q : E → Prop) [DecidablePred q]
    (a d ν : E → ℝ) (u : V → ℝ) (ht : t ∈ Z) (hut : u t = 0)
    (hcons : ∀ v, v ≠ t → ∑ e with tail e = v, a e = ∑ e with head e = v, d e + u v)
    (hsink : ∀ e, tail e = t → a e = 0)
    (hq : ∀ e, q e → d e = ν e)
    (hnq : ∀ e, ¬ q e → a e = d e)
    (hinact : ∀ e, tail e ∈ Z → (head e ∉ Z ∨ q e) → a e = 0)
    (hcut : ∀ e, tail e ∉ Z → head e ∈ Z → q e) :
    ∑ v, u v - ∑ e with head e = t, d e = ∑ v ∈ Zᶜ, u v - ∑ e with (head e ∈ Z ∧ q e), ν e := by
  rw [sink_rate tail head t Z q a d ν u ht hcons hsink hq hnq hinact hcut]
  have h1 : ∑ v, u v = ∑ v ∈ Z, u v + ∑ v ∈ Zᶜ, u v := (Finset.sum_add_sum_compl Z u).symm
  have h2 : ∑ v ∈ Z, u v = u t + ∑ v ∈ Z.erase t, u v := (Finset.add_sum_erase Z u ht).symm
  rw [h1, h2, hut]; ring

theorem drift_le (tail head : E → V) (t : V) (Z : Finset V) (q : E → Prop) [DecidablePred q]
    (a d ν : E → ℝ) (u : V → ℝ) (γ : ℝ) (ht : t ∈ Z) (hut : u t = 0) (hν : ∀ e, 0 ≤ ν e)
    (hcons : ∀ v, v ≠ t → ∑ e with tail e = v, a e = ∑ e with head e = v, d e + u v)
    (hsink : ∀ e, tail e = t → a e = 0)
    (hq : ∀ e, q e → d e = ν e)
    (hnq : ∀ e, ¬ q e → a e = d e)
    (hinact : ∀ e, tail e ∈ Z → (head e ∉ Z ∨ q e) → a e = 0)
    (hcut : ∀ e, tail e ∉ Z → head e ∈ Z → q e)
    (hcap : ∑ v ∈ Zᶜ, u v + γ ≤ ∑ e with (tail e ∉ Z ∧ head e ∈ Z), ν e) :
    ∑ v, u v - ∑ e with head e = t, d e ≤ -γ := by
  rw [drift_eq tail head t Z q a d ν u ht hut hcons hsink hq hnq hinact hcut]
  have hsub : ∑ e with (tail e ∉ Z ∧ head e ∈ Z), ν e ≤ ∑ e with (head e ∈ Z ∧ q e), ν e := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact ⟨he.2, hcut e he.1 he.2⟩
    · intro e _ _; exact hν e
  linarith

/-- Non-vacuity of `drift_le`: all its hypotheses hold together, with `γ = 1/2 > 0`, on a network with one queued
edge from node `0` to the sink `1`, inflow `1/2` at `0`, capacity `1`, arrival rate `1/2`, departure rate `1` and
`Z = {1}`. -/
theorem drift_le_nonvacuous :
    let tail : Fin 1 → Fin 2 := fun _ => 0
    let head : Fin 1 → Fin 2 := fun _ => 1
    let Z : Finset (Fin 2) := {1}
    let q : Fin 1 → Prop := fun _ => True
    let a : Fin 1 → ℝ := fun _ => 1 / 2
    let d : Fin 1 → ℝ := fun _ => 1
    let ν : Fin 1 → ℝ := fun _ => 1
    let u : Fin 2 → ℝ := ![1 / 2, 0]
    (1 : Fin 2) ∈ Z ∧ u 1 = 0 ∧ (∀ e, 0 ≤ ν e) ∧
    (∀ v, v ≠ 1 → ∑ e with tail e = v, a e = ∑ e with head e = v, d e + u v) ∧
    (∀ e, tail e = 1 → a e = 0) ∧ (∀ e, q e → d e = ν e) ∧ (∀ e, ¬ q e → a e = d e) ∧
    (∀ e, tail e ∈ Z → (head e ∉ Z ∨ q e) → a e = 0) ∧ (∀ e, tail e ∉ Z → head e ∈ Z → q e) ∧
    ∑ v ∈ Zᶜ, u v + 1 / 2 ≤ ∑ e with (tail e ∉ Z ∧ head e ∈ Z), ν e ∧
    ∑ v, u v - ∑ e with head e = 1, d e = -1 / 2 := by
  intro tail head Z q a d ν u
  refine ⟨by simp [Z], by simp [u], fun _ => by norm_num [ν], ?_, fun e h => absurd h (by simp [tail]),
    fun _ _ => rfl, fun _ h => absurd trivial h, fun e h => absurd h (by simp [tail, Z]), fun _ _ _ => trivial, ?_, ?_⟩
  · intro v hv
    have : v = 0 := by fin_cases v <;> simp_all
    subst this; simp [tail, head, a, d, u, Finset.sum_filter]
  · have : Zᶜ = {0} := by ext v; fin_cases v <;> simp [Z]
    rw [this]; simp [tail, head, Z, ν, u, Finset.sum_filter]; norm_num
  · simp [head, d, u, Finset.sum_filter, Fin.sum_univ_two]; norm_num

end IdeDrift
