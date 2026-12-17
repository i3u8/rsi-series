import Mathlib

/-!
# Point queues on an acyclic network empty once the routing settles

Discrete time. Link e runs from node `tail e` to node `head e` with `tail e < head e` (a topological numbering),
has a free-flow delay of `L e` steps and a point queue served at most `cap e` per step. A node's throughput is its
own demand plus what its in-links deliver; it sends the share `α e k` of it into link e. If the splits converge to
α* and the planned flows of α* stay strictly below the capacities, then every queue is empty from some step on and
every node's throughput converges to its planned throughput. From then on every link delivers what entered it
`L e` steps earlier, so every vehicle needs exactly the free-flow time of its path.
-/

open Finset Filter Topology

namespace PriceRouting

/-- One link: once the arrivals stay at least δ below the capacity, the queue is empty from some step on. -/
theorem drain (q b : ℕ → ℝ) (c δ : ℝ) (hδ : 0 < δ)
    (hstep : ∀ k, q (k + 1) = q k + b k - min (q k + b k) c)
    (hb : ∀ᶠ k in atTop, b k ≤ c - δ) : ∀ᶠ k in atTop, q k = 0 := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 hb
  have hnn : ∀ k, 0 ≤ q (k + 1) := fun k => by
    rw [hstep]; have := min_le_left (q k + b k) c; linarith
  have hdec : ∀ j : ℕ, q (K + 1 + j) ≤ max 0 (q (K + 1) - j * δ) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hbk := hK (K + 1 + j) (by omega)
      rw [show K + 1 + (j + 1) = (K + 1 + j) + 1 by omega, hstep]
      rcases le_total (q (K + 1 + j) + b (K + 1 + j)) c with h | h
      · rw [min_eq_left h, sub_self]; exact le_max_left _ _
      · rw [min_eq_right h]
        push_cast
        rcases le_total 0 (q (K + 1) - j * δ) with h0 | h0
        · rw [max_eq_right h0] at ih
          exact le_max_of_le_right (by nlinarith)
        · rw [max_eq_left h0] at ih
          exact le_max_of_le_left (by linarith)
  obtain ⟨j, hj⟩ := exists_nat_gt (q (K + 1) / δ)
  have hzero : q (K + 1 + j) = 0 := by
    have h1 := hdec j
    have : q (K + 1) - j * δ ≤ 0 := by
      have := (div_lt_iff₀ hδ).1 hj; linarith
    rw [max_eq_left this] at h1
    have h2 := hnn (K + j)
    rw [show K + j + 1 = K + 1 + j by omega] at h2
    exact le_antisymm h1 h2
  have hstay : ∀ i, q (K + 1 + j + i) = 0 := by
    intro i
    induction i with
    | zero => simpa using hzero
    | succ i ih =>
      have hbk := hK (K + 1 + j + i) (by omega)
      rw [show K + 1 + j + (i + 1) = (K + 1 + j + i) + 1 by omega, hstep, ih, zero_add,
        min_eq_left (by linarith), sub_self]
  exact eventually_atTop.2 ⟨K + 1 + j, fun k hk => by
    have := hstay (k - (K + 1 + j)); rwa [show K + 1 + j + (k - (K + 1 + j)) = k by omega] at this⟩

/-- The network: nodes `Fin n`, links `Fin m`, numbered so that every link goes up. -/
structure Net (n m : ℕ) where
  tail : Fin m → Fin n
  head : Fin m → Fin n
  up : ∀ e, (tail e : ℕ) < head e
  L : Fin m → ℕ
  cap : Fin m → ℝ

/-- Queues empty and throughputs converge. `r v k`: throughput of node v at step k; `a e k`: inflow into link e;
`b e k`: arrivals at the queue of e (the inflow `L e` steps earlier); `out e k`: what e delivers at its head. -/
theorem queues_empty {n m : ℕ} (N : Net n m) (d : Fin n → ℝ) (α : Fin m → ℕ → ℝ) (αs : Fin m → ℝ)
    (ys : Fin n → ℝ) (r : Fin n → ℕ → ℝ) (a b q out : Fin m → ℕ → ℝ)
    (hr : ∀ v k, r v k = d v + ∑ e ∈ univ.filter (fun e => N.head e = v), out e k)
    (ha : ∀ e k, a e k = r (N.tail e) k * α e k)
    (hb : ∀ e k, b e (k + N.L e) = a e k)
    (hq : ∀ e k, q e (k + 1) = q e k + b e k - min (q e k + b e k) (N.cap e))
    (hout : ∀ e k, out e k = min (q e k + b e k) (N.cap e))
    (hα : ∀ e, Tendsto (α e) atTop (𝓝 (αs e)))
    (hys : ∀ v, ys v = d v + ∑ e ∈ univ.filter (fun e => N.head e = v), ys (N.tail e) * αs e)
    (hcap : ∀ e, ys (N.tail e) * αs e < N.cap e) :
    (∀ v, Tendsto (r v) atTop (𝓝 (ys v))) ∧ ∀ e, ∀ᶠ k in atTop, q e k = 0 := by
  -- a link whose tail throughput converges: its queue empties and it delivers its planned flow
  have link : ∀ e, Tendsto (r (N.tail e)) atTop (𝓝 (ys (N.tail e))) →
      (∀ᶠ k in atTop, q e k = 0) ∧ Tendsto (out e) atTop (𝓝 (ys (N.tail e) * αs e)) := by
    intro e hre
    have hae : Tendsto (a e) atTop (𝓝 (ys (N.tail e) * αs e)) := by
      have := hre.mul (hα e)
      exact this.congr fun k => (ha e k).symm
    have hbe : Tendsto (b e) atTop (𝓝 (ys (N.tail e) * αs e)) :=
      (tendsto_add_atTop_iff_nat (N.L e)).1 (hae.congr fun k => (hb e k).symm)
    set δ := (N.cap e - ys (N.tail e) * αs e) / 2 with hδ
    have hδ0 : 0 < δ := by have := hcap e; rw [hδ]; linarith
    have hlt : ys (N.tail e) * αs e < N.cap e - δ := by rw [hδ]; have := hcap e; linarith
    have hev : ∀ᶠ k in atTop, b e k ≤ N.cap e - δ :=
      (hbe.eventually (gt_mem_nhds hlt)).mono fun k hk => hk.le
    have hq0 := drain (q e) (b e) (N.cap e) δ hδ0 (hq e) hev
    refine ⟨hq0, hbe.congr' ?_⟩
    filter_upwards [hq0, hev] with k h1 h2
    rw [hout, h1, zero_add, min_eq_left (by linarith)]
  -- throughputs converge, by induction along the numbering
  have key : ∀ M, ∀ v : Fin n, (v : ℕ) < M → Tendsto (r v) atTop (𝓝 (ys v)) := by
    intro M
    induction M with
    | zero => intro v hv; omega
    | succ M ih =>
      intro v hv
      have hsum : Tendsto (fun k => ∑ e ∈ univ.filter (fun e => N.head e = v), out e k) atTop
          (𝓝 (∑ e ∈ univ.filter (fun e => N.head e = v), ys (N.tail e) * αs e)) := by
        apply tendsto_finsetSum
        intro e he
        rw [mem_filter] at he
        have := N.up e
        rw [he.2] at this
        exact (link e (ih _ (by omega))).2
      rw [hys v]
      exact (tendsto_const_nhds.add hsum).congr fun k => (hr v k).symm
  have hall : ∀ v, Tendsto (r v) atTop (𝓝 (ys v)) := fun v => key (v + 1) v (by omega)
  exact ⟨hall, fun e => (link e (hall _)).1⟩

end PriceRouting
