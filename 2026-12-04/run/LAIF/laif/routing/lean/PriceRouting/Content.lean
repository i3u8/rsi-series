import PriceRouting.Drain

/-!
# Content of the queue statements

The hypotheses of `queues_empty` hold on every network with positive capacities, a queue that starts
non-empty drains under the margin of `drain`, and without the margin a queue can grow forever, so the
conclusion of `drain` is not automatic.
-/

open Filter

namespace PriceRouting

/-- A queue with initial content 1, no arrivals and capacity 1 satisfies the hypotheses of `drain`. -/
theorem drain_instance : ∃ q b : ℕ → ℝ, q 0 = 1 ∧ (∀ k, q (k + 1) = q k + b k - min (q k + b k) 1) ∧
    ∀ k, b k ≤ 1 - 1 / 2 :=
  ⟨fun k => if k = 0 then 1 else 0, fun _ => 0, by simp,
    fun k => by rcases k with _ | k <;> simp, fun _ => by norm_num⟩

/-- Arrivals 2 at capacity 1: the queue length is k at step k and never empties. -/
theorem drain_needs_margin :
    (∀ k : ℕ, ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 2 - min ((k : ℝ) + 2) 1) ∧
    ¬ ∀ᶠ k in atTop, ((k : ℕ) : ℝ) = 0 := by
  refine ⟨fun k => ?_, fun h => ?_⟩
  · rw [min_eq_right (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])]; push_cast; ring
  · obtain ⟨K, hK⟩ := eventually_atTop.1 h
    have := hK (K + 1) (by omega)
    push_cast at this; linarith [(K.cast_nonneg : (0 : ℝ) ≤ K)]

/-- The hypotheses of `queues_empty` are satisfiable on every network with positive capacities. -/
theorem queues_empty_satisfiable {n m : ℕ} (N : Net n m) (hc : ∀ e, 0 < N.cap e) :
    ∀ e, ∀ᶠ k in atTop, (fun (_ : Fin m) (_ : ℕ) => (0 : ℝ)) e k = 0 :=
  (queues_empty N 0 (fun _ _ => 0) 0 0 (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
    (fun _ _ => 0) (by simp) (by simp) (by simp) (fun e k => by simp [min_eq_left (hc e).le])
    (fun e k => by simp [min_eq_left (hc e).le]) (fun _ => by simp)
    (by simp) (fun e => by simpa using hc e)).2

end PriceRouting
