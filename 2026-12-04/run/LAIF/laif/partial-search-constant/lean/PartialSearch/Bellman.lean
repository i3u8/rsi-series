import PartialSearch.ValueFunction

/-!
# Partial search: the steps in `w` of the Bellman inequality

For the strategy costs `F` of `G(w₁)` and `E` of `H(t)` (`Fcost`, `Ecost`), a move of the second
coordinate from `w` to `w'` changes the cost by at most `∫ f` along the move, and a move down costs
nothing extra.

* `Fcost_w_prepend`: `F(u, w', w₁) = ∫_w^{w'} f(u, y) dy + F(u, w, w₁)` (prepend a `w`-move).
* `Fcost_w_down`: for `w₁ ≤ w' ≤ w`, `F(u, w', w₁) ≤ F(u, w, w₁)` (shorten the first leg).
* `Fcost_w_shorten`: for `u ≤ w' ≤ w₁ ≤ w`, `F(u, w', w') = L(u, w') ≤ L(u, w₁) ≤ F(u, w, w₁)`
  (the move passes `w₁`; fact (i)).
* `Ecost_w_prepend`, `Ecost_w_down`: the same for `H(t)`.

Positivity of `V²` is needed only at the top of each leg: `V²(u, ·)` decreases on `[u, ∞)`.
-/

open Real Set

namespace PartialSearch

/-- `V²(u, ·) > 0` on a leg `[a, b]` with `0 ≤ u ≤ a` if it is positive at the top `b`. -/
lemma pos_on_leg {c u a b : ℝ} (hc1 : c ≤ 1) (hu : 0 ≤ u) (hua : u ≤ a) (hab : a ≤ b)
    (hb : 0 < Vsq c u b) : ∀ y ∈ uIcc a b, 0 < Vsq c u y := fun y hy => by
  rw [uIcc_of_le hab] at hy
  exact hb.trans_le (Vsq_anti_snd hc1 hu (hua.trans hy.1) hy.2)

lemma intervalIntegrable_fV_snd {c u a b : ℝ} (h : ∀ y ∈ uIcc a b, 0 < Vsq c u y) :
    IntervalIntegrable (fun y => fV c u y) MeasureTheory.volume a b :=
  ContinuousOn.intervalIntegrable fun y hy =>
    (hasDerivAt_fV_snd (h y hy)).continuousAt.continuousWithinAt

lemma integral_fV_snd_nonneg {c u a b : ℝ} (hab : a ≤ b) : 0 ≤ ∫ y in a..b, fV c u y :=
  intervalIntegral.integral_nonneg hab fun y _ => fV_nonneg c u y

/-- Prepend a `w`-move to `G(w₁)`: `F(u, w', w₁) = ∫_w^{w'} f(u, y) dy + F(u, w, w₁)` for
`0 ≤ u ≤ w₁ ≤ w ≤ w'` with `V(u, w') > 0`. -/
theorem Fcost_w_prepend {c u w1 w w' : ℝ} (hc1 : c ≤ 1) (hu : 0 ≤ u) (huw1 : u ≤ w1)
    (hw1w : w1 ≤ w) (hww' : w ≤ w') (hV : 0 < Vsq c u w') :
    Fcost c w' w1 u = (∫ y in w..w', fV c u y) + Fcost c w w1 u := by
  have hVw : 0 < Vsq c u w := hV.trans_le (Vsq_anti_snd hc1 hu (huw1.trans hw1w) hww')
  unfold Fcost
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_fV_snd (pos_on_leg hc1 hu huw1 hw1w hVw))
    (intervalIntegrable_fV_snd (pos_on_leg hc1 hu (huw1.trans hw1w) hww' hV))]
  ring

/-- Shorten the first leg of `G(w₁)`: for `0 ≤ u ≤ w₁ ≤ w' ≤ w` with `V(u, w) > 0`,
`F(u, w', w₁) ≤ F(u, w, w₁)`. -/
theorem Fcost_w_down {c u w1 w w' : ℝ} (hc1 : c ≤ 1) (hu : 0 ≤ u) (huw1 : u ≤ w1)
    (hw1w' : w1 ≤ w') (hw'w : w' ≤ w) (hV : 0 < Vsq c u w) :
    Fcost c w' w1 u ≤ Fcost c w w1 u := by
  rw [Fcost_w_prepend hc1 hu huw1 hw1w' hw'w hV]
  linarith [integral_fV_snd_nonneg (c := c) (u := u) hw'w]

/-- The move passes `w₁`: for `0 ≤ u ≤ w' ≤ w₁ ≤ w` with `V(x, w₁) > 0` on `[0, u]`,
`F(u, w', w') = L(u, w') ≤ L(u, w₁) ≤ F(u, w, w₁)` by fact (i). -/
theorem Fcost_w_shorten {c u w1 w w' : ℝ} (hc1 : c ≤ 1) (hu : 0 ≤ u) (huw' : u ≤ w')
    (hw'w1 : w' ≤ w1) (hw1w : w1 ≤ w) (hpos : ∀ x ∈ Icc 0 u, 0 < Vsq c x w1) :
    Fcost c w' w' u ≤ Fcost c w w1 u := by
  unfold Fcost
  rw [intervalIntegral.integral_same, zero_add]
  have h1 := Lcost_mono hc1 hu huw' hw'w1 hpos
  linarith [integral_fV_snd_nonneg (c := c) (u := u) hw1w]

/-- Prepend a `w`-move to `H(t)`: `E(u, w', t) = ∫_w^{w'} f(u, y) dy + E(u, w, t)` for
`0 ≤ u ≤ w ≤ w'` with `V(u, w') > 0`. -/
theorem Ecost_w_prepend {c t u w w' : ℝ} (hc1 : c ≤ 1) (hu : 0 ≤ u) (huw : u ≤ w)
    (hww' : w ≤ w') (hV : 0 < Vsq c u w') :
    Ecost c w' t u = (∫ y in w..w', fV c u y) + Ecost c w t u := by
  have hVw : 0 < Vsq c u w := hV.trans_le (Vsq_anti_snd hc1 hu huw hww')
  unfold Ecost
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_fV_snd (pos_on_leg hc1 hu le_rfl huw hVw))
    (intervalIntegrable_fV_snd (pos_on_leg hc1 hu huw hww' hV))]
  ring

/-- Shorten the first leg of `H(t)`: for `0 ≤ u ≤ w' ≤ w` with `V(u, w) > 0`,
`E(u, w', t) ≤ E(u, w, t)`. -/
theorem Ecost_w_down {c t u w w' : ℝ} (hc1 : c ≤ 1) (hu : 0 ≤ u) (huw' : u ≤ w')
    (hw'w : w' ≤ w) (hV : 0 < Vsq c u w) :
    Ecost c w' t u ≤ Ecost c w t u := by
  rw [Ecost_w_prepend hc1 hu huw' hw'w hV]
  linarith [integral_fV_snd_nonneg (c := c) (u := u) hw'w]

/-- Non-vacuity of the `w`-steps: `c = 1 / 2` (`K = 4`), `u = 1/10`, `w₁ = 1/5`, `w' = 1/4`,
`w = 3/10` satisfies the hypotheses of `Fcost_w_prepend`, `Fcost_w_down` and `Ecost_w_down`. -/
theorem w_steps_instance :
    (1 / 2 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 / 10 ∧ (1 / 10 : ℝ) ≤ 1 / 5 ∧ (1 / 5 : ℝ) ≤ 1 / 4 ∧
      (1 / 4 : ℝ) ≤ 3 / 10 ∧ 0 < Vsq (1 / 2) (1 / 10) (3 / 10) := by
  unfold Vsq; norm_num

/-- Non-vacuity of `Fcost_w_shorten`: `c = 1 / 2`, `u = 1/10`, `w' = 1/5`, `w₁ = 1/4`, `w = 3/10`;
`V(x, 1/4) > 0` on `[0, 1/10]`. -/
theorem Fcost_w_shorten_instance : ∀ x ∈ Icc (0 : ℝ) (1 / 10), 0 < Vsq (1 / 2) x (1 / 4) := by
  intro x hx
  unfold Vsq
  nlinarith [hx.1, hx.2]

end PartialSearch
