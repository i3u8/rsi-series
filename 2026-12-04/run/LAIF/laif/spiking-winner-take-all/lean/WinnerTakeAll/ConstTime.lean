import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Winner-take-all in constant time without a history period: transition systems and the attempt bound

Two spiking networks solve winner-take-all with `O(log n)` auxiliary neurons and no history period. In the
ideal chain every neuron except a drawing output follows a threshold rule. This file contains the parts of
the correctness proofs that do not involve probability spaces:

* `NetC`: the transition system of the network whose inhibitors read the inputs, on states
  `(outputs, a_s, a_c)` with the number of firing outputs cut at two. `NetC.reach`: from every state every
  path meets an idle or stable state within four steps. `NetC.attempt`: after an idle state, within five.
  `NetC.stable_next`: a stable state stays stable. `NetC.success`: from an idle state, one start and then no
  start gives a stable state.
* `NetD`: the same for the network whose auxiliary neurons read only the outputs, on states
  `(outputs, a_s, a_c, G, e, d1, d2, i)`. `NetD.reach`: a stable or sampling state within eight steps;
  `NetD.again`: after a sampling state, within nine; `NetD.reach_one`: with one firing input, a stable state
  within six (the count `many` does not occur then); `NetD.success`: from a sampling state, one start and then no start gives a stable state, and both
  steps are drawing steps.
* `attempt_prob`: with `2 ^ J ≤ m < 2 ^ (J + 1)` and start probability `p = 1 / (1 + 2 ^ (J + 1))`, the
  probability `m p (1 - p) ^ (2 (m - 1))` that exactly one of `m` outputs starts and none of the other `m - 1`
  starts at the next step is at least `1 / 25`.
* `sigmoid_level`: the firing probability at potential `-(J + 1) ln 2` is `1 / (1 + 2 ^ (J + 1))`.
* `potC_*`, `potD_*`: the margins of the output potentials of both networks.

`NetC.reach_sharp`, `NetD.reach_sharp`, `NetD.not_all_stable` and `attempt_prob_lt_one` show that the bounds
are not met trivially.
-/

namespace ConstTimeWTA

/-- The number of firing outputs, cut at two. -/
inductive K
  | zero | one | many
  deriving DecidableEq

/-- At least one output fires. -/
def geOne : K → Bool
  | .zero => false
  | _ => true

/-- At least two outputs fire. -/
def geTwo : K → Bool
  | .many => true
  | _ => false

/-- The possible numbers of firing outputs after a drawing step: firing outputs keep firing and any number of
silent outputs with firing input start. `big` says that at least two inputs fire. -/
def up (big : Bool) : K → List K
  | .zero => if big then [.zero, .one, .many] else [.zero, .one]
  | .one => if big then [.one, .many] else [.one]
  | .many => [.many]

/-- All outputs with firing input fire. -/
def top (big : Bool) : K := if big then .many else .one

namespace NetC

/-- State `(k, a_s, a_c)`. -/
abbrev St := K × Bool × Bool

/-- The successors of a state: `a_c` silences the outputs, `a_s` freezes them, otherwise they draw. -/
def next (big : Bool) : St → List St
  | (k, as, ac) =>
    (if ac then [K.zero] else if as then [k] else up big k).map fun k' => (k', geOne k, geTwo k)

/-- One output fires, `a_s` fires and `a_c` is silent. -/
def stable : St → Bool
  | (k, as, ac) => decide (k = .one) && as && !ac

/-- No output fires and both inhibitors are silent. -/
def idle : St → Bool
  | (k, as, ac) => decide (k = .zero) && !as && !ac

/-- Every path from `s` meets the target within `n` steps. -/
def within (big : Bool) (tgt : St → Bool) : ℕ → St → Bool
  | 0, s => tgt s
  | n + 1, s => tgt s || (next big s).all (within big tgt n)

theorem stable_next : ∀ (k : K) (big as ac : Bool), stable (k, as, ac) = true →
    ∀ u ∈ next big (k, as, ac), stable u = true ∧ u.1 = k := by
  intro k; cases k <;> decide +kernel

theorem reach : ∀ (k : K) (big as ac : Bool),
    within big (fun s => stable s || idle s) 4 (k, as, ac) = true := by
  intro k; cases k <;> decide +kernel

theorem attempt : ∀ (k : K) (big as ac : Bool), idle (k, as, ac) = true →
    ∀ u ∈ next big (k, as, ac), within big (fun s => stable s || idle s) 4 u = true := by
  intro k; cases k <;> decide +kernel

theorem success : ∀ (k : K) (big as ac : Bool), idle (k, as, ac) = true →
    ∃ u ∈ next big (k, as, ac), u.1 = .one ∧ ∃ v ∈ next big u, v.1 = .one ∧ stable v = true := by
  intro k; cases k <;> decide +kernel

/-- Three steps do not suffice from every state. -/
theorem reach_sharp : within true (fun s => stable s || idle s) 3 (K.one, false, false) = false := by
  decide +kernel

end NetC

namespace NetD

/-- State `(k, a_s, a_c, G, e, d1, d2, i)`; the last four say whether some neuron of the layer fires. -/
abbrev St := K × Bool × Bool × Bool × Bool × Bool × Bool × Bool

/-- The successors of a state. Outputs: `a_c` silences them, `a_s` freezes them, with a firing `i` they draw,
and otherwise all outputs with firing input fire. `G` fires after a step in which `a_s`, `a_c` and the `i`
layer are silent; the `e` layer fires after `G` and at least two firing outputs; `d1` copies `e`, `d2` copies
`d1`, and `i` fires after `e`, `d1` or `d2`. -/
def next (big : Bool) : St → List St
  | (k, as, ac, g, e, d1, d2, i) =>
    (if ac then [K.zero] else if as then [k] else if i then up big k else [top big]).map fun k' =>
      (k', geOne k, geTwo k, !i && !as && !ac, g && geTwo k, e, d1, e || d1 || d2)

/-- One output fires, `a_s` fires and `a_c` is silent. -/
def stable : St → Bool
  | (k, as, ac, _, _, _, _, _) => decide (k = .one) && as && !ac

/-- No output fires, `a_s` and `a_c` are silent, the `i` layer fires now and at the next step. -/
def sampling : St → Bool
  | (k, as, ac, _, e, d1, d2, i) => decide (k = .zero) && !as && !ac && i && (e || d1 || d2)

/-- Every path from `s` meets the target within `n` steps. -/
def within (big : Bool) (tgt : St → Bool) : ℕ → St → Bool
  | 0, s => tgt s
  | n + 1, s => tgt s || (next big s).all (within big tgt n)

theorem stable_next : ∀ (k : K) (big as ac g e d1 d2 i : Bool),
    stable (k, as, ac, g, e, d1, d2, i) = true →
    ∀ u ∈ next big (k, as, ac, g, e, d1, d2, i), stable u = true ∧ u.1 = k := by
  intro k; cases k <;> decide +kernel

theorem reach : ∀ (k : K) (as ac g e d1 d2 i : Bool),
    within true (fun s => stable s || sampling s) 8 (k, as, ac, g, e, d1, d2, i) = true := by
  intro k; cases k <;> decide +kernel

theorem again : ∀ (k : K) (as ac g e d1 d2 i : Bool), sampling (k, as, ac, g, e, d1, d2, i) = true →
    ∀ u ∈ next true (k, as, ac, g, e, d1, d2, i),
      within true (fun s => stable s || sampling s) 8 u = true := by
  intro k; cases k <;> decide +kernel

theorem reach_one : ∀ (k : K), k ≠ .many → ∀ (as ac g e d1 d2 i : Bool),
    within false stable 6 (k, as, ac, g, e, d1, d2, i) = true := by
  intro k; cases k <;> decide +kernel

/-- Some successor has one firing output; every such successor is again a drawing state (`a_s`, `a_c` silent,
`i` firing) and has a stable successor with one firing output. -/
def drawsTwice (s : St) : Bool :=
  (next true s).any (fun u => decide (u.1 = K.one)) &&
  (next true s).all fun u => !decide (u.1 = K.one) ||
    (!u.2.1 && !u.2.2.1 && u.2.2.2.2.2.2.2 &&
      (next true u).any fun v => decide (v.1 = K.one) && stable v)

/-- From a sampling state, one start and then no start gives a stable state, and both steps are drawing
steps. -/
theorem success : ∀ (k : K) (as ac g e d1 d2 i : Bool), sampling (k, as, ac, g, e, d1, d2, i) = true →
    drawsTwice (k, as, ac, g, e, d1, d2, i) = true := by
  intro k; cases k <;> decide +kernel

/-- `drawsTwice` fails for some state, so `success` has content. -/
theorem drawsTwice_not_all : drawsTwice (K.one, false, false, false, false, false, false, false) = false := by
  decide +kernel

/-- Seven steps do not suffice from every state. -/
theorem reach_sharp : within true (fun s => stable s || sampling s) 7
    (K.one, false, false, false, false, false, false, true) = false := by
  decide +kernel

/-- Stable states alone are not reached on every path: the draws can fail. -/
theorem not_all_stable : ∃ (as ac g e d1 d2 i : Bool),
    within true stable 30 (K.zero, as, ac, g, e, d1, d2, i) = false := by
  decide +kernel

end NetD

/-- Core of `attempt_prob`, with `N` in place of `2 ^ (J + 1)`. -/
theorem attempt_prob_aux (N m : ℕ) (hN : 2 ≤ N) (h1 : N ≤ 2 * m) (h2 : m < N) :
    (1 : ℝ) / 25 ≤ m * (1 / (1 + (N : ℝ))) * (1 - 1 / (1 + (N : ℝ))) ^ (2 * (m - 1)) := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hmr : (N : ℝ) ≤ 2 * m := by exact_mod_cast h1
  have hN0 : (0 : ℝ) < N := by linarith
  have hN0' : (N : ℝ) ≠ 0 := hN0.ne'
  have hpos : (0 : ℝ) < 1 + N := by linarith
  have hq : 1 - 1 / (1 + (N : ℝ)) = N / (1 + N) := by
    rw [eq_div_iff hpos.ne', sub_mul, one_mul, one_div, inv_mul_cancel₀ hpos.ne']
    ring
  have hq0 : (0 : ℝ) < N / (1 + N) := div_pos hN0 hpos
  have hq1 : (N : ℝ) / (1 + N) ≤ 1 := by
    rw [div_le_one hpos]
    linarith
  have hexp : 2 * (m - 1) ≤ 2 * N := by omega
  have hpow : ((N : ℝ) / (1 + N)) ^ (2 * N) ≤ ((N : ℝ) / (1 + N)) ^ (2 * (m - 1)) :=
    pow_le_pow_of_le_one hq0.le hq1 hexp
  have hr0 : (0 : ℝ) < (1 + N) / N := div_pos hpos hN0
  have hle : (1 + (N : ℝ)) / N ≤ Real.exp (1 / N) := by
    have h := Real.add_one_le_exp (1 / (N : ℝ))
    have e : (1 + (N : ℝ)) / N = 1 / N + 1 := by
      rw [add_div, div_self hN0']
    rw [e]
    exact h
  have hexp2 : Real.exp (1 / (N : ℝ)) ^ (2 * N) = Real.exp 1 ^ 2 := by
    have hc : ((2 * N : ℕ) : ℝ) * (1 / (N : ℝ)) = ((2 : ℕ) : ℝ) * 1 := by
      push_cast
      rw [mul_assoc, mul_one_div_cancel hN0']
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, hc]
  have he8 : Real.exp 1 ^ 2 ≤ 8 := by
    have h := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    have hm := mul_le_mul h.le h.le h0.le (by norm_num : (0 : ℝ) ≤ 2.7182818286)
    rw [sq]
    norm_num at hm
    linarith
  have hinv : ((1 + (N : ℝ)) / N) ^ (2 * N) ≤ 8 :=
    calc ((1 + (N : ℝ)) / N) ^ (2 * N) ≤ Real.exp (1 / N) ^ (2 * N) := pow_le_pow_left₀ hr0.le hle _
      _ = Real.exp 1 ^ 2 := hexp2
      _ ≤ 8 := he8
  have hkey : (1 : ℝ) / 8 ≤ ((N : ℝ) / (1 + N)) ^ (2 * N) := by
    have e : (N : ℝ) / (1 + N) = ((1 + (N : ℝ)) / N)⁻¹ := (inv_div _ _).symm
    rw [e, inv_pow, one_div]
    exact inv_anti₀ (pow_pos hr0 _) hinv
  have hA : (1 : ℝ) / 3 ≤ m * (1 / (1 + (N : ℝ))) := by
    rw [mul_one_div, le_div_iff₀ hpos]
    linarith
  have hB : (1 : ℝ) / 8 ≤ ((N : ℝ) / (1 + N)) ^ (2 * (m - 1)) := hkey.trans hpow
  rw [hq]
  calc (1 : ℝ) / 25 ≤ 1 / 3 * (1 / 8) := by norm_num
    _ ≤ m * (1 / (1 + (N : ℝ))) * ((N : ℝ) / (1 + N)) ^ (2 * (m - 1)) :=
      mul_le_mul hA hB (by norm_num) (by linarith)

/-- The probability that exactly one of `m` outputs starts and none of the others starts at the next step. -/
theorem attempt_prob (J m : ℕ) (h1 : 2 ^ J ≤ m) (h2 : m < 2 ^ (J + 1)) :
    (1 : ℝ) / 25 ≤ m * (1 / (1 + (2 : ℝ) ^ (J + 1))) * (1 - 1 / (1 + (2 : ℝ) ^ (J + 1))) ^ (2 * (m - 1)) := by
  have hN : 2 ≤ 2 ^ (J + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (J + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1' : 2 ^ (J + 1) ≤ 2 * m := by
    rw [pow_succ]
    omega
  have h := attempt_prob_aux (2 ^ (J + 1)) m hN h1' h2
  push_cast at h
  exact h

/-- The probability of `attempt_prob` is a probability below one, so the bound has content. -/
theorem attempt_prob_lt_one :
    (3 : ℝ) * (1 / (1 + (2 : ℝ) ^ (1 + 1))) * (1 - 1 / (1 + (2 : ℝ) ^ (1 + 1))) ^ (2 * (3 - 1)) < 1 := by
  norm_num

/-- The firing probability `1 / (1 + exp (-x))` at potential `x = -(J + 1) ln 2`. -/
theorem sigmoid_level (J : ℕ) :
    1 / (1 + Real.exp (-(-(((J + 1 : ℕ) : ℝ) * Real.log 2)))) = 1 / (1 + (2 : ℝ) ^ (J + 1)) := by
  rw [neg_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]

/-! ### Output potentials of network C

`B = 2 γ + (L + 1) c` with `c = ln 2`; the potential of an output is
`(B + γ - c) x + B y - γ a_s - (B + γ) a_c - c J - (B + γ)`, where `J ≤ L` counters fire. -/

/-- Silent input: the potential is at most `-γ`, also when the output fires. -/
theorem potC_silent_input (γ c L J as ac : ℝ) (hγ : 0 ≤ γ) (hc : 0 ≤ c) (hL : 0 ≤ L) (hJ : 0 ≤ J)
    (has : 0 ≤ as) (hac : 0 ≤ ac) :
    (2 * γ + (L + 1) * c) - γ * as - (2 * γ + (L + 1) * c + γ) * ac - c * J
      - (2 * γ + (L + 1) * c + γ) ≤ -γ := by
  nlinarith [mul_nonneg hγ has, mul_nonneg hc hJ, mul_nonneg hc hL,
    mul_nonneg (by nlinarith [mul_nonneg hc hL] : 0 ≤ 2 * γ + (L + 1) * c + γ) hac]

/-- A firing output with firing input keeps firing while `a_c` is silent. -/
theorem potC_keep (γ c L J as : ℝ) (hγ : 0 ≤ γ) (hc : 0 ≤ c) (hJ : J ≤ L) (has : as ≤ 1) :
    γ ≤ (2 * γ + (L + 1) * c + γ - c) + (2 * γ + (L + 1) * c) - γ * as - c * J
      - (2 * γ + (L + 1) * c + γ) := by
  nlinarith [mul_nonneg hc (sub_nonneg.2 hJ), mul_nonneg hγ (sub_nonneg.2 has)]

/-- A firing output stops when `a_c` fires. -/
theorem potC_stop (γ c L J as : ℝ) (hγ : 0 ≤ γ) (hc : 0 ≤ c) (hJ : 0 ≤ J) (has : 0 ≤ as) :
    (2 * γ + (L + 1) * c + γ - c) + (2 * γ + (L + 1) * c) - γ * as - (2 * γ + (L + 1) * c + γ) - c * J
      - (2 * γ + (L + 1) * c + γ) ≤ -γ := by
  nlinarith [mul_nonneg hc hJ, mul_nonneg hγ has]

/-- A silent output does not start while `a_s` fires. -/
theorem potC_blocked (γ c L J : ℝ) (hc : 0 ≤ c) (hJ : 0 ≤ J) :
    (2 * γ + (L + 1) * c + γ - c) - γ - c * J - (2 * γ + (L + 1) * c + γ) ≤ -γ := by
  nlinarith [mul_nonneg hc hJ]

/-- A silent output with silent `a_s`, `a_c` has potential `-(J + 1) c`. -/
theorem potC_draw (γ c L J : ℝ) :
    (2 * γ + (L + 1) * c + γ - c) - c * J - (2 * γ + (L + 1) * c + γ) = -((J + 1) * c) := by
  ring

/-! ### Output potentials of network D

`B = 3 γ + (L + 1) c`; the potential of an output is
`(B + 2 γ) x + B y - 2 γ a_s - (B + 2 γ) a_c - (γ + 2 c) i_1 - c (i_2 + ... + i_L) - (B + γ)`. Below `I` is
the inhibition `(γ + 2 c) i_1 + c (i_2 + ... + i_L)`, which lies between `0` and `γ + (L + 1) c`. -/

/-- A firing output with firing input keeps firing while `a_c` is silent. -/
theorem potD_keep (γ c L I as : ℝ) (hγ : 0 ≤ γ) (hI : I ≤ γ + (L + 1) * c) (has : as ≤ 1) :
    γ ≤ (3 * γ + (L + 1) * c + 2 * γ) + (3 * γ + (L + 1) * c) - 2 * γ * as - I
      - (3 * γ + (L + 1) * c + γ) := by
  nlinarith [mul_nonneg hγ (sub_nonneg.2 has)]

/-- A firing output stops when `a_c` fires. -/
theorem potD_stop (γ c L I as : ℝ) (hγ : 0 ≤ γ) (hI : 0 ≤ I) (has : 0 ≤ as) :
    (3 * γ + (L + 1) * c + 2 * γ) + (3 * γ + (L + 1) * c) - 2 * γ * as - (3 * γ + (L + 1) * c + 2 * γ) - I
      - (3 * γ + (L + 1) * c + γ) ≤ -γ := by
  nlinarith [mul_nonneg hγ has]

/-- A silent output does not start while `a_s` fires. -/
theorem potD_blocked (γ c L I : ℝ) (hI : 0 ≤ I) :
    (3 * γ + (L + 1) * c + 2 * γ) - 2 * γ - I - (3 * γ + (L + 1) * c + γ) ≤ -γ := by
  linarith

/-- With no inhibition a silent output with firing input has potential `γ`: all such outputs start. -/
theorem potD_burst (γ c L : ℝ) :
    (3 * γ + (L + 1) * c + 2 * γ) - (3 * γ + (L + 1) * c + γ) = γ := by
  ring

/-- With `i_1, ..., i_J` firing, `J ≥ 1`, a silent output has potential `-(J + 1) c`. -/
theorem potD_draw (γ c L J : ℝ) :
    (3 * γ + (L + 1) * c + 2 * γ) - ((γ + 2 * c) + c * (J - 1)) - (3 * γ + (L + 1) * c + γ)
      = -((J + 1) * c) := by
  ring

/-- An output with silent input has potential at most `-γ`. -/
theorem potD_silent_input (γ c L I as ac : ℝ) (hγ : 0 ≤ γ) (hc : 0 ≤ c) (hL : 0 ≤ L) (hI : 0 ≤ I)
    (has : 0 ≤ as) (hac : 0 ≤ ac) :
    (3 * γ + (L + 1) * c) - 2 * γ * as - (3 * γ + (L + 1) * c + 2 * γ) * ac - I
      - (3 * γ + (L + 1) * c + γ) ≤ -γ := by
  nlinarith [mul_nonneg hγ has, mul_nonneg hc hL,
    mul_nonneg (by nlinarith [mul_nonneg hc hL] : 0 ≤ 3 * γ + (L + 1) * c + 2 * γ) hac]

end ConstTimeWTA
