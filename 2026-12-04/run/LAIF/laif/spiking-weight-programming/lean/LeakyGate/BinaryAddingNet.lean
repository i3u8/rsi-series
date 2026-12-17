import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# The binary adding network with real potentials, at every decay and every sequence length

Neuron model: the potential after a step is `d * c + x`, where `x` is the drive of the step and `c` is the
potential carried over, which is 0 after a spike. The neuron spikes when the potential exceeds `1/2`.

General part. A machine has states `Q`, input cases `A`, a partial transition function `δ : Q → A → Option Q`
and a start state `q0`. The input of a step is a value `x : X` with case `case x`, and `miss c x` is the number
of input conditions of case `c` that fail for `x`: it is 0 for `c = case x` and at least 1 otherwise.
The first layer has a gate for each pair `(q, c)` with drive `3/4 * (1 - [the state is q] + miss c x)` and a
marker neuron with constant drive 1; "the state is `q'`" is a linear function of the spikes of the previous
step. The second layer has a unit for each state `q'` with drive `3/4 *` (number of silent gates of the same
step whose transition leads to `q'`).

`network_good`: for every real decay `d` and every non-empty input word along which the transitions are
defined, after the last step exactly one gate is silent and exactly the unit of the state after the word spikes.

Binary adding. States are the counts 0 to 9, the input is a pair (mask, bit), the cases are mask off, mask on
with bit off, mask on with bit on, and `miss` is an affine function of the two input channels. These are the
weights of the network of `sim/badd.py`.

`badd_network`: for every real `d` and every non-empty sequence of any length with at most nine steps that have
mask and bit on, class unit `j` spikes after the last step exactly when `j` is the number of such steps.
`miss_case`, `miss_other`: the conditions on `miss` hold for binary adding, so the hypotheses can be met.
`badd_units_differ`, `badd_one_unit` and `not_good_init` show that the statement has content.
-/

namespace LeakyGate.Gated

set_option linter.unusedSectionVars false

variable {Q A X : Type} [Fintype Q] [Fintype A] [DecidableEq Q] [DecidableEq A]

/-- Potentials and spikes of the gates, of the marker neuron and of the units of the second layer. -/
structure Net (Q A : Type) where
  v : Q × A → ℝ
  y : Q × A → Bool
  gv : ℝ
  g : Bool
  u : Q → ℝ
  z : Q → Bool

/-- Before the first step: all potentials 0, no spikes. -/
def init : Net Q A := ⟨fun _ => 0, fun _ => false, 0, false, fun _ => 0, fun _ => false⟩

/-- 1 for a silent gate, 0 for a gate that spiked. -/
def sil (y : Q × A → Bool) (p : Q × A) : ℝ := if y p then 0 else 1

/-- Number of silent gates whose transition leads to `q`. -/
def into (δ : Q → A → Option Q) (y : Q × A → Bool) (q : Q) : ℝ :=
  ∑ p : Q × A, if δ p.1 p.2 = some q then sil y p else 0

/-- Linear function of the spikes of the previous step that is 1 if the machine is in state `q` and 0
otherwise. The second term, switched by the marker neuron, sets the start state at the first step. -/
def stateTerm (δ : Q → A → Option Q) (q0 : Q) (s : Net Q A) (q : Q) : ℝ :=
  into δ s.y q
    - (if s.g then 0 else (∑ p : Q × A, if δ p.1 p.2 = some q then (1 : ℝ) else 0) - (if q = q0 then 1 else 0))

/-- Drive of the gate `p` for the input `x`. -/
noncomputable def drive (δ : Q → A → Option Q) (q0 : Q) (miss : A → X → ℝ) (s : Net Q A) (x : X)
    (p : Q × A) : ℝ :=
  3 / 4 * (1 - stateTerm δ q0 s p.1 + miss p.2 x)

/-- Spikes of the gates in a step. -/
noncomputable def gateY (d : ℝ) (δ : Q → A → Option Q) (q0 : Q) (miss : A → X → ℝ) (s : Net Q A) (x : X) :
    Q × A → Bool :=
  fun p => decide (1 / 2 < d * s.v p * (if s.y p then 0 else 1) + drive δ q0 miss s x p)

/-- One step of the two layers at decay `d` with input `x`. -/
noncomputable def step (d : ℝ) (δ : Q → A → Option Q) (q0 : Q) (miss : A → X → ℝ) (s : Net Q A) (x : X) :
    Net Q A where
  v := fun p => d * s.v p * (if s.y p then 0 else 1) + drive δ q0 miss s x p
  y := gateY d δ q0 miss s x
  gv := d * s.gv * (if s.g then 0 else 1) + 1
  g := decide (1 / 2 < d * s.gv * (if s.g then 0 else 1) + 1)
  u := fun q => d * s.u q * (if s.z q then 0 else 1) + 3 / 4 * into δ (gateY d δ q0 miss s x) q
  z := fun q => decide (1 / 2 < d * s.u q * (if s.z q then 0 else 1) + 3 / 4 * into δ (gateY d δ q0 miss s x) q)

noncomputable def run (d : ℝ) (δ : Q → A → Option Q) (q0 : Q) (miss : A → X → ℝ) :
    Net Q A → List X → Net Q A
  | s, [] => s
  | s, x :: l => run d δ q0 miss (step d δ q0 miss s x) l

/-- The marker spiked; exactly the gate `(q, a)` is silent, with potential 0; exactly the unit of the state
that `δ q a` leads to spiked; and silent units have potential 0. -/
def Good (δ : Q → A → Option Q) (s : Net Q A) (q : Q) (a : A) : Prop :=
  s.g = true ∧ (∀ p : Q × A, s.y p = decide (p ≠ (q, a)) ∧ (p = (q, a) → s.v p = 0)) ∧
    (∀ q', s.z q' = decide (δ q a = some q')) ∧ (∀ q', s.z q' = false → s.u q' = 0)

/-- State and case of the last step, if all transitions on the way are defined. -/
def trackO (δ : Q → A → Option Q) (case : X → A) : Q × A → List X → Option (Q × A)
  | p, [] => some p
  | p, x :: l =>
    match δ p.1 p.2 with
    | none => none
    | some q => trackO δ case (q, case x) l

theorem into_hot (δ : Q → A → Option Q) {y : Q × A → Bool} {q : Q} {a : A}
    (hy : ∀ p, y p = decide (p ≠ (q, a))) (q' : Q) :
    into δ y q' = if δ q a = some q' then 1 else 0 := by
  unfold into
  rw [Finset.sum_eq_single (q, a)]
  · have hs : y (q, a) = false := by rw [hy (q, a)]; simp
    by_cases hq : δ q a = some q'
    · simp [sil, hs, hq]
    · simp [hq]
  · intro b _ hb
    have hs : y b = true := by rw [hy b]; simpa using hb
    simp [sil, hs]
  · intro hn; exact absurd (Finset.mem_univ _) hn

theorem stateTerm_init (δ : Q → A → Option Q) (q0 q : Q) :
    stateTerm δ q0 (init : Net Q A) q = if q = q0 then 1 else 0 := by
  have h : ∀ p : Q × A, sil (init : Net Q A).y p = 1 := fun _ => rfl
  unfold stateTerm into
  simp only [h]
  have hg : (init : Net Q A).g = false := rfl
  rw [hg]
  simp

theorem stateTerm_good (δ : Q → A → Option Q) (q0 : Q) {s : Net Q A} {q : Q} {a : A} (h : Good δ s q a)
    (q' : Q) : stateTerm δ q0 s q' = if δ q a = some q' then 1 else 0 := by
  unfold stateTerm
  rw [into_hot δ (fun p => (h.2.1 p).1) q', h.1]
  simp

/-- If no potential is carried over and the state term is the indicator of `cur`, then after a step with an
input of case `a` the pattern of `(cur, a)` is present. -/
theorem step_good (d : ℝ) (δ : Q → A → Option Q) (q0 : Q) (miss : A → X → ℝ) {s : Net Q A} {cur : Q}
    (x : X) (a : A) (hm0 : miss a x = 0) (hm1 : ∀ c, c ≠ a → 1 ≤ miss c x)
    (hv : ∀ p, s.y p = false → s.v p = 0) (hgv : s.g = false → s.gv = 0)
    (hu : ∀ q, s.z q = false → s.u q = 0)
    (hst : ∀ q', stateTerm δ q0 s q' = if q' = cur then 1 else 0) :
    Good δ (step d δ q0 miss s x) cur a := by
  have hpot : ∀ p, d * s.v p * (if s.y p then (0 : ℝ) else 1) = 0 := by
    intro p
    cases hy : s.y p
    · simp [hv p hy]
    · simp
  have hval : ∀ p : Q × A, d * s.v p * (if s.y p then (0 : ℝ) else 1) + drive δ q0 miss s x p
      = 3 / 4 * (1 - (if p.1 = cur then (1 : ℝ) else 0) + miss p.2 x) := by
    intro p
    rw [hpot p, drive, hst p.1]
    ring
  have hmark : d * s.gv * (if s.g then (0 : ℝ) else 1) = 0 := by
    cases hg : s.g
    · simp [hgv hg]
    · simp
  have hcz : ∀ q, d * s.u q * (if s.z q then (0 : ℝ) else 1) = 0 := by
    intro q
    cases hz : s.z q
    · simp [hu q hz]
    · simp
  have hy' : ∀ p : Q × A, gateY d δ q0 miss s x p = decide (p ≠ (cur, a)) := by
    intro p
    unfold gateY
    rw [hval p]
    by_cases h1 : p.1 = cur
    · by_cases h2 : p.2 = a
      · have hp : p = (cur, a) := Prod.ext h1 h2
        have e1 : decide ((1 : ℝ) / 2 < 3 / 4 * (1 - 1 + miss a x)) = false :=
          decide_eq_false (by rw [hm0]; norm_num)
        rw [if_pos h1, h2, e1, decide_eq_false (not_not.mpr hp)]
      · have hp : p ≠ (cur, a) := fun e => h2 (by rw [e])
        have hm := hm1 p.2 h2
        have e1 : decide ((1 : ℝ) / 2 < 3 / 4 * (1 - 1 + miss p.2 x)) = true :=
          decide_eq_true (by linarith)
        rw [if_pos h1, e1, decide_eq_true hp]
    · have hp : p ≠ (cur, a) := fun e => h1 (by rw [e])
      by_cases h2 : p.2 = a
      · have e1 : decide ((1 : ℝ) / 2 < 3 / 4 * (1 - 0 + miss a x)) = true :=
          decide_eq_true (by rw [hm0]; norm_num)
        rw [if_neg h1, h2, e1, decide_eq_true hp]
      · have hm := hm1 p.2 h2
        have e1 : decide ((1 : ℝ) / 2 < 3 / 4 * (1 - 0 + miss p.2 x)) = true :=
          decide_eq_true (by linarith)
        rw [if_neg h1, e1, decide_eq_true hp]
  have hinto : ∀ q', into δ (gateY d δ q0 miss s x) q' = if δ cur a = some q' then 1 else 0 :=
    fun q' => into_hot δ hy' q'
  have hz : ∀ q', (step d δ q0 miss s x).z q' = decide (δ cur a = some q') := by
    intro q'
    show decide ((1 : ℝ) / 2 < d * s.u q' * (if s.z q' then 0 else 1)
      + 3 / 4 * into δ (gateY d δ q0 miss s x) q') = _
    rw [hcz q', hinto q']
    by_cases hq : δ cur a = some q'
    · have e1 : decide ((1 : ℝ) / 2 < 0 + 3 / 4 * 1) = true := decide_eq_true (by norm_num)
      rw [if_pos hq, e1, decide_eq_true hq]
    · have e1 : decide ((1 : ℝ) / 2 < 0 + 3 / 4 * 0) = false := decide_eq_false (by norm_num)
      rw [if_neg hq, e1, decide_eq_false hq]
  have huv : ∀ q', (step d δ q0 miss s x).u q' = 0 + 3 / 4 * (if δ cur a = some q' then 1 else 0) := by
    intro q'
    show d * s.u q' * (if s.z q' then 0 else 1) + 3 / 4 * into δ (gateY d δ q0 miss s x) q' = _
    rw [hcz q', hinto q']
  refine ⟨?_, ?_, hz, ?_⟩
  · show decide ((1 : ℝ) / 2 < d * s.gv * (if s.g then 0 else 1) + 1) = true
    rw [hmark]
    exact decide_eq_true (by norm_num)
  · intro p
    refine ⟨hy' p, fun hp => ?_⟩
    show d * s.v p * (if s.y p then 0 else 1) + drive δ q0 miss s x p = 0
    rw [hval p, hp]
    show (3 : ℝ) / 4 * (1 - (if cur = cur then (1 : ℝ) else 0) + miss a x) = 0
    rw [if_pos rfl, hm0]
    norm_num
  · intro q' hzf
    rw [hz q'] at hzf
    have hq : ¬ δ cur a = some q' := of_decide_eq_false hzf
    rw [huv q', if_neg hq]
    norm_num

theorem good_carry {δ : Q → A → Option Q} {s : Net Q A} {q : Q} {a : A} (h : Good δ s q a) :
    (∀ p, s.y p = false → s.v p = 0) ∧ (s.g = false → s.gv = 0) := by
  refine ⟨fun p hp => (h.2.1 p).2 ?_, fun hg => ?_⟩
  · have e := (h.2.1 p).1
    rw [hp] at e
    exact of_not_not (of_decide_eq_false e.symm)
  · rw [h.1] at hg; exact absurd hg (by simp)

theorem run_good (d : ℝ) (δ : Q → A → Option Q) (q0 : Q) (miss : A → X → ℝ) (case : X → A)
    (hm0 : ∀ x, miss (case x) x = 0) (hm1 : ∀ x c, c ≠ case x → 1 ≤ miss c x) (l : List X) :
    ∀ (s : Net Q A) (p r : Q × A), Good δ s p.1 p.2 → trackO δ case p l = some r →
      Good δ (run d δ q0 miss s l) r.1 r.2 := by
  induction l with
  | nil =>
    intro s p r h ht
    have e : p = r := Option.some.inj ht
    rw [← e]; exact h
  | cons x l ih =>
    intro s p r h ht
    cases hδ : δ p.1 p.2 with
    | none => simp [trackO, hδ] at ht
    | some q =>
      have ht' : trackO δ case (q, case x) l = some r := by simpa [trackO, hδ] using ht
      have hst : ∀ q', stateTerm δ q0 s q' = if q' = q then 1 else 0 := by
        intro q'
        rw [stateTerm_good δ q0 h q', hδ]
        by_cases e : q' = q
        · rw [if_pos e, if_pos (by rw [e])]
        · rw [if_neg e, if_neg (fun e' => e (Option.some.inj e').symm)]
      exact ih (step d δ q0 miss s x) (q, case x) r
        (step_good d δ q0 miss x (case x) (hm0 x) (hm1 x) (good_carry h).1 (good_carry h).2 h.2.2.2 hst) ht'

/-- After the word `x :: l`, at every decay `d`, the pattern of the last state and case is present, provided
the transitions along the word are defined. -/
theorem network_good (d : ℝ) (δ : Q → A → Option Q) (q0 : Q) (miss : A → X → ℝ) (case : X → A)
    (hm0 : ∀ x, miss (case x) x = 0) (hm1 : ∀ x c, c ≠ case x → 1 ≤ miss c x) (x : X) (l : List X)
    (r : Q × A) (ht : trackO δ case (q0, case x) l = some r) :
    Good δ (run d δ q0 miss (init : Net Q A) (x :: l)) r.1 r.2 :=
  run_good d δ q0 miss case hm0 hm1 l _ (q0, case x) r
    (step_good d δ q0 miss x (case x) (hm0 x) (hm1 x) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
      (stateTerm_init δ q0)) ht

/-- Before the first step the pattern is absent. -/
theorem not_good_init (δ : Q → A → Option Q) (q : Q) (a : A) : ¬ Good δ (init : Net Q A) q a := by
  intro h
  have hg : (init : Net Q A).g = false := rfl
  rw [h.1] at hg
  exact absurd hg (by simp)

/-! ### Binary adding -/

/-- The count goes up at a step with mask and bit on (case 2) and is undefined beyond 9. -/
def baddδ : Fin 10 → Fin 3 → Option (Fin 10) := fun q c =>
  if c = 2 then (if h : q.val + 1 < 10 then some ⟨q.val + 1, h⟩ else none) else some q

/-- Input case of a step `(mask, bit)`: 0 mask off, 1 mask on and bit off, 2 mask on and bit on. -/
def caseOf (x : Bool × Bool) : Fin 3 := if x.1 then (if x.2 then 2 else 1) else 0

/-- Input channel as a real number. -/
def chan (b : Bool) : ℝ := if b then 1 else 0

/-- Number of input conditions of case `c` that fail: an affine function of the two channels. -/
def miss (c : Fin 3) (x : Bool × Bool) : ℝ :=
  if c = 0 then chan x.1 else if c = 1 then (1 - chan x.1) + chan x.2 else (1 - chan x.1) + (1 - chan x.2)

/-- Number of steps with mask and bit on. -/
def label : List (Bool × Bool) → Nat
  | [] => 0
  | x :: xs => (if x.1 && x.2 then 1 else 0) + label xs

/-- 1 if a step of case `c` is counted. -/
def inc (c : Fin 3) : Nat := if c = 2 then 1 else 0

theorem miss_case (x : Bool × Bool) : miss (caseOf x) x = 0 := by
  rcases x with ⟨m, b⟩
  cases m <;> cases b <;> simp [miss, caseOf, chan]

theorem miss_other (x : Bool × Bool) (c : Fin 3) (h : c ≠ caseOf x) : 1 ≤ miss c x := by
  rcases x with ⟨m, b⟩
  fin_cases c <;> cases m <;> cases b <;>
    first
      | (exfalso; exact h (by decide))
      | (simp (decide := true) [miss, chan]; try norm_num)

theorem inc_caseOf (x : Bool × Bool) : inc (caseOf x) = if x.1 && x.2 then 1 else 0 := by
  rcases x with ⟨m, b⟩
  cases m <;> cases b <;> rfl

theorem baddδ_some (q : Fin 10) (c : Fin 3) (h : q.val + inc c ≤ 9) :
    baddδ q c = some ⟨q.val + inc c, by omega⟩ := by
  unfold baddδ inc
  by_cases hc : c = 2
  · have h' : q.val + 1 < 10 := by simp [inc, hc] at h; omega
    simp [hc, h']
  · simp [hc]

theorem track_badd (l : List (Bool × Bool)) : ∀ (q : Fin 10) (c : Fin 3), q.val + inc c + label l ≤ 9 →
    ∃ r : Fin 10 × Fin 3, trackO baddδ caseOf (q, c) l = some r ∧ r.1.val + inc r.2 = q.val + inc c + label l := by
  induction l with
  | nil => intro q c _; exact ⟨(q, c), rfl, by simp [label]⟩
  | cons x l ih =>
    intro q c h
    have hl : label (x :: l) = (if x.1 && x.2 then 1 else 0) + label l := rfl
    have hδ := baddδ_some q c (by omega)
    obtain ⟨r, h1, h2⟩ := ih ⟨q.val + inc c, by omega⟩ (caseOf x) (by rw [inc_caseOf]; show q.val + inc c + _ + label l ≤ 9; omega)
    refine ⟨r, ?_, ?_⟩
    · simp only [trackO]; rw [hδ]; exact h1
    · rw [h2, inc_caseOf, hl]; show q.val + inc c + _ + label l = _; omega

/-- The binary adding network with real potentials: at every decay `d`, after any non-empty sequence with at
most nine counted steps, class unit `j` spikes iff `j` is the number of counted steps. -/
theorem badd_network (d : ℝ) (x : Bool × Bool) (l : List (Bool × Bool)) (h : label (x :: l) ≤ 9) (j : Fin 10) :
    (run d baddδ 0 miss (init : Net (Fin 10) (Fin 3)) (x :: l)).z j = decide (j.val = label (x :: l)) := by
  have hl : label (x :: l) = (if x.1 && x.2 then 1 else 0) + label l := rfl
  obtain ⟨r, h1, h2⟩ := track_badd l 0 (caseOf x) (by rw [inc_caseOf]; show 0 + _ + label l ≤ 9; omega)
  have h3 : r.1.val + inc r.2 = label (x :: l) := by
    rw [h2, inc_caseOf, hl]; show 0 + _ + label l = _; omega
  have hg := network_good d baddδ 0 miss caseOf miss_case miss_other x l r h1
  rw [hg.2.2.1 j, baddδ_some r.1 r.2 (by omega), ← h3]
  refine decide_eq_decide.mpr ⟨fun e => ?_, fun e => ?_⟩
  · exact (congrArg Fin.val (Option.some.inj e)).symm
  · exact congrArg some (Fin.ext e.symm)

/-- The answer depends on the input: unit 1 spikes after one counted step and not after an uncounted one. -/
theorem badd_units_differ (d : ℝ) :
    (run d baddδ 0 miss (init : Net (Fin 10) (Fin 3)) [(true, true)]).z 1 = true ∧
    (run d baddδ 0 miss (init : Net (Fin 10) (Fin 3)) [(true, false)]).z 1 = false := by
  constructor
  · rw [badd_network d (true, true) [] (by decide) 1]; decide
  · rw [badd_network d (true, false) [] (by decide) 1]; decide

/-- Exactly one class unit spikes: a unit other than the label is silent. -/
theorem badd_one_unit (d : ℝ) (x : Bool × Bool) (l : List (Bool × Bool)) (h : label (x :: l) ≤ 9) (j : Fin 10)
    (hj : j.val ≠ label (x :: l)) :
    (run d baddδ 0 miss (init : Net (Fin 10) (Fin 3)) (x :: l)).z j = false := by
  rw [badd_network d x l h j]; exact decide_eq_false hj

end LeakyGate.Gated
