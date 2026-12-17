import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Int.LeastGreatest
import SsspFlow.LeastCost

/-!
# The passes exist, and only the first `τ` of them matter

The passes of `notes/MAXFLOW.md` §3 for a rule `B` that gives the portal bounds of every capacity function. A
pass takes a solution `ψ` of the portal system with the largest solvable value `J`.

* `Plane.sys_le_cut`: a solvable value of the portal system is at most `9` times the capacity of a closed chain
  with `σ`-sum `1`.
* `Plane.exists_largest`: for nonnegative capacities and bounds between `0` and `9 d`, the portal system has a
  largest solvable value.
* `Plane.pick`, `Plane.pick_ok`: a solution with the largest value, and the flow of its filled potentials is
  below `9 C`.
* `Plane.Passes`: the first `τ` passes for the rule `B`.
* `Plane.exists_passes`: if the rule satisfies (B) on nonnegative capacities, the passes exist.
* `Plane.passes_nonneg`, `Plane.sum_passes`: the capacities of the passes are nonnegative, and their sum over all
  darts is `9^i` times the sum of the capacities.
* `Plane.Exact`, `Plane.exact_passes`: the conclusion of `Plane.exact_chain` from the first `τ` passes alone, with
  (B) required only for the capacities of these passes.

The hypotheses hold together on the triangle, see `triPath_passes` in `SsspFlow/PortalWire.lean`.
-/

set_option autoImplicit false

namespace SsspFlow.FlowScaling

variable {Dart F : Type*} (G : Plane Dart F)

theorem Plane.least_nonneg (C : Dart → ℤ) (u x : F) : 0 ≤ G.least C u x := by
  unfold Plane.least
  split_ifs <;> simp

theorem betaS_congr {J J' : ℕ → ℤ} (τ : ℕ) (h : ∀ i, i < τ → J' i = J i) : betaS J' τ = betaS J τ := by
  induction τ with
  | zero => rfl
  | succ τ ih =>
    simp only [betaS]
    rw [ih fun i hi => h i (by omega), h τ (by omega)]

theorem phiS_congr {ϕ ϕ' : ℕ → F → ℤ} (τ : ℕ) (h : ∀ i, i < τ → ϕ' i = ϕ i) : phiS ϕ' τ = phiS ϕ τ := by
  induction τ with
  | zero => rfl
  | succ τ ih =>
    funext x
    simp only [phiS]
    rw [ih fun i hi => h i (by omega), h τ (by omega)]

/-- The flow of face potentials sums to zero over all darts. -/
theorem Plane.sum_flow [Fintype Dart] (ϕ : F → ℤ) (J : ℤ) : ∑ e, flow G ϕ J e = 0 := by
  have h : ∑ e, flow G ϕ J (G.rev e) = ∑ e, flow G ϕ J e :=
    Equiv.sum_comp (Function.Involutive.toPerm G.rev G.rev_rev) _
  simp only [flow_rev, Finset.sum_neg_distrib] at h
  linarith

/-- The conclusion of the passes: for the scale `S`, the flow `β` and the potentials `Φ`, the quotient
`⌈β / S⌉` is `λ`, the reduced lengths are nonnegative, the floors of their distances from any face, along chains of
fewer than `M` darts, are potentials of a flow of value `λ` below `c`, and no flow below `c` has a larger value. -/
def Plane.Exact (c : Dart → ℤ) (lam : ℤ) (M : ℕ) (S β : ℤ) (Φ : F → ℤ) : Prop :=
  ((β + S - 1) / S = lam ∧ ∀ e, 0 ≤ G.red S ((β + S - 1) / S) β c Φ e) ∧
    (∀ (f₀ : F) (dr : F → ℤ), (∀ e, dr (G.lft e) ≤ dr (G.rgt e) + G.red S ((β + S - 1) / S) β c Φ e) →
      (∀ x, ∃ Q, G.Chain Q f₀ x ∧ Q.length < M ∧ (Q.map (G.red S ((β + S - 1) / S) β c Φ)).sum = dr x) →
      ∀ e, flow G (fun x => (dr x - Φ f₀ + Φ x) / S) ((β + S - 1) / S) e ≤ c e) ∧
    ∀ y, G.Feas c y → y ≤ (β + S - 1) / S

variable (P : Finset F) (hP : P.Nonempty)

open Classical in
/-- A solution of the portal system with the largest solvable value, if there is one. -/
noncomputable def Plane.pick (X : Dart → ℤ) (b : F → F → ℤ) : (F → ℤ) × ℤ :=
  if h : ∃ p : (F → ℤ) × ℤ, G.Sys P X b p.2 p.1 ∧ ∀ J', (∃ ψ', G.Sys P X b J' ψ') → J' ≤ p.2 then h.choose
  else (fun _ => 0, 0)

/-- The capacities after one pass with the bounds of the rule `B`. -/
noncomputable def Plane.stepC (B : (Dart → ℤ) → F → F → ℤ) (X : Dart → ℤ) : Dart → ℤ := fun e =>
  9 * X e - flow G (fill P hP (G.pick P X (B X)).1 fun u v => 9 * G.least X u v) (G.pick P X (B X)).2 e

/-- **The first `τ` passes** for the rule `B`: the capacities start at `c`, every pass `i < τ` takes a solution
`ψ i` of the portal system of `C i` with the bounds `B (C i)` and the largest solvable value `J i`, and the next
capacities are the residual capacities of the flow of the filled potentials in `9 C i`. -/
structure Plane.Passes (τ : ℕ) (c : Dart → ℤ) (B : (Dart → ℤ) → F → F → ℤ) (C : ℕ → Dart → ℤ) (ψ : ℕ → F → ℤ)
    (J : ℕ → ℤ) : Prop where
  zero : C 0 = c
  step : ∀ i, i < τ → ∀ e,
    C (i + 1) e = 9 * C i e - flow G (fillS P hP ψ (fun i => G.least (C i)) i) (J i) e
  sys : ∀ i, i < τ → G.Sys P (C i) (B (C i)) (J i) (ψ i)
  max : ∀ i, i < τ → ∀ J', (∃ ψ', G.Sys P (C i) (B (C i)) J' ψ') → J' ≤ J i

/-- The sum of the capacities of pass `i` over all darts is `9^i` times the sum of the capacities. -/
theorem Plane.sum_passes [Fintype Dart] {τ : ℕ} {c : Dart → ℤ} {B : (Dart → ℤ) → F → F → ℤ} {C : ℕ → Dart → ℤ}
    {ψ : ℕ → F → ℤ} {J : ℕ → ℤ} (h : G.Passes P hP τ c B C ψ J) (i : ℕ) (hi : i ≤ τ) :
    ∑ e, C i e = 9 ^ i * ∑ e, c e := by
  induction i with
  | zero => rw [h.zero]; simp
  | succ i ih =>
    rw [Finset.sum_congr rfl fun e _ => h.step i (by omega) e, Finset.sum_sub_distrib, ← Finset.mul_sum,
      G.sum_flow, sub_zero, ih (by omega), pow_succ]
    ring

variable (hRP : ∀ e, G.σ e ≠ 0 → G.rgt e ∈ P ∧ G.lft e ∈ P) (hjoin : ∀ u ∈ P, ∀ v ∈ P, ∃ Q, G.GChain u v Q)
  {Z : List Dart} {z : F} (hZ : G.Chain Z z z) (hZσ : (Z.map G.σ).sum = 1)

include hP hRP hjoin hZ hZσ in
/-- A solvable value of the portal system is at most `9` times the capacity of a closed chain with `σ`-sum `1`. -/
theorem Plane.sys_le_cut {X : Dart → ℤ} (hX : ∀ e, 0 ≤ X e) {b : F → F → ℤ}
    (hb : ∀ u ∈ P, ∀ v ∈ P, b u v ≤ 9 * G.least X u v) {J : ℤ} {ψ : F → ℤ} (hψ : G.Sys P X b J ψ) :
    J ≤ 9 * (Z.map X).sum :=
  G.le_cut (c := X) hZ hZσ rfl (S := 9) (y := J) (ψ := fill P hP ψ fun u v => 9 * G.least X u v) fun e => by
    have h : flow G (fill P hP ψ fun u v => 9 * G.least X u v) J e ≤ 9 * X e :=
      G.pass_le P hP hRP X (G.least X) b ψ J (G.distOK_least (fun e _ => hX e) P hjoin) hb hψ e
    unfold flow at h
    linarith

include hP hRP hjoin hZ hZσ in
/-- **A largest solvable value exists.** For nonnegative capacities, bounds between `0` and `9 d` and a closed
chain with `σ`-sum `1`, the portal system has a solution whose value is the largest solvable one. -/
theorem Plane.exists_largest {X : Dart → ℤ} (hX : ∀ e, 0 ≤ X e) {b : F → F → ℤ}
    (hb : ∀ u ∈ P, ∀ v ∈ P, 0 ≤ b u v ∧ b u v ≤ 9 * G.least X u v) :
    ∃ p : (F → ℤ) × ℤ, G.Sys P X b p.2 p.1 ∧ ∀ J', (∃ ψ', G.Sys P X b J' ψ') → J' ≤ p.2 := by
  obtain ⟨J, ⟨ψ, hψ⟩, hmax⟩ := Int.exists_greatest_of_bdd (P := fun J => ∃ ψ, G.Sys P X b J ψ)
    ⟨9 * (Z.map X).sum, fun J ⟨ψ, hψ⟩ =>
      G.sys_le_cut P hP hRP hjoin hZ hZσ hX (fun u hu v hv => (hb u hu v hv).2) hψ⟩
    ⟨0, fun _ => 0, fun u hu v hv => by
      show (0 : ℤ) - 0 ≤ b u v
      linarith [(hb u hu v hv).1], fun e _ => by
      show (0 : ℤ) - 0 ≤ 9 * X e - G.σ e * 0
      linarith [hX e]⟩
  exact ⟨(ψ, J), hψ, hmax⟩

include hRP hjoin hZ hZσ in
/-- **One pass.** For nonnegative capacities and bounds with (B), `pick` solves the portal system with the largest
solvable value, and the flow of its filled potentials is below `9 X`. -/
theorem Plane.pick_ok {X : Dart → ℤ} (hX : ∀ e, 0 ≤ X e) {b : F → F → ℤ}
    (hb : ∀ u ∈ P, ∀ v ∈ P, 36 * G.least X u v ≤ 5 * b u v ∧ b u v ≤ 9 * G.least X u v) :
    G.Sys P X b (G.pick P X b).2 (G.pick P X b).1 ∧
      (∀ J', (∃ ψ', G.Sys P X b J' ψ') → J' ≤ (G.pick P X b).2) ∧
      ∀ e, flow G (fill P hP (G.pick P X b).1 fun u v => 9 * G.least X u v) (G.pick P X b).2 e ≤ 9 * X e := by
  classical
  have hb' : ∀ u ∈ P, ∀ v ∈ P, 0 ≤ b u v ∧ b u v ≤ 9 * G.least X u v := fun u hu v hv => by
    have h1 := G.least_nonneg X u v
    have h2 := hb u hu v hv
    exact ⟨by linarith, h2.2⟩
  have h := G.exists_largest P hP hRP hjoin hZ hZσ hX hb'
  have hp : G.pick P X b = h.choose := dif_pos h
  obtain ⟨h1, h2⟩ := h.choose_spec
  rw [hp]
  exact ⟨h1, h2, fun e => G.pass_le P hP hRP X (G.least X) b _ _ (G.distOK_least (fun e _ => hX e) P hjoin)
    (fun u hu v hv => (hb u hu v hv).2) h1 e⟩

include hRP hjoin hZ hZσ in
/-- **The passes exist.** If the rule `B` satisfies (B) on all nonnegative capacities, then for nonnegative
capacities `c` and a closed chain with `σ`-sum `1` there are capacities, potentials and values that form the
passes. -/
theorem Plane.exists_passes {c : Dart → ℤ} (hc : ∀ e, 0 ≤ c e) (τ : ℕ) (B : (Dart → ℤ) → F → F → ℤ)
    (hB : ∀ X, (∀ e, 0 ≤ X e) → ∀ u ∈ P, ∀ v ∈ P,
      36 * G.least X u v ≤ 5 * B X u v ∧ B X u v ≤ 9 * G.least X u v) :
    ∃ (C : ℕ → Dart → ℤ) (ψ : ℕ → F → ℤ) (J : ℕ → ℤ), G.Passes P hP τ c B C ψ J := by
  obtain ⟨C, hCd⟩ : ∃ C : ℕ → Dart → ℤ, C = fun i => (G.stepC P hP B)^[i] c := ⟨_, rfl⟩
  have hC0 : C 0 = c := by rw [hCd]; rfl
  have hCs : ∀ i, C (i + 1) = G.stepC P hP B (C i) := fun i => by
    rw [hCd]
    exact Function.iterate_succ_apply' _ _ _
  have hn : ∀ i e, 0 ≤ C i e := by
    intro i
    induction i with
    | zero => intro e; rw [hC0]; exact hc e
    | succ i ih =>
      intro e
      obtain ⟨-, -, h3⟩ := G.pick_ok P hP hRP hjoin hZ hZσ ih (hB _ ih)
      have h4 := h3 e
      rw [hCs]
      show 0 ≤ 9 * C i e - flow G (fill P hP (G.pick P (C i) (B (C i))).1 fun u v => 9 * G.least (C i) u v)
        (G.pick P (C i) (B (C i))).2 e
      linarith
  exact ⟨C, fun i => (G.pick P (C i) (B (C i))).1, fun i => (G.pick P (C i) (B (C i))).2, hC0,
    fun i _ e => congrFun (hCs i) e,
    fun i _ => (G.pick_ok P hP hRP hjoin hZ hZσ (hn i) (hB _ (hn i))).1,
    fun i _ => (G.pick_ok P hP hRP hjoin hZ hZσ (hn i) (hB _ (hn i))).2.1⟩

section Trunc

variable {c : Dart → ℤ} (hc : ∀ e, 0 ≤ c e) {τ : ℕ} {B : (Dart → ℤ) → F → F → ℤ} {C : ℕ → Dart → ℤ}
  {ψ : ℕ → F → ℤ} {J : ℕ → ℤ} (hpass : G.Passes P hP τ c B C ψ J)
  (hB : ∀ i, i < τ → (∀ e, 0 ≤ C i e) → ∀ u ∈ P, ∀ v ∈ P,
    36 * G.least (C i) u v ≤ 5 * B (C i) u v ∧ B (C i) u v ≤ 9 * G.least (C i) u v)

include hRP hjoin hc hpass hB in
/-- The capacities of the first `τ` passes are nonnegative, if the bounds of each of these passes satisfy (B)
whenever its capacities are nonnegative. -/
theorem Plane.passes_nonneg (i : ℕ) (hi : i ≤ τ) : ∀ e, 0 ≤ C i e := by
  induction i with
  | zero => intro e; rw [hpass.zero]; exact hc e
  | succ i ih =>
    intro e
    have ih := ih (by omega)
    have h : flow G (fillS P hP ψ (fun i => G.least (C i)) i) (J i) e ≤ 9 * C i e :=
      G.pass_le P hP hRP (C i) (G.least (C i)) (B (C i)) (ψ i) (J i)
        (G.distOK_least (fun e _ => ih e) P hjoin) (fun u hu v hv => (hB i (by omega) ih u hu v hv).2)
        (hpass.sys i (by omega)) e
    rw [hpass.step i (by omega) e]
    linarith

include hRP hjoin hc hpass hB hZ hZσ in
/-- **From the first `τ` passes to an exact maximum flow.** Let the first `τ` passes be formed with a rule whose
bounds satisfy (B) for the capacities of these passes, with `M (Λ + 1) ≤ 5^τ`, `1 ≤ M` and `λ ≤ Λ`, where `λ` is
the capacity of a closed chain with `σ`-sum `1` and the value of a flow below `c`. Then the conclusion `Exact`
holds for `9^τ`, `β_τ` and `Φ_τ`. -/
theorem Plane.exact_passes {lam : ℤ} (hfeas : G.Feas c lam) (hZc : (Z.map c).sum = lam) (hσ : ∀ e, G.σ e ≤ 1)
    {M : ℕ} {Λ : ℤ} (hM : 1 ≤ M) (hΛ : lam ≤ Λ) (hτ : (M : ℤ) * (Λ + 1) ≤ 5 ^ τ) :
    G.Exact c lam M (9 ^ τ) (betaS J τ) (phiS (fillS P hP ψ fun i => G.least (C i)) τ) := by
  classical
  obtain ⟨hC0, hCs, hψ, hJ⟩ := hpass
  obtain ⟨Bi, hBi⟩ : ∃ Bi : (Dart → ℤ) → F → F → ℤ, ∀ X u v, Bi X u v = 9 * G.least X u v :=
    ⟨_, fun _ _ _ => rfl⟩
  -- the passes after `τ`, with the exact bounds
  obtain ⟨C', hC'lt, hC'ge⟩ : ∃ C' : ℕ → Dart → ℤ, (∀ i, i ≤ τ → C' i = C i) ∧
      ∀ i, τ ≤ i → C' (i + 1) = G.stepC P hP Bi (C' i) := by
    refine ⟨fun i => if i < τ then C i else (G.stepC P hP Bi)^[i - τ] (C τ), fun i hi => ?_, fun i hi => ?_⟩
    · by_cases h : i < τ
      · exact if_pos h
      · have : i = τ := by omega
        subst this
        show (if i < i then C i else (G.stepC P hP Bi)^[i - i] (C i)) = C i
        rw [if_neg h, Nat.sub_self]
        rfl
    · show (if i + 1 < τ then C (i + 1) else (G.stepC P hP Bi)^[i + 1 - τ] (C τ)) =
        G.stepC P hP Bi (if i < τ then C i else (G.stepC P hP Bi)^[i - τ] (C τ))
      rw [if_neg (by omega), if_neg (by omega), show i + 1 - τ = (i - τ) + 1 by omega,
        Function.iterate_succ_apply']
  obtain ⟨ψ', hψ'lt, hψ'ge⟩ : ∃ ψ' : ℕ → F → ℤ, (∀ i, i < τ → ψ' i = ψ i) ∧
      ∀ i, τ ≤ i → ψ' i = (G.pick P (C' i) (Bi (C' i))).1 :=
    ⟨fun i => if i < τ then ψ i else (G.pick P (C' i) (Bi (C' i))).1, fun i h => if_pos h,
      fun i h => if_neg (by omega)⟩
  obtain ⟨J', hJ'lt, hJ'ge⟩ : ∃ J' : ℕ → ℤ, (∀ i, i < τ → J' i = J i) ∧
      ∀ i, τ ≤ i → J' i = (G.pick P (C' i) (Bi (C' i))).2 :=
    ⟨fun i => if i < τ then J i else (G.pick P (C' i) (Bi (C' i))).2, fun i h => if_pos h,
      fun i h => if_neg (by omega)⟩
  obtain ⟨b', hb'lt, hb'ge⟩ : ∃ b' : ℕ → F → F → ℤ, (∀ i, i < τ → b' i = B (C i)) ∧
      ∀ i, τ ≤ i → b' i = Bi (C' i) :=
    ⟨fun i => if i < τ then B (C i) else Bi (C' i), fun i h => if_pos h, fun i h => if_neg (by omega)⟩
  have hCs' : ∀ i e, C' (i + 1) e =
      9 * C' i e - flow G (fillS P hP ψ' (fun i => G.least (C' i)) i) (J' i) e := by
    intro i e
    show C' (i + 1) e =
      9 * C' i e - flow G (fill P hP (ψ' i) fun u v => 9 * G.least (C' i) u v) (J' i) e
    by_cases h : i < τ
    · have h1 : C (i + 1) e = 9 * C i e - flow G (fill P hP (ψ i) fun u v => 9 * G.least (C i) u v) (J i) e :=
        hCs i h e
      rw [hC'lt (i + 1) (by omega), hC'lt i (by omega), hψ'lt i h, hJ'lt i h]
      exact h1
    · rw [hψ'ge i (by omega), hJ'ge i (by omega)]
      exact congrFun (hC'ge i (by omega)) e
  have hgood : ∀ i, (∀ e, 0 ≤ C' i e) →
      (∀ u ∈ P, ∀ v ∈ P, 36 * G.least (C' i) u v ≤ 5 * b' i u v ∧ b' i u v ≤ 9 * G.least (C' i) u v) ∧
        G.Sys P (C' i) (b' i) (J' i) (ψ' i) ∧
        ∀ J'', (∃ ψ'', G.Sys P (C' i) (b' i) J'' ψ'') → J'' ≤ J' i := by
    intro i hX
    by_cases h : i < τ
    · rw [hC'lt i h.le] at hX
      rw [hb'lt i h, hψ'lt i h, hJ'lt i h, hC'lt i h.le]
      exact ⟨hB i h hX, hψ i h, hJ i h⟩
    · have hb : ∀ u ∈ P, ∀ v ∈ P, 36 * G.least (C' i) u v ≤ 5 * Bi (C' i) u v ∧
          Bi (C' i) u v ≤ 9 * G.least (C' i) u v := fun u _ v _ => by
        rw [hBi]
        have := G.least_nonneg (C' i) u v
        constructor <;> linarith
      obtain ⟨h1, h2, -⟩ := G.pick_ok P hP hRP hjoin hZ hZσ hX hb
      rw [hb'ge i (by omega), hψ'ge i (by omega), hJ'ge i (by omega)]
      exact ⟨hb, h1, h2⟩
  have hn : ∀ i e, 0 ≤ C' i e := by
    intro i
    induction i with
    | zero => intro e; rw [hC'lt 0 (Nat.zero_le _), hC0]; exact hc e
    | succ i ih =>
      intro e
      obtain ⟨hb, hs, -⟩ := hgood i ih
      have h2 : flow G (fillS P hP ψ' (fun i => G.least (C' i)) i) (J' i) e ≤ 9 * C' i e :=
        G.pass_le P hP hRP (C' i) (G.least (C' i)) (b' i) (ψ' i) (J' i)
          (G.distOK_least (fun e _ => ih e) P hjoin) (fun u hu v hv => (hb u hu v hv).2) hs e
      rw [hCs']
      linarith
  have hmain := fun (f₀ : F) (dr : F → ℤ) =>
    G.exact_chain P hP hRP hc hfeas hZ hZσ hZc ((hC'lt 0 (Nat.zero_le _)).trans hC0) hCs'
      (fun i => G.distOK_least (fun e _ => hn i e) P hjoin) (fun i => (hgood i (hn i)).1)
      (fun i => (hgood i (hn i)).2.1) (fun i => (hgood i (hn i)).2.2) hσ hM hΛ hτ f₀ dr
  have hβ : betaS J' τ = betaS J τ := betaS_congr τ hJ'lt
  have hΦ : phiS (fillS P hP ψ' fun i => G.least (C' i)) τ = phiS (fillS P hP ψ fun i => G.least (C i)) τ :=
    phiS_congr τ fun i hi => by
      show (fill P hP (ψ' i) fun u v => 9 * G.least (C' i) u v) = fill P hP (ψ i) fun u v => 9 * G.least (C i) u v
      rw [hψ'lt i hi, hC'lt i hi.le]
  rw [← hβ, ← hΦ]
  unfold Plane.Exact
  obtain ⟨h1, -, h3⟩ := hmain z fun _ => 0
  exact ⟨h1, fun f₀ dr => (hmain f₀ dr).2.1, h3⟩

end Trunc

end SsspFlow.FlowScaling
