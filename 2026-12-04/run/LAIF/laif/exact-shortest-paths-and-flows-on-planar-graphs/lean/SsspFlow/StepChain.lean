import Mathlib.Algebra.Order.BigOperators.Group.List
import SsspFlow.FlowScaling

/-!
# From portal bounds to an exact maximum flow

The passes of `notes/MAXFLOW.md` §2 and §3 on darts with a reversal and faces, with the sign `σ` of the darts of a
path `R`. The value of a flow is fixed by a closed chain `Z` of the dual with `σ`-sum `1` and capacity `λ`, a minimum
cut, and by potentials of a flow of value `λ`.

* `pass_le`: Part 1 of the Step Lemma. Filled potentials of a solution of the portal system give a flow below `9 C`.
* `chain_inv`: the residual capacities of every pass are nonnegative and satisfy invariant (I), and the value that
  remains is nonnegative.
* `chain_J`: Part 2 of the Step Lemma. The largest solvable value `J_i` satisfies `36 p_i ≤ 5 J_i + 4`.
* `exact_chain`: after `τ` passes with `5^τ ≥ M (Λ + 1)` and `λ ≤ Λ`, the rounded quotient `⌈β_τ / 9^τ⌉` is `λ`, the
  reduced lengths are nonnegative, and the floors of their distances from any face, along chains of fewer than `M`
  darts, are potentials of a flow of value `λ` below the capacities. No flow has a larger value.

The least costs in `Γ` enter through `DistOK`, and the distances of the reduced lengths through their triangle
inequality and chains that attain them.
-/

set_option autoImplicit false

namespace SsspFlow.FlowScaling

variable {Dart F : Type*} (G : Plane Dart F)

/-- A chain of darts from `x` to `y`: the left face of each dart is the right face of the next. -/
def Plane.Chain (Q : List Dart) (x y : F) : Prop :=
  List.IsChain (fun a b => G.lft a = G.rgt b) Q ∧ (∀ a ∈ Q.head?, G.rgt a = x) ∧
    (∀ a ∈ Q.getLast?, G.lft a = y) ∧ (Q = [] → x = y)

/-- Potentials of a flow of value `J` below the capacities `C`. -/
def Plane.Feas (C : Dart → ℤ) (J : ℤ) : Prop :=
  ∃ ψ : F → ℤ, ∀ e, ψ (G.lft e) - ψ (G.rgt e) ≤ C e - G.σ e * J

/-- Least costs `d` in `Γ`, the darts with `σ = 0`, from the faces of `P`: zero at the start, the triangle inequality
on the arcs of `Γ`, and a chain of `Γ` of that cost between any two faces of `P`. -/
structure Plane.DistOK (C : Dart → ℤ) (P : Finset F) (d : F → F → ℤ) : Prop where
  zero : ∀ p ∈ P, d p p = 0
  arc : ∀ e, G.σ e = 0 → ∀ p ∈ P, d p (G.lft e) ≤ d p (G.rgt e) + C e
  path : ∀ u ∈ P, ∀ v ∈ P, ∃ Q, G.Chain Q u v ∧ (∀ e ∈ Q, G.σ e = 0) ∧ (Q.map C).sum = d u v

/-- System(J) of the portal bounds `b`, with `K = 9`. -/
def Plane.Sys (P : Finset F) (C : Dart → ℤ) (b : F → F → ℤ) (J : ℤ) (ψ : F → ℤ) : Prop :=
  (∀ u ∈ P, ∀ v ∈ P, ψ v - ψ u ≤ b u v) ∧ ∀ e, G.σ e ≠ 0 → ψ (G.lft e) - ψ (G.rgt e) ≤ 9 * C e - G.σ e * J

/-- The filled potentials of pass `i`. -/
def fillS (P : Finset F) (hP : P.Nonempty) (ψ : ℕ → F → ℤ) (d : ℕ → F → F → ℤ) (i : ℕ) : F → ℤ :=
  fill P hP (ψ i) fun u v => 9 * d i u v

/-- `β_0 = 0`, `β_{i+1} = 9 β_i + J_i`. -/
def betaS (J : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | i + 1 => 9 * betaS J i + J i

/-- `Φ_0 = 0`, `Φ_{i+1} = 9 Φ_i + ϕ_i`. -/
def phiS (ϕ : ℕ → F → ℤ) : ℕ → F → ℤ
  | 0 => fun _ => 0
  | i + 1 => fun x => 9 * phiS ϕ i x + ϕ i x

/-- The reduced length of a dart for the scale `S`, the value `λ`, the flow `β` and the potentials `Φ`. -/
def Plane.red (S lam β : ℤ) (c : Dart → ℤ) (Φ : F → ℤ) (e : Dart) : ℤ :=
  S * (c e - G.σ e * lam) + Φ (G.rgt e) - Φ (G.lft e) + (S * lam - β)

/-- Potentials along a chain: their difference is at most the sum of any bounds on its darts. -/
theorem Plane.chain_le (ψ : F → ℤ) (w : Dart → ℤ) : ∀ (Q : List Dart) (x y : F), G.Chain Q x y →
    (∀ e ∈ Q, ψ (G.lft e) - ψ (G.rgt e) ≤ w e) → ψ y - ψ x ≤ (Q.map w).sum := by
  intro Q
  induction Q with
  | nil =>
    rintro x y ⟨-, -, -, h⟩ -
    simp [h rfl]
  | cons a Q ih =>
    rintro x y ⟨hc, hx, hy, -⟩ hw
    have hxa : G.rgt a = x := hx a (by simp)
    have ha := hw a (by simp)
    cases Q with
    | nil =>
      have hya : G.lft a = y := hy a (by simp)
      rw [hxa, hya] at ha
      simpa using ha
    | cons b Q' =>
      have hab : G.lft a = G.rgt b := by
        simpa using (List.isChain_cons_cons.mp hc).1
      have hc' := (List.isChain_cons_cons.mp hc).2
      have := ih (G.rgt b) y ⟨hc', by simp, fun z hz => hy z (by simpa using hz), by simp⟩
        (fun e he => hw e (List.mem_cons_of_mem _ he))
      simp only [List.map_cons, List.sum_cons] at this ⊢
      rw [hab, hxa] at ha
      linarith

theorem sum_aff (Z : List Dart) (a b : Dart → ℤ) (S y : ℤ) :
    (Z.map fun e => S * a e - b e * y).sum = S * (Z.map a).sum - (Z.map b).sum * y := by
  induction Z with
  | nil => simp
  | cons e Z ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

theorem sum_nonneg_of {Q : List Dart} {C : Dart → ℤ} (h : ∀ e ∈ Q, 0 ≤ C e) : 0 ≤ (Q.map C).sum :=
  List.sum_nonneg fun x hx => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact h e he

/-- **A cut bounds every flow.** A closed chain with `σ`-sum `1` and capacity `λ` bounds the value of every flow below
`S c` by `S λ`. -/
theorem Plane.le_cut {c : Dart → ℤ} {lam : ℤ} {Z : List Dart} {z : F} (hZ : G.Chain Z z z)
    (hZσ : (Z.map G.σ).sum = 1) (hZc : (Z.map c).sum = lam) {S y : ℤ} {ψ : F → ℤ}
    (hψ : ∀ e, ψ (G.lft e) - ψ (G.rgt e) ≤ S * c e - G.σ e * y) : y ≤ S * lam := by
  have h := G.chain_le ψ (fun e => S * c e - G.σ e * y) Z z z hZ fun e _ => hψ e
  rw [sum_aff, hZσ, hZc] at h
  linarith

/-- **Part 1 of the Step Lemma.** The filled potentials of a solution of System(J) give a flow of value `J` below
`9 C` on every dart. -/
theorem Plane.pass_le (P : Finset F) (hP : P.Nonempty) (hRP : ∀ e, G.σ e ≠ 0 → G.rgt e ∈ P ∧ G.lft e ∈ P)
    (C : Dart → ℤ) (d b : F → F → ℤ) (ψ : F → ℤ) (J : ℤ) (hd : G.DistOK C P d)
    (hb : ∀ u ∈ P, ∀ v ∈ P, b u v ≤ 9 * d u v) (hψ : G.Sys P C b J ψ) (e : Dart) :
    flow G (fill P hP ψ fun u v => 9 * d u v) J e ≤ 9 * C e :=
  step_feasible G P hP ψ (fun u v => 9 * d u v) (fun e => 9 * C e) J
    (fun p hp => by rw [hd.zero p hp, mul_zero])
    (fun p hp q hq => by
      have h1 := hψ.1 q hq p hp
      have h2 := hb q hq p hp
      linarith)
    (fun e he p hp => by
      have := hd.arc e he p hp
      linarith)
    (fun e he => ⟨(hRP e he).1, (hRP e he).2, hψ.2 e he⟩) e

section Chain

variable (P : Finset F) (hP : P.Nonempty) (hRP : ∀ e, G.σ e ≠ 0 → G.rgt e ∈ P ∧ G.lft e ∈ P)
  {c : Dart → ℤ} (hc : ∀ e, 0 ≤ c e) {lam : ℤ} (hfeas : G.Feas c lam)
  {Z : List Dart} {z : F} (hZ : G.Chain Z z z) (hZσ : (Z.map G.σ).sum = 1) (hZc : (Z.map c).sum = lam)
  {C : ℕ → Dart → ℤ} {d b : ℕ → F → F → ℤ} {ψ : ℕ → F → ℤ} {J : ℕ → ℤ} (hC0 : C 0 = c)
  (hCs : ∀ i e, C (i + 1) e = 9 * C i e - flow G (fillS P hP ψ d i) (J i) e)
  (hd : ∀ i, G.DistOK (C i) P (d i))
  (hb : ∀ i, ∀ u ∈ P, ∀ v ∈ P, 36 * d i u v ≤ 5 * b i u v ∧ b i u v ≤ 9 * d i u v)
  (hψ : ∀ i, G.Sys P (C i) (b i) (J i) (ψ i))
  (hJ : ∀ i J', (∃ ψ', G.Sys P (C i) (b i) J' ψ') → J' ≤ J i)

include hRP hc hZ hZσ hZc hC0 hCs hd hb hψ in
/-- **The passes.** The capacities of every pass are nonnegative and satisfy invariant (I), and the value that
remains, `9^i λ - β_i`, is nonnegative. -/
theorem Plane.chain_inv (i : ℕ) :
    (∀ e, 0 ≤ C i e) ∧
      (∀ e, C i e = 9 ^ i * c e - (phiS (fillS P hP ψ d) i (G.lft e) - phiS (fillS P hP ψ d) i (G.rgt e)) -
        G.σ e * betaS J i) ∧
      0 ≤ 9 ^ i * lam - betaS J i := by
  induction i with
  | zero =>
    refine ⟨fun e => by rw [hC0]; exact hc e, fun e => by rw [hC0]; simp [phiS, betaS], ?_⟩
    simp only [pow_zero, one_mul, betaS, sub_zero]
    rw [← hZc]
    exact sum_nonneg_of fun e _ => hc e
  | succ i ih =>
    obtain ⟨-, hI, -⟩ := ih
    have hle : ∀ e, flow G (fillS P hP ψ d i) (J i) e ≤ 9 * C i e := fun e =>
      G.pass_le P hP hRP (C i) (d i) (b i) (ψ i) (J i) (hd i) (fun u hu v hv => (hb i u hu v hv).2) (hψ i) e
    refine ⟨fun e => by rw [hCs]; linarith [hle e], fun e => ?_, ?_⟩
    · rw [hCs, hI e]
      simp only [phiS, betaS, fillS, flow, pow_succ]
      ring
    · have := G.le_cut hZ hZσ hZc (S := 9 ^ (i + 1)) (y := betaS J (i + 1))
        (ψ := fun x => fillS P hP ψ d i x + 9 * phiS (fillS P hP ψ d) i x) fun e => by
          have h1 := hle e
          have h2 := hI e
          simp only [flow, betaS, pow_succ] at h1 ⊢
          linarith
      linarith

include hRP hc hfeas hZ hZσ hZc hC0 hCs hd hb hψ hJ in
/-- **Part 2 of the Step Lemma.** The largest solvable value satisfies `36 p_i ≤ 5 J_i + 4`, for the value
`p_i = 9^i λ - β_i` that remains. -/
theorem Plane.chain_J (i : ℕ) : 36 * (9 ^ i * lam - betaS J i) ≤ 5 * J i + 4 := by
  obtain ⟨hC, hI, hp⟩ := G.chain_inv P hP hRP hc hZ hZσ hZc hC0 hCs hd hb hψ i
  obtain ⟨ψc, hψc⟩ := hfeas
  obtain ⟨p, hpd⟩ : ∃ p, p = 9 ^ i * lam - betaS J i := ⟨_, rfl⟩
  rw [← hpd] at hp ⊢
  have hpot : ∀ e, (9 ^ i * ψc (G.lft e) - phiS (fillS P hP ψ d) i (G.lft e)) -
      (9 ^ i * ψc (G.rgt e) - phiS (fillS P hP ψ d) i (G.rgt e)) ≤ C i e - G.σ e * p := by
    intro e
    have h1 := mul_le_mul_of_nonneg_left (hψc e) (pow_nonneg (by norm_num : (0 : ℤ) ≤ 9) i)
    have h2 := hI e
    rw [hpd]
    linarith
  have hdn : ∀ u ∈ P, ∀ v ∈ P, 0 ≤ d i u v := fun u hu v hv => by
    obtain ⟨Q, -, -, hQ⟩ := (hd i).path u hu v hv
    rw [← hQ]
    exact sum_nonneg_of fun e _ => hC e
  have hΓ : ∀ u ∈ P, ∀ v ∈ P, (9 ^ i * ψc v - phiS (fillS P hP ψ d) i v) -
      (9 ^ i * ψc u - phiS (fillS P hP ψ d) i u) ≤ d i u v := fun u hu v hv => by
    obtain ⟨Q, hQ, hσ0, hQs⟩ := (hd i).path u hu v hv
    have := G.chain_le (fun x => 9 ^ i * ψc x - phiS (fillS P hP ψ d) i x) (C i) Q u v hQ fun e he => by
      have h := hpot e
      rw [hσ0 e he, zero_mul, sub_zero] at h
      exact h
    rwa [hQs] at this
  obtain ⟨J', hJ'⟩ : ∃ J', J' = 36 * p / 5 := ⟨_, rfl⟩
  have hJ'0 : 0 ≤ J' := by omega
  have hsol : ∃ ψ', G.Sys P (C i) (b i) J' ψ' := by
    rcases eq_or_lt_of_le hp with h0 | hpos
    · have hJ0 : J' = 0 := by omega
      refine ⟨fun _ => 0, fun u hu v hv => ?_, fun e _ => ?_⟩
      · have h1 := (hb i u hu v hv).1
        have h2 := hdn u hu v hv
        show (0 : ℤ) - 0 ≤ b i u v
        linarith
      · have := hC e
        show (0 : ℤ) - 0 ≤ 9 * C i e - G.σ e * J'
        rw [hJ0]
        linarith
    · obtain ⟨h1, h2⟩ := system_solvable G (P : Set F) (C i) (d i) (b i)
        (fun x => 9 ^ i * ψc x - phiS (fillS P hP ψ d) i x) p J' hpos hJ'0 (by omega) hC
        (fun u hu v hv => hdn u hu v hv) (fun u hu v hv => (hb i u hu v hv).1) (fun u hu v hv => hΓ u hu v hv) hpot
      exact ⟨fun x => (J' * (9 ^ i * ψc x - phiS (fillS P hP ψ d) i x)) / p, fun u hu v hv => h1 u hu v hv,
        fun e _ => h2 e⟩
  have := hJ i J' hsol
  omega

include hRP hc hfeas hZ hZσ hZc hC0 hCs hd hb hψ hJ in
/-- **From portal bounds to an exact maximum flow.** After `τ` passes with `M (Λ + 1) ≤ 5^τ`, `1 ≤ M` and `λ ≤ Λ`,
the quotient `⌈β_τ / 9^τ⌉` is `λ` and the reduced lengths are nonnegative. For distances `dr` of the reduced lengths
from a face `f₀`, with the triangle inequality and attained along chains of fewer than `M` darts, the floors of
`(dr - Φ_τ(f₀) + Φ_τ) / 9^τ` are potentials of a flow of value `λ` below `c` on every dart. No flow below `c` has a
larger value. -/
theorem Plane.exact_chain (hσ : ∀ e, G.σ e ≤ 1) {τ M : ℕ} {Λ : ℤ} (hM : 1 ≤ M) (hΛ : lam ≤ Λ)
    (hτ : (M : ℤ) * (Λ + 1) ≤ 5 ^ τ) (f₀ : F) (dr : F → ℤ) :
    let S : ℤ := 9 ^ τ
    let β := betaS J τ
    let Φ := phiS (fillS P hP ψ d) τ
    let lo := (β + S - 1) / S
    (lo = lam ∧ ∀ e, 0 ≤ G.red S lo β c Φ e) ∧
      ((∀ e, dr (G.lft e) ≤ dr (G.rgt e) + G.red S lo β c Φ e) →
        (∀ x, ∃ Q, G.Chain Q f₀ x ∧ Q.length < M ∧ (Q.map (G.red S lo β c Φ)).sum = dr x) →
        ∀ e, flow G (fun x => (dr x - Φ f₀ + Φ x) / S) lo e ≤ c e) ∧
      ∀ y, G.Feas c y → y ≤ lo := by
  intro S β Φ lo
  have hSd : S = 9 ^ τ := rfl
  have hβd : β = betaS J τ := rfl
  have hΦd : Φ = phiS (fillS P hP ψ d) τ := rfl
  have hlod : lo = (β + S - 1) / S := rfl
  clear_value S β Φ lo
  have hS : (0 : ℤ) < S := by rw [hSd]; positivity
  obtain ⟨hCτ, hI, hp⟩ := G.chain_inv P hP hRP hc hZ hZσ hZc hC0 hCs hd hb hψ τ
  rw [← hSd, ← hβd, ← hΦd] at hI
  rw [← hSd, ← hβd] at hp
  have hsc := scaling_bound (fun i => 9 ^ i * lam - betaS J i) J
    (fun i => by simp only [betaS, pow_succ]; ring)
    (fun i => G.chain_J P hP hRP hc hfeas hZ hZσ hZc hC0 hCs hd hb hψ hJ i) τ
  simp only [pow_zero, one_mul, betaS, sub_zero] at hsc
  rw [← hSd, ← hβd] at hsc
  have hl0 : 0 ≤ lam := by
    rw [← hZc]
    exact sum_nonneg_of fun e _ => hc e
  have hM1 : (1 : ℤ) ≤ M := by exact_mod_cast hM
  have hpM : (M : ℤ) * (S * lam - β) < S := by
    have ha0 : (0 : ℤ) ≤ M * (S * lam - β + 1) := mul_nonneg (by positivity) (by linarith)
    have s1 := mul_le_mul_of_nonneg_left (show lam + 1 ≤ Λ + 1 by linarith) ha0
    have s2 := mul_le_mul_of_nonneg_left hτ (show (0 : ℤ) ≤ S * lam - β + 1 by linarith)
    have s3 : (M : ℤ) * (S * lam - β + 1) * (lam + 1) ≤ S * (lam + 1) := by linarith
    have s4 := le_of_mul_le_mul_right s3 (by linarith)
    linarith
  have hpS : S * lam - β < S := lt_of_le_of_lt (le_mul_of_one_le_left hp hM1) hpM
  have hlo : lo = lam := by
    rw [hlod, show β + S - 1 = (S - 1 - (S * lam - β)) + lam * S by ring, Int.add_mul_ediv_right _ _ hS.ne',
      Int.ediv_eq_zero_of_lt (by linarith [Int.add_one_le_iff.mpr hpS]) (by linarith), zero_add]
  rw [hlo]
  refine ⟨⟨rfl, fun e => ?_⟩, fun hdr hpath => ?_, fun y ⟨ψ', hψ'⟩ => ?_⟩
  · have := reduced_nonneg S (c e) (G.σ e) lam β (Φ (G.lft e) - Φ (G.rgt e)) (S * lam - β) (C τ e) (hI e) rfl
      (hCτ e) hp (hσ e)
    unfold Plane.red
    linarith
  · have rep : ∀ x, ∃ L q : ℤ, dr x - Φ f₀ + Φ x = S * L + q ∧ 0 ≤ q ∧ q + (S * lam - β) < S := by
      intro x
      obtain ⟨Q, hQ, hQl, hQs⟩ := hpath x
      have h := reduced_path G (fun e => c e - G.σ e * lam) Φ S (S * lam - β) Q f₀ x hQ.1 hQ.2.1 hQ.2.2.1 hQ.2.2.2
      have h' : dr x = S * (Q.map fun e => c e - G.σ e * lam).sum + Φ f₀ - Φ x + (S * lam - β) * Q.length := by
        rw [← hQs]
        exact h
      refine ⟨(Q.map fun e => c e - G.σ e * lam).sum, (S * lam - β) * Q.length, by linarith,
        mul_nonneg hp (by positivity), ?_⟩
      have hl : (Q.length : ℤ) + 1 ≤ M := by exact_mod_cast hQl
      nlinarith [mul_le_mul_of_nonneg_left hl hp]
    intro e
    refine exact_feasible G c _ lam (fun e => ?_) e
    beta_reduce
    obtain ⟨L, q, hA, hq0, hqp⟩ := rep (G.rgt e)
    have ht := hdr e
    unfold Plane.red at ht
    have hrgt : (dr (G.rgt e) - Φ f₀ + Φ (G.rgt e)) / S = L := by
      rw [hA, show S * L + q = q + L * S by ring, Int.add_mul_ediv_right _ _ hS.ne',
        Int.ediv_eq_zero_of_lt hq0 (by linarith), zero_add]
    rw [hrgt]
    have h1 : dr (G.lft e) - Φ f₀ + Φ (G.lft e) < (L + (c e - G.σ e * lam) + 1) * S := by
      linarith
    exact Int.lt_add_one_iff.mp (Int.ediv_lt_of_lt_mul hS h1)
  · have := G.le_cut hZ hZσ hZc (S := 1) (y := y) (ψ := ψ') fun e => by
      rw [one_mul]
      exact hψ' e
    linarith

end Chain

section Example

/-- One edge, with its two darts on the path `R`, and one face. -/
def edgePlane : Plane (Fin 2) Unit where
  rev := Fin.rev
  rgt := fun _ => ()
  σ := fun i => if i = 0 then 1 else -1
  rev_rev := Fin.rev_rev
  σ_rev := by decide

/-- **The hypotheses on the value can hold, and the value is sharp.** On one edge of capacity `3`, the dart forms a
closed chain with `σ`-sum `1` and capacity `3`, a flow of value `3` has potentials, and a flow of value `4` has
none. -/
theorem edgePlane_content :
    edgePlane.Chain [0] () () ∧ ([0].map edgePlane.σ).sum = 1 ∧
      ([0].map fun i : Fin 2 => if i = 0 then (3 : ℤ) else 0).sum = 3 ∧
      edgePlane.Feas (fun i => if i = 0 then 3 else 0) 3 ∧ ¬ edgePlane.Feas (fun i => if i = 0 then 3 else 0) 4 := by
  have hZ : edgePlane.Chain [0] () () := ⟨by simp, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  refine ⟨hZ, by decide, by decide, ⟨fun _ => 0, by decide⟩, ?_⟩
  rintro ⟨ψ, hψ⟩
  have := edgePlane.le_cut (c := fun i : Fin 2 => if i = 0 then (3 : ℤ) else 0) (lam := 3) hZ (by decide) (by decide)
    (S := 1) (y := 4) (ψ := ψ) fun e => by
      rw [one_mul]
      exact hψ e
  omega

end Example

end SsspFlow.FlowScaling
