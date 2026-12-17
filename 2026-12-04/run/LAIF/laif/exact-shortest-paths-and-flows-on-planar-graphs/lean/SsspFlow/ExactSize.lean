import SsspFlow.CutChain

/-!
# The size condition of the passes, for polynomial capacities

The passes need `M (Λ + 1) ≤ 5^τ` and `18 n (1 + 9^τ Σ c) + 1 ≤ (n + 2)^K`. For the least such `τ`, which
satisfies `5^τ < 5 M (Λ + 1)`, the factor `9^τ` is at most `25 (M (Λ + 1))^2`, so both conditions follow from
`M (Σ c + 1) ≤ (n + 2)^a` with `K = 3 a + 10`.

* `exists_passCount`: for `m ≥ 1` there is `τ` with `m ≤ 5^τ < 5 m`.
* `size_of_pow`: if `5^τ < 5 m`, `m ≤ (n + 2)^a`, `s ≤ (n + 2)^b` and `2 a + b + 10 ≤ K`, then
  `18 n (1 + 9^τ s) + 1 ≤ (n + 2)^K`.
* `exactFlow_of_boxes_poly`: `exactFlow_of_boxes_cut` with `Λ = Σ c`, the least `τ` and `K = 3 a + 10`, for
  capacities with `M (Σ c + 1) ≤ (n + 2)^a`.
* `triPath_poly`: on the triangle with capacity `3` on every dart the hypotheses hold together with `M = 2`,
  `τ = 3` and `a = 2`.
-/

set_option autoImplicit false

open scoped ENNReal

namespace SsspFlow.Congest

open XNode Kind FourColor FlowScaling
open Cslib.Congest Cslib.Congest.Algorithm

/-- For `m ≥ 1` there is `τ` with `m ≤ 5^τ < 5 m`: the least `τ` with `m ≤ 5^τ`. -/
theorem exists_passCount {m : ℕ} (hm : 1 ≤ m) : ∃ τ : ℕ, m ≤ 5 ^ τ ∧ 5 ^ τ < 5 * m := by
  classical
  have hex : ∃ τ : ℕ, m ≤ 5 ^ τ := by
    refine ⟨m, ?_⟩
    clear hm
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      rw [pow_succ]
      have : 1 ≤ 5 ^ m := Nat.one_le_pow _ _ (by norm_num)
      omega
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases hτ : Nat.find hex with
  | zero => simp; omega
  | succ t =>
    have h := Nat.find_min hex (m := t) (by omega)
    rw [pow_succ]
    omega

/-- **The size condition from polynomial sizes.** If `5^τ < 5 m`, `m ≤ (n + 2)^a`, `s ≤ (n + 2)^b` and
`2 a + b + 10 ≤ K`, then `18 n (1 + 9^τ s) + 1 ≤ (n + 2)^K`. -/
theorem size_of_pow {n τ m s a b K : ℕ} (hτ : 5 ^ τ < 5 * m) (hm : m ≤ (n + 2) ^ a) (hs : s ≤ (n + 2) ^ b)
    (hK : 2 * a + b + 10 ≤ K) : 18 * n * (1 + 9 ^ τ * s) + 1 ≤ (n + 2) ^ K := by
  obtain ⟨X, hX⟩ : ∃ X, X = (n + 2) ^ (2 * a + b) := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by rw [hX]; exact Nat.one_le_pow _ _ (by omega)
  have h9 : 9 ^ τ ≤ 25 * ((n + 2) ^ a) ^ 2 := by
    calc 9 ^ τ ≤ 25 ^ τ := Nat.pow_le_pow_left (by norm_num) _
      _ = (5 ^ τ) ^ 2 := by rw [show (25 : ℕ) = 5 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
      _ ≤ (5 * m) ^ 2 := Nat.pow_le_pow_left hτ.le _
      _ = 25 * m ^ 2 := by ring
      _ ≤ 25 * ((n + 2) ^ a) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)
  have h1 : 9 ^ τ * s ≤ 25 * X := by
    calc 9 ^ τ * s ≤ 25 * ((n + 2) ^ a) ^ 2 * (n + 2) ^ b := Nat.mul_le_mul h9 hs
      _ = 25 * X := by rw [hX]; ring
  have h2 : 18 * n * (1 + 9 ^ τ * s) + 1 ≤ 468 * ((n + 2) * X) := by
    have h3 : 18 * n * (1 + 9 ^ τ * s) ≤ 18 * n * (1 + 25 * X) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left h1 1)
    have h4 : n * 1 ≤ n * X := Nat.mul_le_mul_left n hX1
    nlinarith
  have h5 : 468 * ((n + 2) * X) ≤ (n + 2) ^ 9 * ((n + 2) * X) := by
    refine Nat.mul_le_mul_right _ ?_
    calc 468 ≤ 2 ^ 9 := by norm_num
      _ ≤ (n + 2) ^ 9 := Nat.pow_le_pow_left (by omega) _
  have h6 : (n + 2) ^ 9 * ((n + 2) * X) = (n + 2) ^ (2 * a + b + 10) := by rw [hX]; ring
  calc 18 * n * (1 + 9 ^ τ * s) + 1 ≤ (n + 2) ^ (2 * a + b + 10) := h6 ▸ h2.trans h5
    _ ≤ (n + 2) ^ K := Nat.pow_le_pow_right (by omega) hK

/-- **The exact maximum flow for polynomial capacities.** From the realization of metrics, distance labels, the
names of the faces and the aggregation primitive, for every exponent `a`: one algorithm, fixed before the
network, with messages of `C (log n + 1)^c` bits, such that the following holds for every connected planar
network `N` without isolated nodes and of diameter at most `D` whose dual network has `n` nodes and every simple
path `R` of `N` with between `1` and `D` edges. The dual network has a path `Q` through all portal corners with
flagged darts at its two ends. Let `c` be nonnegative capacities, `M ≥ 1` with `M (Σ c + 1) ≤ (n + 2)^a`, and
`τ` with `M (Σ c + 1) ≤ 5^τ < 5 M (Σ c + 1)`. Take one portal corner in every portal face and any node `v`. Then
there is a value `λ` of a flow below `c` such that the first `τ` passes with the bounds of the runs exist, and
for any such passes `⌈β_τ / 9^τ⌉ = λ`, the reduced lengths are nonnegative, the floors of their distances from
any face, along chains of fewer than `M` darts, are potentials of a flow of value `λ` below `c`, and no flow
below `c` has a larger value. -/
theorem exactFlow_of_boxes_poly {Cr Cl cl : ℕ} (hC : RealizationBox Cr) (hL : DistanceLabelBox Cl cl)
    (hF : FaceIdBox) (hA : AggBox) (a : ℕ) :
    ∃ C₀ c₀ : ℕ, ∀ n D : ℕ, 1 ≤ D →
      ∃ (σ : Type) (A : Algorithm (Fin n) (FlagIn n) σ (C₀ * (logN n + 1) ^ c₀)) (U : ℕ)
        (out : Fin n → σ → Fin n → Fin n → ℝ≥0∞), 1 ≤ U ∧
        ∀ {V : Type} [Fintype V] [DecidableEq V] (N : Net V) (e : V × V × Kind ≃ Fin n) (R : N.RPath),
          N.toRot.Planar → N.toRot.Connected → (∀ v, ∃ u, N.G.Adj v u) → N.DiamLE D → ∀ hL1 : 1 ≤ R.L,
          R.L ≤ D →
          ∃ (Q : SPath (dualNet N e)) (x y : (dualNet N e).G.Dart × Bool),
            Q.i = 0 ∧ Q.m ≤ 8 * D + 6 ∧ x.1.fst = Q.s Q.m ∧ y.1.fst = Q.s 0 ∧ x.2 = true ∧ y.2 = true ∧
            ∀ (cap : N.G.Dart → ℤ) (τ M : ℕ) (cor : N.toRot.dual.Vertex → N.G.Dart) (v : Fin n),
              (∀ d, 0 ≤ cap d) → 1 ≤ M →
              M * (∑ d : N.G.Dart, (cap d).toNat + 1) ≤ (n + 2) ^ a →
              M * (∑ d : N.G.Dart, (cap d).toNat + 1) ≤ 5 ^ τ →
              5 ^ τ < 5 * (M * (∑ d : N.G.Dart, (cap d).toNat + 1)) →
              (∀ f ∈ R.portals, R.Corner (cor f) ∧ N.toRot.dual.tail (cor f) = f) →
              ∃ lam : ℤ, R.plane.Feas cap lam ∧
              (∃ (C : ℕ → N.G.Dart → ℤ) (ψ : ℕ → N.toRot.dual.Vertex → ℤ) (J : ℕ → ℤ),
                R.plane.Passes R.portals (R.portals_nonempty hL1) τ cap
                  (R.runB e A U out (C₀ * (logN n + 1) ^ c₀ * (8 * D + 6) * 12) Q x y v cor) C ψ J) ∧
              ∀ (C : ℕ → N.G.Dart → ℤ) (ψ : ℕ → N.toRot.dual.Vertex → ℤ) (J : ℕ → ℤ),
                R.plane.Passes R.portals (R.portals_nonempty hL1) τ cap
                  (R.runB e A U out (C₀ * (logN n + 1) ^ c₀ * (8 * D + 6) * 12) Q x y v cor) C ψ J →
                R.plane.Exact cap lam M (9 ^ τ) (betaS J τ)
                  (phiS (fillS R.portals (R.portals_nonempty hL1) ψ fun i => R.plane.least (C i)) τ) := by
  obtain ⟨C₀, c₀, h⟩ := exactFlow_of_boxes_cut hC hL hF hA (3 * a + 10) (by omega)
  refine ⟨C₀, c₀, fun n D hD => ?_⟩
  obtain ⟨σ, A, U, out, hU, h⟩ := h n D hD
  refine ⟨σ, A, U, out, hU, ?_⟩
  intro V _ _ N e R hpl hcon hiso hdiam hL1 hLD
  obtain ⟨Q, x, y, q1, q2, q3, q4, q5, q6, h⟩ := h N e R hpl hcon hiso hdiam hL1 hLD
  refine ⟨Q, x, y, q1, q2, q3, q4, q5, q6, ?_⟩
  intro cap τ M cor v hcap hM hpoly hτ1 hτ2 hcor
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = ∑ d : N.G.Dart, (cap d).toNat := ⟨_, rfl⟩
  rw [← hs] at hpoly hτ1 hτ2
  have hsum : ∑ d, cap d = (s : ℤ) := by
    rw [hs]
    push_cast
    exact Finset.sum_congr rfl fun d _ => (Int.toNat_of_nonneg (hcap d)).symm
  have hsle : s ≤ (n + 2) ^ a := by
    have : s + 1 ≤ M * (s + 1) := Nat.le_mul_of_pos_left _ hM
    omega
  have hτ : (M : ℤ) * ((s : ℤ) + 1) ≤ 5 ^ τ := by exact_mod_cast hτ1
  have hsize : 18 * n * (1 + 9 ^ τ * ∑ d : N.G.Dart, (cap d).toNat) + 1 ≤ (n + 2) ^ (3 * a + 10) := by
    rw [← hs]
    exact size_of_pow hτ2 hpoly hsle (by omega)
  exact h cap τ M (s : ℤ) cor v hcap hM hsum.le hτ hsize hcor

/-- **The hypotheses of `exactFlow_of_boxes_poly` on the network and the capacities hold together.** On the
triangle with the path `0, 1, 2`, capacity `3` on every dart, `n = 45`, `D = 2`, `a = 2`, `M = 2` and `τ = 3`:
the network is planar, connected, without isolated nodes and of diameter at most `2`, the capacities sum to `18`,
`2 · 19 = 38 ≤ 47^2`, `38 ≤ 5^3 < 5 · 38`, a choice of portal corners exists, and the largest value of a flow
below the capacities is `6`. -/
theorem triPath_poly (e : Fin 3 × Fin 3 × Kind ≃ Fin 45) :
    triNet.toRot.Planar ∧ triNet.toRot.Connected ∧ (∀ v, ∃ u, triNet.G.Adj v u) ∧ triNet.DiamLE 2 ∧
      1 ≤ triPath.L ∧ triPath.L ≤ 2 ∧ (∀ _d : triNet.G.Dart, (0 : ℤ) ≤ 3) ∧ 1 ≤ 2 ∧
      ∑ _d : triNet.G.Dart, (3 : ℤ).toNat = 18 ∧
      2 * (∑ _d : triNet.G.Dart, (3 : ℤ).toNat + 1) ≤ (45 + 2) ^ 2 ∧
      2 * (∑ _d : triNet.G.Dart, (3 : ℤ).toNat + 1) ≤ 5 ^ 3 ∧
      5 ^ 3 < 5 * (2 * (∑ _d : triNet.G.Dart, (3 : ℤ).toNat + 1)) ∧
      (∃ cor : triNet.toRot.dual.Vertex → triNet.G.Dart,
        ∀ f ∈ triPath.portals, triPath.Corner (cor f) ∧ triNet.toRot.dual.tail (cor f) = f) ∧
      ∀ lam : ℤ, triPath.plane.Feas (fun _ => 3) lam → (∀ y, triPath.plane.Feas (fun _ => 3) y → y ≤ lam) →
        lam = 6 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, -, -, -, -, -, -, h13⟩ := triPath_wire_cut e
  have hcard : Fintype.card triNet.G.Dart = 6 := by decide
  have h3 : ∑ _d : triNet.G.Dart, (3 : ℤ).toNat = 18 := by
    simp [Finset.sum_const, Finset.card_univ, hcard]
  refine ⟨p1, p2, p3, p4, p5, p6, fun _ => by norm_num, by norm_num, h3, ?_, ?_, ?_, triPath.exists_cor, h13⟩
  · rw [h3]; norm_num
  · rw [h3]; norm_num
  · rw [h3]; norm_num

end SsspFlow.Congest
