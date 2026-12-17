import SsspFlow.FlowConserve

/-!
# The passes and step 3 together

Step 3 needs `1 + S (Σ c + m) ≤ (n + 2)^K` for `S = 9^τ` and the number `m` of darts. For the passes of
`exactFlow_of_boxes_poly` with `M` above `m`, this follows from their bounds with `K = 3 a + 5`.

* `step3_size`: if `m < M`, `M (s + 1) ≤ (n + 2)^a` and `5^τ < 5 M (s + 1)`, then
  `1 + 9^τ (s + m) ≤ (n + 2)^(3 a + 5)`.
* `exactFlow_step3_of_boxes`: the passes of `exactFlow_of_boxes_poly`, followed by the algorithm of
  `exactStep3_of_bound` from any corner, give values whose floor potentials define an st-flow of the network of
  value `λ` below the capacities, and no st-flow below the capacities has a larger value.
* `triPath_step3_size`: on the triangle with capacity `3` on every dart the hypotheses on the numbers hold together
  with `M = 7`, `τ = 4` and `a = 2`.
-/

set_option autoImplicit false

open scoped ENNReal

namespace SsspFlow.Congest

open XNode Kind FourColor FlowScaling
open Cslib.Congest Cslib.Congest.Algorithm

/-- **The size condition of step 3 from the bounds of the passes.** -/
theorem step3_size (n a τ M s m : ℕ) (hm : m < M) (hX : M * (s + 1) ≤ (n + 2) ^ a)
    (hτ : 5 ^ τ < 5 * (M * (s + 1))) : 1 + 9 ^ τ * (s + m) ≤ (n + 2) ^ (3 * a + 5) := by
  set X := M * (s + 1) with hXd
  set Y := (n + 2) ^ a with hYd
  have h9 : 9 ^ τ ≤ (5 ^ τ) ^ 2 := by
    calc 9 ^ τ ≤ 25 ^ τ := Nat.pow_le_pow_left (by norm_num) τ
      _ = (5 ^ τ) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h5 : (5 ^ τ) ^ 2 ≤ (5 * X) ^ 2 := Nat.pow_le_pow_left hτ.le 2
  have hsm : s + m ≤ X := by
    rw [hXd]
    nlinarith
  have hXY3 : X ^ 3 ≤ Y ^ 3 := Nat.pow_le_pow_left hX 3
  have hY1 : 1 ≤ Y := Nat.one_le_pow _ _ (by omega)
  have hn3 : 32 ≤ (n + 2) ^ 5 := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ (n + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have hpow : (n + 2) ^ (3 * a + 5) = (n + 2) ^ 5 * Y ^ 3 := by
    rw [hYd, ← pow_mul, ← pow_add]
    ring_nf
  calc 1 + 9 ^ τ * (s + m) ≤ 1 + (5 * X) ^ 2 * X := by
        have := Nat.mul_le_mul (h9.trans h5) hsm
        omega
    _ = 1 + 25 * X ^ 3 := by ring
    _ ≤ 1 + 25 * Y ^ 3 := by omega
    _ ≤ 32 * Y ^ 3 := by
        have : 1 ≤ Y ^ 3 := Nat.one_le_pow _ _ hY1
        omega
    _ ≤ (n + 2) ^ 5 * Y ^ 3 := Nat.mul_le_mul_right _ hn3
    _ = (n + 2) ^ (3 * a + 5) := hpow.symm

/-- **The passes and step 3 give a maximum st-flow.** Assuming the cited results and the Exact SSSP bound: for
every `a` there are algorithms of the message model on the dual network, one whose runs give the bounds of the
passes (`exactFlow_of_boxes_poly`) and one for the distances of step 3 (`exactStep3_of_bound` with `K = 3 a + 5`), such
that on a planar connected network without isolated nodes of diameter at most `D`, for a simple path `R` of
`1 ≤ L ≤ D` edges, nonnegative capacities with `M (Σ c + 1) ≤ (n + 2)^a` for an `M` above the number of darts and
`M (Σ c + 1) ≤ 5^τ < 5 M (Σ c + 1)`, the following holds. There is a value `λ`, passes exist, and for every run of
the passes and every corner `x₀`, step 3 outputs values `dr ≥ 0` from `x₀` whose floor potentials define an
st-flow of value `λ` below the capacities on every dart, and no st-flow below the capacities has a larger value. -/
theorem exactFlow_step3_of_boxes {Cr Cl cl : ℕ} (hC : RealizationBox Cr) (hL : DistanceLabelBox Cl cl)
    (hF : FaceIdBox) (hA : AggBox) (hE : ExactSsspBound) (a : ℕ) :
    ∃ C₀ c₀ C₁ c₁ : ℕ, ∀ n D : ℕ, 1 ≤ D →
      ∃ (σ : Type) (A : Algorithm (Fin n) (FlagIn n) σ (C₀ * (logN n + 1) ^ c₀)) (U : ℕ)
        (out : Fin n → σ → Fin n → Fin n → ℝ≥0∞)
        (σ' : Type) (A' : Algorithm (Fin n) (OracleIn (Fin n)) σ' (C₁ * logN n ^ c₁))
        (out' : Fin n → σ' → ℕ∞ × Option (Fin n)), 1 ≤ U ∧
        ∀ {V : Type} [Fintype V] [DecidableEq V] (N : Net V) (e : V × V × Kind ≃ Fin n) (R : N.RPath),
          N.toRot.Planar → N.toRot.Connected → (∀ v, ∃ u, N.G.Adj v u) → N.DiamLE D → ∀ hL1 : 1 ≤ R.L,
          R.L ≤ D →
          ∃ (Q : SPath (dualNet N e)) (x y : (dualNet N e).G.Dart × Bool),
            Q.i = 0 ∧ Q.m ≤ 8 * D + 6 ∧ x.1.fst = Q.s Q.m ∧ y.1.fst = Q.s 0 ∧ x.2 = true ∧ y.2 = true ∧
            ∀ (cap : N.G.Dart → ℤ) (τ M : ℕ) (cor : N.toRot.dual.Vertex → N.G.Dart) (v : Fin n),
              (∀ d, 0 ≤ cap d) → Fintype.card N.G.Dart < M →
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
                let Φ := phiS (fillS R.portals (R.portals_nonempty hL1) ψ fun i => R.plane.least (C i)) τ
                let r := R.plane.red (9 ^ τ) lam (betaS J τ) cap Φ
                ∀ x₀ : N.G.Dart, ∃ dr : N.toRot.dual.Vertex → ℤ,
                  (∀ y : N.G.Dart, 0 ≤ dr (N.toRot.dual.tail y) ∧
                    (((out' (idx N e corner y) (A'.run (dualNet N e).G
                      ((dualNet N e).oracleIn (N.distLen e r) (N.distOff e x₀))
                      (C₁ * logN n ^ c₁ * (5 * D + 6)) (idx N e corner y))).1 : ℕ∞) : ℝ≥0∞) =
                      (((dr (N.toRot.dual.tail y)).toNat : ℕ) : ℝ≥0∞)) ∧
                  R.IsStFlow (flow R.plane (fun z => (dr z - Φ (N.toRot.dual.tail x₀) + Φ z) / 9 ^ τ) lam) lam ∧
                  (∀ d, flow R.plane (fun z => (dr z - Φ (N.toRot.dual.tail x₀) + Φ z) / 9 ^ τ) lam d ≤ cap d) ∧
                  ∀ (f : N.G.Dart → ℤ) (y : ℤ), R.IsStFlow f y → (∀ d, f d ≤ cap d) → y ≤ lam := by
  obtain ⟨C₀, c₀, hP⟩ := exactFlow_of_boxes_poly hC hL hF hA a
  obtain ⟨C₁, c₁, hS3⟩ := exactStep3_of_bound hE (3 * a + 5)
  refine ⟨C₀, c₀, C₁, c₁, fun n D hD => ?_⟩
  obtain ⟨σ, A, U, out, hU, hP⟩ := hP n D hD
  obtain ⟨σ', A', out', hS3⟩ := hS3 n D hD
  refine ⟨σ, A, U, out, σ', A', out', hU, ?_⟩
  intro V _ _ N e R hpl hcon hiso hdiam hL1 hLD
  obtain ⟨Q, x, y, q1, q2, q3, q4, q5, q6, hP⟩ := hP N e R hpl hcon hiso hdiam hL1 hLD
  refine ⟨Q, x, y, q1, q2, q3, q4, q5, q6, ?_⟩
  intro cap τ M cor v hcap hM hpoly hτ1 hτ2 hcor
  obtain ⟨lam, hFe, hex, hall⟩ := hP cap τ M cor v hcap (by omega) hpoly hτ1 hτ2 hcor
  refine ⟨lam, hFe, hex, fun C ψ J hp => ?_⟩
  intro Φ r x₀
  have hE' := hall C ψ J hp
  have hsum : ∑ d, cap d = ((∑ d : N.G.Dart, (cap d).toNat : ℕ) : ℤ) := by
    push_cast
    exact Finset.sum_congr rfl fun d _ => (Int.toNat_of_nonneg (hcap d)).symm
  have hsz : 1 + (9 : ℤ) ^ τ * (∑ d, cap d + Fintype.card N.G.Dart) ≤ (((n + 2) ^ (3 * a + 5) : ℕ) : ℤ) := by
    rw [hsum]
    exact_mod_cast step3_size n a τ M _ _ hM hpoly hτ2
  obtain ⟨-, dr, hdr, hfl⟩ := hS3 N e R hpl hcon hiso hdiam cap lam M (9 ^ τ) (betaS J τ) Φ x₀ hE' hM
    (by positivity) hsz
  have hmax : ∀ y, R.plane.Feas cap y → y ≤ lam := fun y hy => by
    have h := hE'
    unfold Plane.Exact at h
    rw [← h.1.1]
    exact h.2.2 y hy
  exact ⟨dr, hdr, R.flow_isStFlow hL1 _ lam, hfl, (R.isMaxStFlow hpl hcon hL1 hFe hmax).2⟩

/-- **The hypotheses on the numbers hold together.** On the triangle with capacity `3` on every dart, `n = 45`,
`a = 2`, `M = 7` and `τ = 4`: there are `6 < 7` darts, the capacities sum to `18`, `7 · 19 = 133 ≤ 47^2` and
`133 ≤ 5^4 < 5 · 133`. -/
theorem triPath_step3_size :
    Fintype.card triNet.G.Dart < 7 ∧ ∑ _d : triNet.G.Dart, (3 : ℤ).toNat = 18 ∧
      7 * (∑ _d : triNet.G.Dart, (3 : ℤ).toNat + 1) ≤ (45 + 2) ^ 2 ∧
      7 * (∑ _d : triNet.G.Dart, (3 : ℤ).toNat + 1) ≤ 5 ^ 4 ∧
      5 ^ 4 < 5 * (7 * (∑ _d : triNet.G.Dart, (3 : ℤ).toNat + 1)) := by
  have hcard : Fintype.card triNet.G.Dart = 6 := by decide
  have h3 : ∑ _d : triNet.G.Dart, (3 : ℤ).toNat = 18 := by
    simp [Finset.sum_const, Finset.card_univ, hcard]
  refine ⟨by omega, h3, ?_, ?_, ?_⟩ <;> rw [h3] <;> norm_num

end SsspFlow.Congest
