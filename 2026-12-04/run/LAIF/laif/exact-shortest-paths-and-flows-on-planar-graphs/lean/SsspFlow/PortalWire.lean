import SsspFlow.PassExist
import SsspFlow.PortalChain

/-!
# The portal bounds of every pass, from the algorithm

Let `R` be a simple path of a connected plane network `N` with `L ≥ 1` edges, and let the dual network have `n`
nodes. In pass `i` the costs are the capacities `C i`, the lengths of the dual network are the scaled lengths of
these costs, and the bound between two portal faces is read off the values of one run at one corner of each face.

* `Net.capM_natG`, `Net.RPath.size_pass`: for the capacities of pass `i ≤ τ`, `1 + Σ C i ≤ 1 + 9^τ Σ c`.
* `Net.RPath.exists_cor`: every portal face has a portal corner, so a choice of corners exists.
* `portalBounds_path`: `portalBounds_of_boxes` with the path through the portal corners fixed before the costs.
* `Net.RPath.runB`: the bounds of a capacity function, from the values of the run.
* `exactFlow_of_boxes`: from the realization of metrics, distance labels, the names of the faces and the
  aggregation primitive. If `18 n (1 + 9^τ Σ c) + 1 ≤ (n + 2)^K`, the first `τ` passes with the bounds of the runs
  exist, and for any such passes the conclusion `Plane.Exact` holds: `⌈β_τ / 9^τ⌉` is the value of a maximum
  flow, and the floors of the distances of the reduced lengths are potentials of a maximum flow below `c`.
* `triPath_passes`, `triPath_wire`: on the triangle with the path `0, 1, 2` and capacity `3` on every dart, the
  hypotheses hold together, the least cost between the two portal faces is `3` and the flow value is `6`.
-/

set_option autoImplicit false

open scoped ENNReal

namespace SsspFlow.Congest

open XNode Kind FourColor FlowScaling
open Cslib.Congest Cslib.Congest.Algorithm

namespace Net

variable {V : Type} [Fintype V] [DecidableEq V] {N : Net V}

/-- For nonnegative capacities, `M = 1 + Σ C`. -/
theorem capM_natG {C : N.G.Dart → ℤ} (hC : ∀ e, 0 ≤ C e) :
    ((N.capM (natG C) : ℕ) : ℤ) = 1 + ∑ x : N.G.Dart, C x := by
  have h : ((N.capM (natG C) : ℕ) : ℤ) = 1 + ∑ x : N.G.Dart, N.costZ (natG C) x := by
    unfold capM costZ
    push_cast
    rfl
  rw [h, costZ_natG hC]

/-- **The size of the costs of a pass.** For the capacities of pass `i ≤ τ`, `M = 1 + Σ C i` is at most
`1 + 9^τ Σ c`. -/
theorem RPath.size_pass (R : N.RPath) (hL : 1 ≤ R.L) {τ : ℕ} {cap : N.G.Dart → ℤ}
    {B : (N.G.Dart → ℤ) → N.toRot.dual.Vertex → N.toRot.dual.Vertex → ℤ} {C : ℕ → N.G.Dart → ℤ}
    {ψ : ℕ → N.toRot.dual.Vertex → ℤ} {J : ℕ → ℤ}
    (hpass : R.plane.Passes R.portals (R.portals_nonempty hL) τ cap B C ψ J) (hcap : ∀ e, 0 ≤ cap e) {i : ℕ}
    (hi : i ≤ τ) (hC : ∀ e, 0 ≤ C i e) :
    N.capM (natG (C i)) ≤ 1 + 9 ^ τ * ∑ x : N.G.Dart, (cap x).toNat := by
  have h1 := capM_natG hC
  have h2 : ∑ x : N.G.Dart, C i x = 9 ^ i * ∑ x : N.G.Dart, cap x :=
    R.plane.sum_passes R.portals (R.portals_nonempty hL) hpass i hi
  have h3 : (∑ x : N.G.Dart, cap x) = ((∑ x : N.G.Dart, (cap x).toNat : ℕ) : ℤ) := by
    push_cast
    exact Finset.sum_congr rfl fun x _ => (Int.toNat_of_nonneg (hcap x)).symm
  rw [h2, h3] at h1
  have h4 : N.capM (natG (C i)) = 1 + 9 ^ i * ∑ x : N.G.Dart, (cap x).toNat := by exact_mod_cast h1
  rw [h4]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi)) 1

open Classical in
/-- A choice of one portal corner in every portal face exists. -/
theorem RPath.exists_cor (R : N.RPath) :
    ∃ cor : N.toRot.dual.Vertex → N.G.Dart, ∀ f ∈ R.portals, R.Corner (cor f) ∧ N.toRot.dual.tail (cor f) = f :=
  ⟨fun f => if h : f ∈ R.portals then (R.portal_corner h).choose else R.a 0, fun f hf => by
    simp only [hf, dif_pos]
    exact (R.portal_corner hf).choose_spec⟩

/-- **The bounds of a capacity function, from the values of the run.** The run of `A` for `T` rounds on the dual
network with the scaled lengths of the costs of `X`, the path `Q` and the flagged darts `x`, `y`; the bound between
two faces is the rounding of the value that node `v` holds for the chosen corners of the two faces. -/
noncomputable def RPath.runB (R : N.RPath) {n : ℕ} (e : V × V × Kind ≃ Fin n) {σ : Type} {B : ℕ}
    (A : Algorithm (Fin n) (FlagIn n) σ B) (U : ℕ) (out : Fin n → σ → Fin n → Fin n → ℝ≥0∞) (T : ℕ)
    (Q : SPath (dualNet N e)) (x y : (dualNet N e).G.Dart × Bool) (v : Fin n)
    (cor : N.toRot.dual.Vertex → N.G.Dart) (X : N.G.Dart → ℤ) (u w : N.toRot.dual.Vertex) : ℤ :=
  (portalB n U (out v (A.run (dualNet N e).G (flagIn (dualNet N e) (R.scaled (natG X) e) Q.r Q.sp (some (x, y)))
    T v) (idx N e corner (cor u)) (idx N e corner (cor w))) : ℤ)

end Net

/-- **The portal bounds in `Õ(D)` rounds, with one path for all costs.** As `portalBounds_of_boxes`, with the
path `Q` through all portal corners and the flagged darts at its two ends fixed before the costs `g`. -/
theorem portalBounds_path {Cr Cl cl : ℕ} (hC : RealizationBox Cr) (hL : DistanceLabelBox Cl cl)
    (hF : FaceIdBox) (hA : AggBox) (K : ℕ) (hK : 4 ≤ K) :
    ∃ C c : ℕ, ∀ n D : ℕ, 1 ≤ D →
      ∃ (σ : Type) (A : Algorithm (Fin n) (FlagIn n) σ (C * (logN n + 1) ^ c)) (U : ℕ)
        (out : Fin n → σ → Fin n → Fin n → ℝ≥0∞), 1 ≤ U ∧
        ∀ {V : Type} [Fintype V] [DecidableEq V] (N : Net V) (e : V × V × Kind ≃ Fin n) (R : N.RPath),
          N.toRot.Planar → N.toRot.Connected → (∀ v, ∃ u, N.G.Adj v u) → N.DiamLE D → 1 ≤ R.L → R.L ≤ D →
          ∃ (Q : SPath (dualNet N e)) (x y : (dualNet N e).G.Dart × Bool),
            Q.i = 0 ∧ Q.m ≤ 8 * D + 6 ∧ x.1.fst = Q.s Q.m ∧ y.1.fst = Q.s 0 ∧ x.2 = true ∧ y.2 = true ∧
            ∀ g : V → V → ℕ, (∀ u w, ¬ N.G.Adj u w → g u w = 0) → 18 * n * N.capM g + 1 ≤ (n + 2) ^ K →
            ∀ (v : Fin n) (z z' : N.G.Dart), R.Corner z → R.Corner z' →
              36 * R.plane.least (N.costZ g) (N.toRot.dual.tail z) (N.toRot.dual.tail z') ≤
                  5 * (portalB n U (out v (A.run (dualNet N e).G
                    (flagIn (dualNet N e) (R.scaled g e) Q.r Q.sp (some (x, y)))
                    (C * (logN n + 1) ^ c * (8 * D + 6) * 12) v) (idx N e corner z) (idx N e corner z')) : ℤ) ∧
                (portalB n U (out v (A.run (dualNet N e).G
                    (flagIn (dualNet N e) (R.scaled g e) Q.r Q.sp (some (x, y)))
                    (C * (logN n + 1) ^ c * (8 * D + 6) * 12) v) (idx N e corner z) (idx N e corner z')) : ℤ) ≤
                  9 * R.plane.least (N.costZ g) (N.toRot.dual.tail z) (N.toRot.dual.tail z') := by
  obtain ⟨C, c, hPV⟩ := pathValues_of_boxes hC hL hF hA K
  refine ⟨C, c, fun n D hD => ?_⟩
  have h12 : 12 ≤ (n + 2) ^ K :=
    calc 12 ≤ 2 ^ 4 := by norm_num
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
      _ ≤ (n + 2) ^ K := Nat.pow_le_pow_left (by omega) K
  obtain ⟨σ, A, U, out, hU, hval⟩ := hPV n 12 (8 * D + 6) (by norm_num) h12 (by omega)
  refine ⟨σ, A, U, out, hU, ?_⟩
  intro V _ _ N e R hpl hcon hiso hdiam hL1 hLD
  obtain ⟨Q, hi, hm, -, hmem⟩ := R.exists_spath hL1 e
  have hdiam' : (dualNet N e).DiamLE (8 * D + 6) := diamLE_mono (dualNet_diam hdiam) (by omega)
  have hne : idx N e corner (R.a 0) ≠ idx N e m1 (R.a 0) := fun h => by
    have := e.injective h
    simp at this
  have hadj : ∀ a, ∃ c, (dualNet N e).G.Adj a c := fun a => by
    by_cases h : a = idx N e corner (R.a 0)
    · exact exists_adj_of_diam _ hdiam' (h ▸ hne)
    · exact exists_adj_of_diam _ hdiam' h
  obtain ⟨cx, hx⟩ := hadj (Q.s Q.m)
  obtain ⟨cy, hy⟩ := hadj (Q.s 0)
  have hcor : ∀ z, R.Corner z → ∃ j, j ≤ Q.m ∧ Q.s j = idx N e corner z := by
    rintro z ⟨k, hk, rfl | rfl⟩
    exacts [(hmem k hk).1, (hmem k hk).2]
  refine ⟨Q, (⟨(Q.s Q.m, cx), hx⟩, true), (⟨(Q.s 0, cy), hy⟩, true), hi, by omega, rfl, rfl, rfl, rfl,
    fun g hg hB v z z' hz hz' => ?_⟩
  obtain ⟨j, hj, hjz⟩ := hcor z hz
  obtain ⟨j', hj', hjz'⟩ := hcor z' hz'
  have h := hval (dualNet N e) (R.scaled g e) Q (⟨(Q.s Q.m, cx), hx⟩, true) (⟨(Q.s 0, cy), hy⟩, true)
    (dualNet_planar hpl hiso hdiam hcon) hdiam' (R.lensIn_scaled hg e hB) (by omega) rfl rfl rfl rfl v j j' hj hj'
  rw [hjz, hjz'] at h
  exact R.portal_bounds hL1 g e hU hz hz' h.1 h.2

/-- **An exact maximum flow from the portal bounds of the runs.** From the realization of metrics, distance
labels, the names of the faces and the aggregation primitive: one algorithm, fixed before the network, with
messages of `C (log n + 1)^c` bits, such that the following holds for every connected planar network `N` of
diameter at most `D` whose dual network has `n` nodes and every simple path `R` of `N` with between `1` and `D`
edges. The dual network has a path `Q` through all portal corners with flagged darts at its two ends. Let `c` be
nonnegative capacities, `λ ≤ Λ` the capacity of a closed chain of the dual map with `σ`-sum `1` and the value of a
flow below `c`, `M (Λ + 1) ≤ 5^τ` with `1 ≤ M`, and `18 n (1 + 9^τ Σ c) + 1 ≤ (n + 2)^K`. Take one portal corner
in every portal face and any node `v`. In every pass the bounds are the roundings of the values that `v` holds
after `C (log n + 1)^c (8 D + 6) 12` rounds of the run with the scaled lengths of the capacities of the pass.
Then the first `τ` passes exist, and for any such passes `⌈β_τ / 9^τ⌉ = λ`, the reduced lengths are nonnegative,
the floors of their distances from any face are potentials of a flow of value `λ` below `c`, and no flow below `c`
has a larger value. -/
theorem exactFlow_of_boxes {Cr Cl cl : ℕ} (hC : RealizationBox Cr) (hL : DistanceLabelBox Cl cl)
    (hF : FaceIdBox) (hA : AggBox) (K : ℕ) (hK : 4 ≤ K) :
    ∃ C₀ c₀ : ℕ, ∀ n D : ℕ, 1 ≤ D →
      ∃ (σ : Type) (A : Algorithm (Fin n) (FlagIn n) σ (C₀ * (logN n + 1) ^ c₀)) (U : ℕ)
        (out : Fin n → σ → Fin n → Fin n → ℝ≥0∞), 1 ≤ U ∧
        ∀ {V : Type} [Fintype V] [DecidableEq V] (N : Net V) (e : V × V × Kind ≃ Fin n) (R : N.RPath),
          N.toRot.Planar → N.toRot.Connected → (∀ v, ∃ u, N.G.Adj v u) → N.DiamLE D → ∀ hL1 : 1 ≤ R.L,
          R.L ≤ D →
          ∃ (Q : SPath (dualNet N e)) (x y : (dualNet N e).G.Dart × Bool),
            Q.i = 0 ∧ Q.m ≤ 8 * D + 6 ∧ x.1.fst = Q.s Q.m ∧ y.1.fst = Q.s 0 ∧ x.2 = true ∧ y.2 = true ∧
            ∀ (cap : N.G.Dart → ℤ) (lam : ℤ) (Z : List N.G.Dart) (z : N.toRot.dual.Vertex) (τ M : ℕ) (Λ : ℤ)
              (cor : N.toRot.dual.Vertex → N.G.Dart) (v : Fin n),
              (∀ d, 0 ≤ cap d) → R.plane.Feas cap lam → R.plane.Chain Z z z → (Z.map R.plane.σ).sum = 1 →
              (Z.map cap).sum = lam → 1 ≤ M → lam ≤ Λ → (M : ℤ) * (Λ + 1) ≤ 5 ^ τ →
              18 * n * (1 + 9 ^ τ * ∑ d : N.G.Dart, (cap d).toNat) + 1 ≤ (n + 2) ^ K →
              (∀ f ∈ R.portals, R.Corner (cor f) ∧ N.toRot.dual.tail (cor f) = f) →
              (∃ (C : ℕ → N.G.Dart → ℤ) (ψ : ℕ → N.toRot.dual.Vertex → ℤ) (J : ℕ → ℤ),
                R.plane.Passes R.portals (R.portals_nonempty hL1) τ cap
                  (R.runB e A U out (C₀ * (logN n + 1) ^ c₀ * (8 * D + 6) * 12) Q x y v cor) C ψ J) ∧
              ∀ (C : ℕ → N.G.Dart → ℤ) (ψ : ℕ → N.toRot.dual.Vertex → ℤ) (J : ℕ → ℤ),
                R.plane.Passes R.portals (R.portals_nonempty hL1) τ cap
                  (R.runB e A U out (C₀ * (logN n + 1) ^ c₀ * (8 * D + 6) * 12) Q x y v cor) C ψ J →
                R.plane.Exact cap lam M (9 ^ τ) (betaS J τ)
                  (phiS (fillS R.portals (R.portals_nonempty hL1) ψ fun i => R.plane.least (C i)) τ) := by
  classical
  obtain ⟨C₀, c₀, hPB⟩ := portalBounds_path hC hL hF hA K hK
  refine ⟨C₀, c₀, fun n D hD => ?_⟩
  obtain ⟨σ, A, U, out, hU, hbd⟩ := hPB n D hD
  refine ⟨σ, A, U, out, hU, ?_⟩
  intro V _ _ N e R hpl hcon hiso hdiam hL1 hLD
  obtain ⟨Q, x, y, q1, q2, q3, q4, q5, q6, hbd⟩ := hbd N e R hpl hcon hiso hdiam hL1 hLD
  refine ⟨Q, x, y, q1, q2, q3, q4, q5, q6, ?_⟩
  intro cap lam Z z τ M Λ cor v hcap hfeas hZ hZσ hZc hM hΛ hτ hsize hcor
  -- (B) for the bounds of the run, for nonnegative capacities of small size
  have hBw : ∀ X : N.G.Dart → ℤ, (∀ d, 0 ≤ X d) → 18 * n * N.capM (Net.natG X) + 1 ≤ (n + 2) ^ K →
      ∀ u ∈ R.portals, ∀ w ∈ R.portals,
        36 * R.plane.least X u w ≤
            5 * R.runB e A U out (C₀ * (logN n + 1) ^ c₀ * (8 * D + 6) * 12) Q x y v cor X u w ∧
          R.runB e A U out (C₀ * (logN n + 1) ^ c₀ * (8 * D + 6) * 12) Q x y v cor X u w ≤
            9 * R.plane.least X u w := by
    intro X hX hsz u hu w hw
    have h := hbd (Net.natG X) (Net.natG_off X) hsz v (cor u) (cor w) (hcor u hu).1 (hcor w hw).1
    rw [Net.costZ_natG hX, (hcor u hu).2, (hcor w hw).2] at h
    exact h
  have hsz : ∀ {B : (N.G.Dart → ℤ) → N.toRot.dual.Vertex → N.toRot.dual.Vertex → ℤ} {C : ℕ → N.G.Dart → ℤ}
      {ψ : ℕ → N.toRot.dual.Vertex → ℤ} {J : ℕ → ℤ},
      R.plane.Passes R.portals (R.portals_nonempty hL1) τ cap B C ψ J → ∀ i, i ≤ τ → (∀ d, 0 ≤ C i d) →
      18 * n * N.capM (Net.natG (C i)) + 1 ≤ (n + 2) ^ K := fun hpass i hi hCi =>
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (R.size_pass hL1 hpass hcap hi hCi)) 1).trans hsize
  have hσ : ∀ d, R.plane.σ d ≤ 1 := fun d => by
    show R.sig d ≤ 1
    rcases R.sig_cases d with h | h | h <;> rw [h] <;> norm_num
  refine ⟨?_, fun C ψ J hpass => ?_⟩
  · -- the passes exist: outside the size bound the rule falls back to the exact bounds
    obtain ⟨B', hB'⟩ : ∃ B' : (N.G.Dart → ℤ) → N.toRot.dual.Vertex → N.toRot.dual.Vertex → ℤ,
        ∀ X, B' X = if 18 * n * N.capM (Net.natG X) + 1 ≤ (n + 2) ^ K then
          R.runB e A U out (C₀ * (logN n + 1) ^ c₀ * (8 * D + 6) * 12) Q x y v cor X
          else fun u w => 9 * R.plane.least X u w := ⟨_, fun _ => rfl⟩
    have hB'ok : ∀ X : N.G.Dart → ℤ, (∀ d, 0 ≤ X d) → ∀ u ∈ R.portals, ∀ w ∈ R.portals,
        36 * R.plane.least X u w ≤ 5 * B' X u w ∧ B' X u w ≤ 9 * R.plane.least X u w := by
      intro X hX u hu w hw
      rw [hB']
      split_ifs with h
      · exact hBw X hX h u hu w hw
      · have := R.plane.least_nonneg X u w
        constructor <;> linarith
    obtain ⟨C, ψ, J, hp⟩ := R.plane.exists_passes R.portals (R.portals_nonempty hL1) R.hRP (R.gamma_join hL1)
      hZ hZσ hcap τ B' hB'ok
    have hn := R.plane.passes_nonneg R.portals (R.portals_nonempty hL1) R.hRP (R.gamma_join hL1) hcap hp
      (fun i _ hCi => hB'ok (C i) hCi)
    have heq : ∀ i, i < τ → B' (C i) =
        R.runB e A U out (C₀ * (logN n + 1) ^ c₀ * (8 * D + 6) * 12) Q x y v cor (C i) := fun i hi => by
      rw [hB', if_pos (hsz hp i hi.le (hn i hi.le))]
    exact ⟨C, ψ, J, hp.zero, hp.step, fun i hi => heq i hi ▸ hp.sys i hi, fun i hi => heq i hi ▸ hp.max i hi⟩
  · exact R.plane.exact_passes R.portals (R.portals_nonempty hL1) R.hRP (R.gamma_join hL1) hZ hZσ hcap hpass
      (fun i hi hCi => hBw (C i) hCi (hsz hpass i hi.le hCi)) hfeas hZc hσ hM hΛ hτ

/-! ### An instance -/

/-- The dart `0 → 1` of the triangle, on the path. -/
def tri01 : triNet.G.Dart := ⟨(0, 1), by decide⟩

/-- The dart `0 → 2` of the triangle, a dart of `Γ`. -/
def tri02 : triNet.G.Dart := ⟨(0, 2), by decide⟩

/-- The triangle has two faces: two darts have the same face exactly if they are on the same side. -/
theorem tri_tail_iff (a b : triNet.G.Dart) :
    triNet.toRot.dual.tail a = triNet.toRot.dual.tail b ↔ triSide a = triSide b := by
  constructor
  · intro h
    have hinv : ∀ x, triSide (triNet.toRot.dual.rot x) = triSide x := by decide
    obtain ⟨n, hn⟩ := FourColor.fconnect_iff_iterate.1 ((triNet.toRot.dual.tail_eq_iff _ _).1 h)
    have hq : ∀ (n : ℕ) (x : triNet.G.Dart), triSide ((⇑triNet.toRot.dual.rot)^[n] x) = triSide x := by
      intro n
      induction n with
      | zero => intro x; rfl
      | succ n ih => intro x; rw [Function.iterate_succ_apply, ih, hinv]
    rw [← hn]
    exact (hq n a).symm
  · intro h
    have key : ∀ x y : triNet.G.Dart, triSide x = triSide y →
        ∃ n : Fin 3, (⇑triNet.toRot.dual.rot)^[(n : ℕ)] x = y := by decide
    obtain ⟨n, hn⟩ := key a b h
    exact (triNet.toRot.dual.tail_eq_iff _ _).2 (FourColor.fconnect_iff_iterate.2 ⟨n, hn⟩)

theorem tri_a_side : ∀ k : Fin 2, triSide (triPath.a k) = false ∧ triSide (triPath.a k).symm = true := by decide

theorem tri_symm_side : ∀ d : triNet.G.Dart, triSide d.symm = !triSide d := by decide

/-- The darts along the path are on one side, the darts against it on the other. -/
theorem tri_sig_side (d : triNet.G.Dart) :
    (triSide d = true → triPath.sig d ≠ -1) ∧ (triSide d = false → triPath.sig d ≠ 1) := by
  constructor
  · intro hs h
    obtain ⟨k, hk, rfl | rfl⟩ := triPath.sig_ne_zero (by rw [h]; norm_num)
    · exact Bool.noConfusion (hs.symm.trans (tri_a_side ⟨k, hk⟩).1)
    · rw [triPath.sig_a_symm hk] at h
      norm_num at h
  · intro hs h
    obtain ⟨k, hk, rfl | rfl⟩ := triPath.sig_ne_zero (by rw [h]; norm_num)
    · rw [triPath.sig_a hk] at h
      norm_num at h
    · exact Bool.noConfusion (hs.symm.trans (tri_a_side ⟨k, hk⟩).2)

/-- The edge `0, 2` is not on the path: its darts are darts of `Γ`. -/
theorem tri02_sig : triPath.sig tri02 = 0 ∧ triPath.sig tri02.symm = 0 := by
  have hne : ∀ k : Fin 2, tri02 ≠ triPath.a k ∧ tri02 ≠ (triPath.a k).symm := by decide
  have h : triPath.sig tri02 = 0 := by
    by_contra h
    obtain ⟨k, hk, h' | h'⟩ := triPath.sig_ne_zero h
    · exact (hne ⟨k, hk⟩).1 h'
    · exact (hne ⟨k, hk⟩).2 h'
  exact ⟨h, by rw [triPath.sig_symm, h, neg_zero]⟩

/-- With capacity `3` on every dart, the least cost in `Γ` between the two faces of the triangle is `3`. -/
theorem tri_least {a b : triNet.G.Dart} (h : triSide a ≠ triSide b) :
    triPath.plane.least (fun _ => 3) (triNet.toRot.dual.tail a) (triNet.toRot.dual.tail b) = 3 := by
  have hC : ∀ e, triPath.plane.σ e = 0 → (0 : ℤ) ≤ (fun _ : triNet.G.Dart => (3 : ℤ)) e := fun _ _ => by norm_num
  obtain ⟨x, hx0, hxa⟩ : ∃ x : triNet.G.Dart, triPath.sig x = 0 ∧ triSide x = triSide a := by
    cases triSide a
    · exact ⟨tri02, tri02_sig.1, by decide⟩
    · exact ⟨tri02.symm, tri02_sig.2, by decide⟩
  have hxb : triSide x.symm = triSide b := by
    rw [tri_symm_side, hxa]
    revert h
    cases triSide a <;> cases triSide b <;> simp
  have hQ : triPath.plane.GChain (triNet.toRot.dual.tail a) (triNet.toRot.dual.tail b) [x] :=
    ⟨(triPath.plane.chain_cons x [] _ _).2 ⟨(tri_tail_iff x a).2 hxa,
      (triPath.plane.chain_nil _ _).2 ((tri_tail_iff x.symm b).2 hxb)⟩,
      fun e he => by rw [List.mem_singleton.1 he]; exact hx0⟩
  obtain ⟨⟨Q, hQ', hs⟩, hle⟩ := triPath.plane.least_spec hC hQ
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hle
  have hne : Q ≠ [] := fun hq => by
    rw [hq] at hQ'
    exact h ((tri_tail_iff _ _).1 (hQ'.1.2.2.2 rfl))
  obtain ⟨q, Q', rfl⟩ := List.exists_cons_of_ne_nil hne
  have h4 : (0 : ℤ) ≤ (Q'.map fun _ : triNet.G.Dart => (3 : ℤ)).sum := sum_nonneg_of fun _ _ => by norm_num
  simp only [List.map_cons, List.sum_cons] at hs
  omega

/-- With capacity `3` on every dart of the triangle, a flow of value `6` has potentials. -/
theorem tri_feas : triPath.plane.Feas (fun _ => 3) 6 := by
  classical
  refine ⟨fun f => if f = triNet.toRot.dual.tail tri01 then 3 else 0, fun e => ?_⟩
  have h1 : triNet.toRot.dual.tail e = triNet.toRot.dual.tail tri01 ↔ triSide e = true :=
    (tri_tail_iff e tri01).trans (by rw [show triSide tri01 = true by decide])
  have h2 : triNet.toRot.dual.tail e.symm = triNet.toRot.dual.tail tri01 ↔ triSide e = false :=
    (tri_tail_iff e.symm tri01).trans (by
      rw [tri_symm_side, show triSide tri01 = true by decide]
      cases triSide e <;> simp)
  have hs := tri_sig_side e
  show (if triNet.toRot.dual.tail e.symm = triNet.toRot.dual.tail tri01 then (3 : ℤ) else 0) -
    (if triNet.toRot.dual.tail e = triNet.toRot.dual.tail tri01 then 3 else 0) ≤ 3 - triPath.sig e * 6
  cases hside : triSide e
  · rw [if_pos (h2.2 hside), if_neg fun h => by
      have := h1.1 h
      rw [hside] at this
      exact Bool.noConfusion this]
    rcases triPath.sig_cases e with h | h | h
    · rw [h]; norm_num
    · exact absurd h (hs.2 hside)
    · rw [h]; norm_num
  · rw [if_pos (h1.2 hside), if_neg fun h => by
      have := h2.1 h
      rw [hside] at this
      exact Bool.noConfusion this]
    rcases triPath.sig_cases e with h | h | h
    · rw [h]; norm_num
    · rw [h]; norm_num
    · exact absurd h (hs.1 hside)

/-- The two darts out of vertex `0` form a closed chain with `σ`-sum `1` and capacity `6`. -/
theorem tri_cut :
    triPath.plane.Chain [tri01, tri02] (triNet.toRot.dual.tail tri01) (triNet.toRot.dual.tail tri01) ∧
      ([tri01, tri02].map triPath.plane.σ).sum = 1 ∧ ([tri01, tri02].map fun _ => (3 : ℤ)).sum = 6 := by
  refine ⟨(triPath.plane.chain_cons _ _ _ _).2 ⟨rfl, (triPath.plane.chain_cons _ _ _ _).2
    ⟨(tri_tail_iff tri02 tri01.symm).2 (by decide),
      (triPath.plane.chain_nil _ _).2 ((tri_tail_iff tri02.symm tri01).2 (by decide))⟩⟩, ?_, by norm_num⟩
  show triPath.sig tri01 + (triPath.sig tri02 + 0) = 1
  rw [tri02_sig.1, show tri01 = (triPath.a 0).symm by decide, triPath.sig_a_symm (by decide)]
  norm_num

/-- **The hypotheses of `exists_passes` and `exact_passes` hold together, with positive least costs.** On the
triangle with the path `0, 1, 2` and capacity `3` on every dart, the edge `0, 2` of `Γ` carries positive capacity.
With the bounds `9 d`, two passes exist, the conclusion `Exact` holds for the flow value `6`, the quotient
`⌈β_2 / 81⌉` is `6`, the bound between the two portal faces in the first pass is `27`, and no flow has value
`7`. -/
theorem triPath_passes :
    ∃ (C : ℕ → triNet.G.Dart → ℤ) (ψ : ℕ → triNet.toRot.dual.Vertex → ℤ) (J : ℕ → ℤ),
      triPath.plane.Passes triPath.portals (triPath.portals_nonempty (by decide)) 2 (fun _ => 3)
        (fun X u v => 9 * triPath.plane.least X u v) C ψ J ∧
      triPath.plane.Exact (fun _ => 3) 6 1 (9 ^ 2) (betaS J 2)
        (phiS (fillS triPath.portals (triPath.portals_nonempty (by decide)) ψ
          fun i => triPath.plane.least (C i)) 2) ∧
      (betaS J 2 + 9 ^ 2 - 1) / 9 ^ 2 = 6 ∧
      triNet.toRot.dual.tail (triPath.a 0) ∈ triPath.portals ∧
      triNet.toRot.dual.tail (triPath.a 0).symm ∈ triPath.portals ∧
      9 * triPath.plane.least (C 0) (triNet.toRot.dual.tail (triPath.a 0))
        (triNet.toRot.dual.tail (triPath.a 0).symm) = 27 ∧
      ¬ triPath.plane.Feas (fun _ => 3) 7 := by
  have hL : 1 ≤ triPath.L := by decide
  have hc : ∀ d : triNet.G.Dart, (0 : ℤ) ≤ (fun _ => (3 : ℤ)) d := fun _ => by norm_num
  have hB : ∀ X : triNet.G.Dart → ℤ, (∀ d, 0 ≤ X d) → ∀ u ∈ triPath.portals, ∀ v ∈ triPath.portals,
      36 * triPath.plane.least X u v ≤ 5 * (9 * triPath.plane.least X u v) ∧
        9 * triPath.plane.least X u v ≤ 9 * triPath.plane.least X u v := fun X _ u _ v _ => by
    have := triPath.plane.least_nonneg X u v
    constructor <;> linarith
  have hσ : ∀ d, triPath.plane.σ d ≤ 1 := fun d => by
    show triPath.sig d ≤ 1
    rcases triPath.sig_cases d with h | h | h <;> rw [h] <;> norm_num
  obtain ⟨C, ψ, J, hp⟩ := triPath.plane.exists_passes triPath.portals (triPath.portals_nonempty hL) triPath.hRP
    (triPath.gamma_join hL) tri_cut.1 tri_cut.2.1 hc 2 (fun X u v => 9 * triPath.plane.least X u v) hB
  have hex := triPath.plane.exact_passes triPath.portals (triPath.portals_nonempty hL) triPath.hRP
    (triPath.gamma_join hL) tri_cut.1 tri_cut.2.1 hc hp (fun i _ hCi => hB (C i) hCi) tri_feas tri_cut.2.2 hσ
    (M := 1) (Λ := 6) le_rfl le_rfl (by norm_num)
  have hex' := hex
  unfold Plane.Exact at hex'
  refine ⟨C, ψ, J, hp, hex, hex'.1.1, triPath.mem_portals.2 ⟨0, hL, Or.inl rfl⟩,
    triPath.mem_portals.2 ⟨0, hL, Or.inr rfl⟩, ?_, fun h => ?_⟩
  · rw [hp.zero, tri_least (by decide)]
    norm_num
  · have := hex'.2.2 7 h
    rw [hex'.1.1] at this
    norm_num at this

/-- **The hypotheses of `exactFlow_of_boxes` on the network, the capacities and the cut hold together.** On the
triangle with the path `0, 1, 2`, capacity `3` on every dart, `n = 45`, `D = 2`, `K = 4`, `τ = 2`, `M = 1` and
`λ = Λ = 6`: the network is planar, connected, without isolated nodes and of diameter at most `2`, a flow of value
`6` has potentials, the two darts out of vertex `0` form a closed chain with `σ`-sum `1` and capacity `6`, the
size condition holds, and a choice of portal corners exists. -/
theorem triPath_wire (e : Fin 3 × Fin 3 × Kind ≃ Fin 45) :
    triNet.toRot.Planar ∧ triNet.toRot.Connected ∧ (∀ v, ∃ u, triNet.G.Adj v u) ∧ triNet.DiamLE 2 ∧
      1 ≤ triPath.L ∧ triPath.L ≤ 2 ∧ triPath.plane.Feas (fun _ => 3) 6 ∧
      triPath.plane.Chain [tri01, tri02] (triNet.toRot.dual.tail tri01) (triNet.toRot.dual.tail tri01) ∧
      ([tri01, tri02].map triPath.plane.σ).sum = 1 ∧ ([tri01, tri02].map fun _ => (3 : ℤ)).sum = 6 ∧
      ((1 : ℕ) : ℤ) * (6 + 1) ≤ 5 ^ 2 ∧
      18 * 45 * (1 + 9 ^ 2 * ∑ _d : triNet.G.Dart, (3 : ℤ).toNat) + 1 ≤ (45 + 2) ^ 4 ∧
      ∃ cor : triNet.toRot.dual.Vertex → triNet.G.Dart,
        ∀ f ∈ triPath.portals, triPath.Corner (cor f) ∧ triNet.toRot.dual.tail (cor f) = f := by
  obtain ⟨p1, p2, p3, p4, p5, p6, -⟩ := triPath_portal e
  have h2 : Fintype.card triNet.G.Dart ≤ Fintype.card (Fin 3 × Fin 3) :=
    Fintype.card_le_of_injective _ SimpleGraph.Dart.toProd_injective
  simp only [Fintype.card_prod, Fintype.card_fin] at h2
  have h3 : ∑ _d : triNet.G.Dart, (3 : ℤ).toNat = 3 * Fintype.card triNet.G.Dart := by
    simp [Finset.sum_const, Finset.card_univ, mul_comm]
  refine ⟨p1, p2, p3, p4, p5, p6, tri_feas, tri_cut.1, tri_cut.2.1, tri_cut.2.2, by norm_num, ?_,
    triPath.exists_cor⟩
  rw [h3]
  norm_num
  omega

end SsspFlow.Congest
