import SsspFlow.PortalWire

/-!
# The exact pass

Let `R` be a simple path of a connected plane network `N` with `L ≥ 1` edges and `X` nonnegative capacities. The
filled potentials of a pass are `ϕ(x) = min over portal faces p of ψ(p) + 9 d_X(p, x)`.

* `Plane.least_mul`: the least costs in `Γ` of `k X` are `k` times those of `X`, for `k ≥ 0`.
* `Plane.sys_offset_le`: a solution of the portal system that vanishes at a portal face `p₀` is at most
  `9 d_X(p₀, ·)` on the portal faces.
* `Net.RPath.exactLen`, `Net.RPath.exactOff`: the lengths of the dual network for the costs `9 X`, with
  `M = 1 + Σ 9 X` on the pairs of the path and on the missing arcs, and the offsets `ψ` at one chosen corner of
  every portal face.
* `Net.RPath.fill_dsrcTop`: for nonnegative `ψ`, the distance from the virtual source to a corner of a face `x`
  is `ϕ(x)`.
* `exactPass_of_bound`: from the Exact SSSP Theorem, one algorithm on the dual network after whose run of
  `C (log n)^c (5 D + 6)` rounds every corner holds `ϕ` of its face.
* `triPath_exactPass`: on the triangle with capacity `3` on every dart the hypotheses hold together, and the
  filled potential of a face is `32`.
-/

set_option autoImplicit false

open scoped ENNReal

namespace SsspFlow.FlowScaling

variable {Dart F : Type*} (G : Plane Dart F)

theorem sum_map_mul (Q : List Dart) (k : ℤ) (C : Dart → ℤ) :
    (Q.map fun e => k * C e).sum = k * (Q.map C).sum := by
  induction Q with
  | nil => simp
  | cons e Q ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- **The factor of the exact pass.** For costs that are nonnegative on `Γ` and `k ≥ 0`, the least costs of
`k C` are `k` times the least costs of `C`. -/
theorem Plane.least_mul {C : Dart → ℤ} (hC : ∀ e, G.σ e = 0 → 0 ≤ C e) {k : ℤ} (hk : 0 ≤ k) (u x : F) :
    G.least (fun e => k * C e) u x = k * G.least C u x := by
  classical
  have hkC : ∀ e, G.σ e = 0 → 0 ≤ k * C e := fun e he => mul_nonneg hk (hC e he)
  by_cases h : ∃ Q, G.GChain u x Q
  · obtain ⟨Q, hQ⟩ := h
    obtain ⟨⟨Q₁, hQ₁, hs₁⟩, -⟩ := G.least_spec hC hQ
    obtain ⟨⟨Q₂, hQ₂, hs₂⟩, -⟩ := G.least_spec hkC hQ
    have h1 := (G.least_spec hkC hQ₁).2
    have h2 := (G.least_spec hC hQ₂).2
    rw [sum_map_mul, hs₁] at h1
    rw [sum_map_mul] at hs₂
    have h3 := mul_le_mul_of_nonneg_left h2 hk
    linarith
  · have h0 : ∀ C' : Dart → ℤ, G.least C' u x = 0 := fun C' =>
      dif_neg (by rintro ⟨n, Q, hQ, -⟩; exact h ⟨Q, hQ⟩)
    rw [h0, h0, mul_zero]

/-- A solution of the portal system that vanishes at a portal face `p₀` is at most `9 d(p₀, ·)` on the portal
faces, if the bounds are at most `9 d`. -/
theorem Plane.sys_offset_le {P : Finset F} {X : Dart → ℤ} {b : F → F → ℤ} {J : ℤ} {ψ : F → ℤ}
    (hψ : G.Sys P X b J ψ) (hb : ∀ u ∈ P, ∀ v ∈ P, b u v ≤ 9 * G.least X u v) {p₀ : F} (hp₀ : p₀ ∈ P)
    (h0 : ψ p₀ = 0) {v : F} (hv : v ∈ P) : ψ v ≤ 9 * G.least X p₀ v := by
  have h1 := hψ.1 p₀ hp₀ v hv
  have h2 := hb p₀ hp₀ v hv
  linarith

end SsspFlow.FlowScaling

namespace SsspFlow.Congest

open XNode Kind FourColor FlowScaling
open Cslib.Congest Cslib.Congest.Algorithm

namespace Net

variable {V : Type} [Fintype V] [DecidableEq V] {N : Net V} {W : Type} [Fintype W] [DecidableEq W]

/-- The lengths of the exact pass: those of the dual network for the costs `9 X`, with `M = 1 + Σ 9 X` on the
pairs of the path and on the missing arcs. -/
noncomputable def RPath.exactLen (R : N.RPath) (e : V × V × Kind ≃ W) (X : N.G.Dart → ℤ) (a b : W) : ℕ∞ :=
  (capLen (dualLen e (R.heavy (natG fun d => 9 * X d))) (N.capM (natG fun d => 9 * X d)) a b : ℕ)

/-- The offsets of the exact pass: `ψ(p)` at the chosen corner of every portal face `p`, and `⊤` at all other
nodes. -/
noncomputable def RPath.exactOff (R : N.RPath) (e : V × V × Kind ≃ W) (hL : 1 ≤ R.L)
    (cor : N.toRot.dual.Vertex → N.G.Dart) (ψ : N.toRot.dual.Vertex → ℤ) (a : W) : ℕ∞ :=
  R.portals.inf' (R.portals_nonempty hL) fun p => if a = idx N e corner (cor p) then ((ψ p).toNat : ℕ∞) else ⊤

/-- **The exact pass computes the filled potentials.** For nonnegative capacities `X` on a connected network,
one portal corner in every portal face and potentials `ψ ≥ 0` on the portal faces, the distance from the virtual
source to the corner of any dart `y`, in the dual network with the lengths of `9 X` and the offsets `ψ`, is the
filled potential `min over p of ψ(p) + 9 d_X(p, x)` of the face `x` of `y`, which is nonnegative. -/
theorem RPath.fill_dsrcTop (R : N.RPath) (hL : 1 ≤ R.L) (hcon : N.toRot.Connected) {X : N.G.Dart → ℤ}
    (hX : ∀ d, 0 ≤ X d) (e : V × V × Kind ≃ W) {cor : N.toRot.dual.Vertex → N.G.Dart}
    (hcor : ∀ f ∈ R.portals, R.Corner (cor f) ∧ N.toRot.dual.tail (cor f) = f) {ψ : N.toRot.dual.Vertex → ℤ}
    (hψ : ∀ p ∈ R.portals, 0 ≤ ψ p) (y : N.G.Dart) :
    (dualNet N e).dsrcTop (R.exactLen e X) (R.exactOff e hL cor ψ) (idx N e corner y) =
        (((fill R.portals (R.portals_nonempty hL) ψ (fun u v => 9 * R.plane.least X u v)
          (N.toRot.dual.tail y)).toNat : ℕ) : ℝ≥0∞) ∧
      0 ≤ fill R.portals (R.portals_nonempty hL) ψ (fun u v => 9 * R.plane.least X u v) (N.toRot.dual.tail y) := by
  have hlen : lenTop (R.exactLen e X) =
      lenOf (capLen (dualLen e (R.heavy (natG fun d => 9 * X d))) (N.capM (natG fun d => 9 * X d))) := by
    funext a b
    simp [lenTop, lenOf, RPath.exactLen]
  have hdist : ∀ p ∈ R.portals, ∃ d : ℕ, 9 * R.plane.least X p (N.toRot.dual.tail y) = d ∧
      dist (dualNet N e).G.Adj (lenTop (R.exactLen e X)) Set.univ (idx N e corner (cor p)) (idx N e corner y) =
        (d : ℝ≥0∞) := by
    intro p hp
    obtain ⟨d, h1, -, h3⟩ := R.dist_pass hL hcon (C := fun d => 9 * X d) (fun d => by linarith [hX d]) e
      (x₀ := cor p) (by rw [(hcor p hp).2]; exact hp) y
    rw [R.plane.least_mul (fun d _ => hX d) (by norm_num), (hcor p hp).2] at h1
    exact ⟨d, h1, by rw [hlen]; exact h3⟩
  obtain ⟨m, hm⟩ : ∃ m, m = fill R.portals (R.portals_nonempty hL) ψ (fun u v => 9 * R.plane.least X u v)
    (N.toRot.dual.tail y) := ⟨_, rfl⟩
  rw [← hm]
  obtain ⟨p₀, hp₀, hmp⟩ := Finset.exists_mem_eq_inf' (R.portals_nonempty hL)
    fun p => ψ p + 9 * R.plane.least X p (N.toRot.dual.tail y)
  have hmp' : m = ψ p₀ + 9 * R.plane.least X p₀ (N.toRot.dual.tail y) := hm.trans hmp
  have hmle : ∀ p ∈ R.portals, m ≤ ψ p + 9 * R.plane.least X p (N.toRot.dual.tail y) := fun p hp => by
    rw [hm]
    exact Finset.inf'_le (fun p => ψ p + 9 * R.plane.least X p (N.toRot.dual.tail y)) hp
  have hm0 : 0 ≤ m := by
    have := hψ p₀ hp₀
    have := R.plane.least_nonneg X p₀ (N.toRot.dual.tail y)
    linarith
  refine ⟨?_, hm0⟩
  unfold Net.dsrcTop dsrc
  apply le_antisymm
  · refine (iInf_le _ (idx N e corner (cor p₀))).trans ?_
    obtain ⟨d, hd, hdd⟩ := hdist p₀ hp₀
    rw [hdd]
    have h1 : R.exactOff e hL cor ψ (idx N e corner (cor p₀)) ≤ ((ψ p₀).toNat : ℕ∞) := by
      refine (Finset.inf'_le _ hp₀).trans ?_
      rw [if_pos rfl]
    have h2 : offTop (R.exactOff e hL cor ψ) (idx N e corner (cor p₀)) ≤ (((ψ p₀).toNat : ℕ) : ℝ≥0∞) := by
      rw [← ENat.toENNReal_coe]
      exact ENat.toENNReal_le.2 h1
    have h3 : m.toNat = (ψ p₀).toNat + d := by
      have := hψ p₀ hp₀
      omega
    rw [h3]
    push_cast
    exact add_le_add h2 le_rfl
  · refine le_iInf fun a => ?_
    obtain ⟨p, hp, hφ⟩ := Finset.exists_mem_eq_inf' (R.portals_nonempty hL)
      fun p => if a = idx N e corner (cor p) then ((ψ p).toNat : ℕ∞) else ⊤
    have hφ' : offTop (R.exactOff e hL cor ψ) a =
        ((if a = idx N e corner (cor p) then ((ψ p).toNat : ℕ∞) else ⊤ : ℕ∞) : ℝ≥0∞) := congrArg _ hφ
    rw [hφ']
    by_cases ha : a = idx N e corner (cor p)
    · obtain ⟨d, hd, hdd⟩ := hdist p hp
      rw [if_pos ha, ha, hdd, ENat.toENNReal_coe]
      have h3 : m.toNat ≤ (ψ p).toNat + d := by
        have := hψ p hp
        have := hmle p hp
        omega
      exact_mod_cast h3
    · rw [if_neg ha, ENat.toENNReal_top, top_add]
      exact le_top

end Net

/-- **The exact pass in `Õ(D)` rounds.** From the Exact SSSP Theorem: one algorithm, fixed before the network,
with messages of `C (log n)^c` bits, such that for every connected planar network `N` of diameter at most `D`
whose dual network has `n` nodes, every simple path `R` with at least one edge, nonnegative capacities `X` with
`1 + Σ 9 X ≤ (n + 2)^K`, one portal corner in every portal face and potentials `ψ` on the portal faces with
values in `[0, (n + 2)^K]`, the following holds. After `C (log n)^c (5 D + 6)` rounds on the dual network with
the lengths of `9 X` and the offsets `ψ`, the corner of every dart holds the filled potential of its face. -/
theorem exactPass_of_bound (hE : ExactSsspBound) (K : ℕ) :
    ∃ C c : ℕ, ∀ n D : ℕ, 1 ≤ D →
      ∃ (σ : Type) (A : Algorithm (Fin n) (OracleIn (Fin n)) σ (C * logN n ^ c))
        (out : Fin n → σ → ℕ∞ × Option (Fin n)),
        ∀ {V : Type} [Fintype V] [DecidableEq V] (N : Net V) (e : V × V × Kind ≃ Fin n) (R : N.RPath),
          N.toRot.Planar → N.toRot.Connected → (∀ v, ∃ u, N.G.Adj v u) → N.DiamLE D → ∀ hL : 1 ≤ R.L,
          ∀ (X : N.G.Dart → ℤ) (ψ : N.toRot.dual.Vertex → ℤ) (cor : N.toRot.dual.Vertex → N.G.Dart),
            (∀ d, 0 ≤ X d) → N.capM (Net.natG fun d => 9 * X d) ≤ (n + 2) ^ K →
            (∀ f ∈ R.portals, R.Corner (cor f) ∧ N.toRot.dual.tail (cor f) = f) →
            (∀ p ∈ R.portals, 0 ≤ ψ p ∧ ψ p ≤ (((n + 2) ^ K : ℕ) : ℤ)) →
            ∀ y : N.G.Dart,
              (((out (idx N e corner y) (A.run (dualNet N e).G
                ((dualNet N e).oracleIn (R.exactLen e X) (R.exactOff e hL cor ψ))
                (C * logN n ^ c * (5 * D + 6)) (idx N e corner y))).1 : ℕ∞) : ℝ≥0∞) =
                (((fill R.portals (R.portals_nonempty hL) ψ (fun u v => 9 * R.plane.least X u v)
                  (N.toRot.dual.tail y)).toNat : ℕ) : ℝ≥0∞) := by
  obtain ⟨C, c, h⟩ := hE K
  refine ⟨C, c, fun n D _ => ?_⟩
  obtain ⟨σ, A, out, hA⟩ := h n (5 * D + 6) (by omega)
  refine ⟨σ, A, out, ?_⟩
  intro V _ _ N e R hpl hcon hiso hdiam hL X ψ cor hX hsize hcor hψ y
  have hval : OracleValid (dualNet N e) 0 ((n + 2) ^ K) (R.exactLen e X) (R.exactOff e hL cor ψ) := by
    refine ⟨fun u v _ => Or.inr ⟨by simp, ?_⟩, fun v => ?_⟩
    · have h1 := capLen_dual_le e (R.heavy (Net.natG fun d => 9 * X d)) (N.capM (Net.natG fun d => 9 * X d))
        (R.heavy_le (Net.natG_off _)) u v
      unfold Net.RPath.exactLen
      exact_mod_cast h1.trans hsize
    · obtain ⟨p, hp, hφ⟩ := Finset.exists_mem_eq_inf' (R.portals_nonempty hL)
        fun p => if v = idx N e corner (cor p) then ((ψ p).toNat : ℕ∞) else ⊤
      have hφ' : R.exactOff e hL cor ψ v =
          if v = idx N e corner (cor p) then ((ψ p).toNat : ℕ∞) else ⊤ := hφ
      rw [hφ']
      by_cases hv : v = idx N e corner (cor p)
      · rw [if_pos hv]
        have h2 : (ψ p).toNat ≤ (n + 2) ^ K := by
          have := (hψ p hp).2
          omega
        exact Or.inr (by exact_mod_cast h2)
      · rw [if_neg hv]
        exact Or.inl rfl
  have hspec := hA (dualNet N e) (R.exactLen e X) (R.exactOff e hL cor ψ) (dualNet_planar hpl hiso hdiam hcon)
    (dualNet_diam hdiam) hval
  rw [hspec.dist_eq (idx N e corner y)]
  exact (R.fill_dsrcTop hL hcon hX e hcor (fun p hp => (hψ p hp).1) y).1

open Classical in
/-- **The hypotheses of `fill_dsrcTop` and `exactPass_of_bound` hold together, and the filled potentials have
content.** On the triangle with the path `0, 1, 2`, capacity `3` on every dart and `n = 45`, `K = 4`: the size
condition holds, the potentials `5` on the face of the dart `0 → 1` and `40` on the other face lie in
`[0, 47^4]`, the least cost of `9 X` between the two faces is `27`, and the filled potential of the other face is
`32 = 5 + 9 · 3`. -/
theorem triPath_exactPass :
    (∀ d : triNet.G.Dart, (0 : ℤ) ≤ 3) ∧
      triNet.capM (Net.natG fun _ : triNet.G.Dart => 9 * 3) ≤ (45 + 2) ^ 4 ∧
      (∀ p ∈ triPath.portals, (0 : ℤ) ≤ (if p = triNet.toRot.dual.tail tri01 then 5 else 40) ∧
        (if p = triNet.toRot.dual.tail tri01 then 5 else 40 : ℤ) ≤ (((45 + 2) ^ 4 : ℕ) : ℤ)) ∧
      triPath.plane.least (fun _ => 9 * 3) (triNet.toRot.dual.tail tri01) (triNet.toRot.dual.tail tri02) = 27 ∧
      fill triPath.portals (triPath.portals_nonempty (by decide))
        (fun p => if p = triNet.toRot.dual.tail tri01 then 5 else 40)
        (fun u v => 9 * triPath.plane.least (fun _ => 3) u v) (triNet.toRot.dual.tail tri02) = 32 := by
  classical
  have hL : 1 ≤ triPath.L := by decide
  have hl : triPath.plane.least (fun _ => 3) (triNet.toRot.dual.tail tri01) (triNet.toRot.dual.tail tri02) = 3 :=
    tri_least (by decide)
  have hne : triNet.toRot.dual.tail tri02 ≠ triNet.toRot.dual.tail tri01 := fun h =>
    absurd ((tri_tail_iff _ _).1 h) (by decide)
  have h01 : triNet.toRot.dual.tail tri01 ∈ triPath.portals :=
    triPath.mem_portals.2 ⟨0, hL, Or.inr ((tri_tail_iff _ _).2 (by decide))⟩
  refine ⟨fun _ => by norm_num, ?_, fun p _ => ?_, ?_, ?_⟩
  · have h1 := Net.capM_natG (N := triNet) (C := fun _ => 9 * 3) fun _ => by norm_num
    have h2 : Fintype.card triNet.G.Dart ≤ Fintype.card (Fin 3 × Fin 3) :=
      Fintype.card_le_of_injective _ SimpleGraph.Dart.toProd_injective
    simp only [Fintype.card_prod, Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1 h2
    have h3 : ((triNet.capM (Net.natG fun _ : triNet.G.Dart => 9 * 3) : ℕ) : ℤ) ≤ ((45 + 2) ^ 4 : ℕ) := by
      rw [h1]
      push_cast
      have : (Fintype.card triNet.G.Dart : ℤ) ≤ 9 := by exact_mod_cast h2
      linarith
    exact_mod_cast h3
  · split_ifs <;> norm_num
  · have := triPath.plane.least_mul (C := fun _ => 3) (fun _ _ => by norm_num) (k := 9) (by norm_num)
      (triNet.toRot.dual.tail tri01) (triNet.toRot.dual.tail tri02)
    rw [this, hl]
    norm_num
  · apply le_antisymm
    · refine (Finset.inf'_le _ h01).trans ?_
      beta_reduce
      rw [if_pos rfl, hl]
      norm_num
    · refine Finset.le_inf' _ _ fun p hp => ?_
      have h0 := triPath.plane.least_nonneg (fun _ => 3) p (triNet.toRot.dual.tail tri02)
      beta_reduce
      by_cases h : p = triNet.toRot.dual.tail tri01
      · subst h
        rw [if_pos rfl, hl]
        norm_num
      · rw [if_neg h]
        linarith

end SsspFlow.Congest
