import SsspFlow.ExactPass

/-!
# The offsets of the exact pass

A solution `ψ` of the portal system can be shifted by a constant: the system, the value and the flow of the
filled potentials do not change, and the filled potentials shift by the same constant. Shifting by the least
value of `ψ` on the portal faces gives offsets between `0` and `9 d_X(p₀, ·)`, where `p₀` is a portal face of
least `ψ`, so the bound on the offsets in `exactPass_of_bound` follows from its size condition.

* `Plane.sys_shift`, `fill_shift`, `flow_shift`: the shift of a solution, of its filled potentials and of their
  flow.
* `Plane.exists_norm`: a portal face `p₀` of least `ψ`, with `0 ≤ ψ - ψ(p₀) ≤ 9 d_X(p₀, ·)` on the portal faces.
* `Plane.Passes.shift`, `Plane.Passes.normalize`: the passes with shifted potentials are passes with the same
  capacities and values, and the potentials of every pass can be taken between `0` and `9 d(p₀, ·)`.
* `exactPass_of_sys`: `exactPass_of_bound` for a solution of the portal system, with no bound on `ψ` assumed.
* `triPath_offsets`: on the triangle the hypotheses hold together, and the normalized filled potential of a face
  is `15`.
-/

set_option autoImplicit false

open scoped ENNReal

namespace SsspFlow.FlowScaling

variable {Dart F : Type*} (G : Plane Dart F)

/-- A solution of the portal system minus a constant is a solution with the same value. -/
theorem Plane.sys_shift {P : Finset F} {X : Dart → ℤ} {b : F → F → ℤ} {J : ℤ} {ψ : F → ℤ}
    (h : G.Sys P X b J ψ) (k : ℤ) : G.Sys P X b J fun x => ψ x - k :=
  ⟨fun u hu v hv => by
    have := h.1 u hu v hv
    show (ψ v - k) - (ψ u - k) ≤ b u v
    linarith, fun e he => by
    have := h.2 e he
    show (ψ (G.lft e) - k) - (ψ (G.rgt e) - k) ≤ 9 * X e - G.σ e * J
    linarith⟩

/-- The filled potentials of `ψ - k` are those of `ψ` minus `k`. -/
theorem fill_shift (P : Finset F) (hP : P.Nonempty) (ψ : F → ℤ) (D : F → F → ℤ) (k : ℤ) (x : F) :
    fill P hP (fun p => ψ p - k) D x = fill P hP ψ D x - k := by
  unfold fill
  apply le_antisymm
  · obtain ⟨p, hp, hpe⟩ := Finset.exists_mem_eq_inf' hP fun p => ψ p + D p x
    rw [hpe]
    refine (Finset.inf'_le _ hp).trans ?_
    show ψ p - k + D p x ≤ ψ p + D p x - k
    linarith
  · refine Finset.le_inf' _ _ fun p hp => ?_
    have : P.inf' hP (fun p => ψ p + D p x) ≤ ψ p + D p x := Finset.inf'_le _ hp
    show _ ≤ ψ p - k + D p x
    linarith

/-- The flow of potentials does not change under a constant shift. -/
theorem flow_shift (ϕ : F → ℤ) (k J : ℤ) (e : Dart) : flow G (fun x => ϕ x - k) J e = flow G ϕ J e := by
  unfold flow
  ring

/-- **The normalization.** A solution of the portal system with bounds at most `9 d` has a portal face `p₀` of
least value, and `ψ - ψ(p₀)` lies between `0` and `9 d(p₀, ·)` on the portal faces. -/
theorem Plane.exists_norm {P : Finset F} (hP : P.Nonempty) {X : Dart → ℤ} {b : F → F → ℤ} {J : ℤ} {ψ : F → ℤ}
    (hψ : G.Sys P X b J ψ) (hb : ∀ u ∈ P, ∀ v ∈ P, b u v ≤ 9 * G.least X u v) :
    ∃ p₀ ∈ P, (∀ v ∈ P, ψ p₀ ≤ ψ v) ∧ ∀ v ∈ P, 0 ≤ ψ v - ψ p₀ ∧ ψ v - ψ p₀ ≤ 9 * G.least X p₀ v := by
  obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image P ψ hP
  refine ⟨p₀, hp₀, hmin, fun v hv => ⟨by linarith [hmin v hv], ?_⟩⟩
  exact G.sys_offset_le (G.sys_shift hψ (ψ p₀)) hb hp₀ (sub_self _) hv

variable (P : Finset F) (hP : P.Nonempty)

/-- The passes with every potential shifted by a constant are passes with the same capacities and values. -/
theorem Plane.Passes.shift {τ : ℕ} {c : Dart → ℤ} {B : (Dart → ℤ) → F → F → ℤ} {C : ℕ → Dart → ℤ}
    {ψ : ℕ → F → ℤ} {J : ℕ → ℤ} (h : G.Passes P hP τ c B C ψ J) (k : ℕ → ℤ) :
    G.Passes P hP τ c B C (fun i x => ψ i x - k i) J where
  zero := h.zero
  step i hi e := by
    rw [h.step i hi e]
    have e1 : fillS P hP (fun i x => ψ i x - k i) (fun i => G.least (C i)) i =
        fun x => fillS P hP ψ (fun i => G.least (C i)) i x - k i :=
      funext fun x => fill_shift P hP (ψ i) _ (k i) x
    rw [e1, flow_shift]
  sys i hi := G.sys_shift (h.sys i hi) (k i)
  max := h.max

/-- **The potentials of the passes can be normalized.** If the bounds of the first `τ` passes are at most `9 d`,
there are passes with the same capacities and values whose potentials differ from the given ones by a constant in
every pass, with the same flows of the filled potentials, and in every pass `i < τ` the potentials vanish at a
portal face `p₀` and lie between `0` and `9 d(p₀, ·)` on the portal faces. -/
theorem Plane.Passes.normalize {τ : ℕ} {c : Dart → ℤ} {B : (Dart → ℤ) → F → F → ℤ} {C : ℕ → Dart → ℤ}
    {ψ : ℕ → F → ℤ} {J : ℕ → ℤ} (h : G.Passes P hP τ c B C ψ J)
    (hB : ∀ i, i < τ → ∀ u ∈ P, ∀ v ∈ P, B (C i) u v ≤ 9 * G.least (C i) u v) :
    ∃ (ψ' : ℕ → F → ℤ) (k : ℕ → ℤ), (∀ i x, ψ' i x = ψ i x - k i) ∧ G.Passes P hP τ c B C ψ' J ∧
      (∀ i e, flow G (fillS P hP ψ' (fun i => G.least (C i)) i) (J i) e =
        flow G (fillS P hP ψ (fun i => G.least (C i)) i) (J i) e) ∧
      ∀ i, i < τ → ∃ p₀ ∈ P, ψ' i p₀ = 0 ∧ ∀ v ∈ P, 0 ≤ ψ' i v ∧ ψ' i v ≤ 9 * G.least (C i) p₀ v := by
  choose p₀ hp₀ hmin using fun i => Finset.exists_min_image P (ψ i) hP
  refine ⟨fun i x => ψ i x - ψ i (p₀ i), fun i => ψ i (p₀ i), fun _ _ => rfl, h.shift G P hP _, fun i e => ?_,
    fun i hi => ⟨p₀ i, hp₀ i, sub_self _, fun v hv => ⟨?_, ?_⟩⟩⟩
  · have e1 : fillS P hP (fun i x => ψ i x - ψ i (p₀ i)) (fun i => G.least (C i)) i =
        fun x => fillS P hP ψ (fun i => G.least (C i)) i x - ψ i (p₀ i) :=
      funext fun x => fill_shift P hP (ψ i) _ (ψ i (p₀ i)) x
    rw [e1, flow_shift]
  · show 0 ≤ ψ i v - ψ i (p₀ i)
    linarith [hmin i v hv]
  · exact G.sys_offset_le (G.sys_shift (h.sys i hi) (ψ i (p₀ i))) (hB i hi) (hp₀ i) (sub_self _) hv

end SsspFlow.FlowScaling

namespace SsspFlow.Congest

open XNode Kind FourColor FlowScaling
open Cslib.Congest Cslib.Congest.Algorithm

/-- **The exact pass for a solution of the portal system.** From the Exact SSSP Theorem: one algorithm, fixed
before the network, with messages of `C (log n)^c` bits, such that for every connected planar network `N`
without isolated nodes and of diameter at most `D` whose dual network has `n` nodes, every simple path `R` with
at least one edge, nonnegative capacities `X` with `1 + Σ 9 X ≤ (n + 2)^K`, one portal corner in every portal
face, and every solution `ψ` of the portal system of `X` with any value `J` and bounds `b ≤ 9 d_X`, the
following holds. There is a portal face `p₀` of least `ψ`, and after `C (log n)^c (5 D + 6)` rounds on the dual
network with the lengths of `9 X` and the offsets `ψ - ψ(p₀)`, the corner of every dart holds the filled
potential of `ψ` at its face minus `ψ(p₀)`, which is nonnegative. -/
theorem exactPass_of_sys (hE : ExactSsspBound) (K : ℕ) :
    ∃ C c : ℕ, ∀ n D : ℕ, 1 ≤ D →
      ∃ (σ : Type) (A : Algorithm (Fin n) (OracleIn (Fin n)) σ (C * logN n ^ c))
        (out : Fin n → σ → ℕ∞ × Option (Fin n)),
        ∀ {V : Type} [Fintype V] [DecidableEq V] (N : Net V) (e : V × V × Kind ≃ Fin n) (R : N.RPath),
          N.toRot.Planar → N.toRot.Connected → (∀ v, ∃ u, N.G.Adj v u) → N.DiamLE D → ∀ hL : 1 ≤ R.L,
          ∀ (X : N.G.Dart → ℤ) (ψ : N.toRot.dual.Vertex → ℤ) (b : N.toRot.dual.Vertex → N.toRot.dual.Vertex → ℤ)
            (J : ℤ) (cor : N.toRot.dual.Vertex → N.G.Dart),
            (∀ d, 0 ≤ X d) → N.capM (Net.natG fun d => 9 * X d) ≤ (n + 2) ^ K →
            (∀ f ∈ R.portals, R.Corner (cor f) ∧ N.toRot.dual.tail (cor f) = f) →
            R.plane.Sys R.portals X b J ψ →
            (∀ u ∈ R.portals, ∀ v ∈ R.portals, b u v ≤ 9 * R.plane.least X u v) →
            ∃ p₀ ∈ R.portals, (∀ p ∈ R.portals, ψ p₀ ≤ ψ p) ∧
              ∀ y : N.G.Dart,
                (((out (idx N e corner y) (A.run (dualNet N e).G
                  ((dualNet N e).oracleIn (R.exactLen e X) (R.exactOff e hL cor fun p => ψ p - ψ p₀))
                  (C * logN n ^ c * (5 * D + 6)) (idx N e corner y))).1 : ℕ∞) : ℝ≥0∞) =
                  (((fill R.portals (R.portals_nonempty hL) ψ (fun u v => 9 * R.plane.least X u v)
                    (N.toRot.dual.tail y) - ψ p₀).toNat : ℕ) : ℝ≥0∞) ∧
                0 ≤ fill R.portals (R.portals_nonempty hL) ψ (fun u v => 9 * R.plane.least X u v)
                    (N.toRot.dual.tail y) - ψ p₀ := by
  obtain ⟨C, c, h⟩ := exactPass_of_bound hE K
  refine ⟨C, c, fun n D hD => ?_⟩
  obtain ⟨σ, A, out, hA⟩ := h n D hD
  refine ⟨σ, A, out, ?_⟩
  intro V _ _ N e R hpl hcon hiso hdiam hL X ψ b J cor hX hsize hcor hψ hb
  obtain ⟨p₀, hp₀, hmin, hnorm⟩ := R.plane.exists_norm (R.portals_nonempty hL) hψ hb
  refine ⟨p₀, hp₀, hmin, fun y => ?_⟩
  have h9 : ∀ d, 0 ≤ 9 * X d := fun d => by linarith [hX d]
  have hbound : ∀ p ∈ R.portals, 0 ≤ ψ p - ψ p₀ ∧ ψ p - ψ p₀ ≤ (((n + 2) ^ K : ℕ) : ℤ) := by
    intro p hp
    refine ⟨(hnorm p hp).1, (hnorm p hp).2.trans ?_⟩
    have h1 := (R.least_bounds hL (Net.natG fun d => 9 * X d) hp₀ hp).2
    rw [Net.costZ_natG h9, R.plane.least_mul (fun d _ => hX d) (by norm_num)] at h1
    have h2 : ((N.capM (Net.natG fun d => 9 * X d) : ℕ) : ℤ) ≤ (((n + 2) ^ K : ℕ) : ℤ) := by
      exact_mod_cast hsize
    linarith
  have h1 := hA N e R hpl hcon hiso hdiam hL X (fun p => ψ p - ψ p₀) cor hX hsize hcor hbound y
  have h2 := (R.fill_dsrcTop hL hcon hX e hcor (ψ := fun p => ψ p - ψ p₀) (fun p hp => (hbound p hp).1) y).2
  rw [fill_shift] at h1 h2
  exact ⟨h1, h2⟩

open Classical in
/-- **The hypotheses of `exactPass_of_sys` hold together, and the normalization has content.** On the triangle
with the path `0, 1, 2`, capacity `3` on every dart and `n = 45`, `K = 4`: the size condition holds, the
potentials `5` on the face of the dart `0 → 1` and `20` on the other face solve the portal system with the bounds
`9 d` and the value `10`, their least value on the portal faces is `5`, and the filled potential of the other
face minus `5` is `15`. -/
theorem triPath_offsets :
    (∀ _d : triNet.G.Dart, (0 : ℤ) ≤ 3) ∧
      triNet.capM (Net.natG fun _ : triNet.G.Dart => 9 * 3) ≤ (45 + 2) ^ 4 ∧
      triPath.plane.Sys triPath.portals (fun _ => 3) (fun u v => 9 * triPath.plane.least (fun _ => 3) u v) 10
        (fun p => if p = triNet.toRot.dual.tail tri01 then 5 else 20) ∧
      triNet.toRot.dual.tail tri01 ∈ triPath.portals ∧
      (∀ p ∈ triPath.portals, (5 : ℤ) ≤ if p = triNet.toRot.dual.tail tri01 then 5 else 20) ∧
      fill triPath.portals (triPath.portals_nonempty (by decide))
        (fun p => if p = triNet.toRot.dual.tail tri01 then 5 else 20)
        (fun u v => 9 * triPath.plane.least (fun _ => 3) u v) (triNet.toRot.dual.tail tri02) - 5 = 15 := by
  have hL : 1 ≤ triPath.L := by decide
  have hne : triNet.toRot.dual.tail tri02 ≠ triNet.toRot.dual.tail tri01 := fun h =>
    absurd ((tri_tail_iff _ _).1 h) (by decide)
  have h01 : triNet.toRot.dual.tail tri01 ∈ triPath.portals :=
    triPath.mem_portals.2 ⟨0, hL, Or.inr ((tri_tail_iff _ _).2 (by decide))⟩
  have h02 : triNet.toRot.dual.tail tri02 ∈ triPath.portals :=
    triPath.mem_portals.2 ⟨0, hL, Or.inl ((tri_tail_iff _ _).2 (by decide))⟩
  have hd := triPath.distOK hL (C := fun _ => 3) fun _ _ => by norm_num
  have hl : ∀ a b : triNet.G.Dart, triNet.toRot.dual.tail a ≠ triNet.toRot.dual.tail b →
      triPath.plane.least (fun _ => 3) (triNet.toRot.dual.tail a) (triNet.toRot.dual.tail b) = 3 := fun a b h =>
    tri_least fun hs => h ((tri_tail_iff _ _).2 hs)
  refine ⟨fun _ => by norm_num, triPath_exactPass.2.1, ⟨fun u hu v hv => ?_, fun e he => ?_⟩, h01,
    fun p _ => by split_ifs <;> norm_num, ?_⟩
  · have h0 := triPath.plane.least_nonneg (fun _ => 3) u v
    obtain ⟨a, rfl⟩ := triNet.toRot.dual.exists_tail_eq u
    obtain ⟨b, rfl⟩ := triNet.toRot.dual.exists_tail_eq v
    beta_reduce
    by_cases hab : triNet.toRot.dual.tail a = triNet.toRot.dual.tail b
    · rw [hab] at h0 ⊢
      simp only [sub_self]
      linarith
    · rw [hl a b hab]
      split_ifs <;> norm_num
  · have hs : triPath.plane.σ e ≤ 1 := by
      show triPath.sig e ≤ 1
      rcases triPath.sig_cases e with h | h | h <;> rw [h] <;> norm_num
    show (if triPath.plane.lft e = triNet.toRot.dual.tail tri01 then (5 : ℤ) else 20) -
      (if triPath.plane.rgt e = triNet.toRot.dual.tail tri01 then 5 else 20) ≤ 9 * 3 - triPath.plane.σ e * 10
    split_ifs <;> linarith
  · have e2 : fill triPath.portals (triPath.portals_nonempty (by decide))
        (fun p => if p = triNet.toRot.dual.tail tri01 then 5 else 20)
        (fun u v => 9 * triPath.plane.least (fun _ => 3) u v) (triNet.toRot.dual.tail tri02) = 20 := by
      apply le_antisymm
      · refine (Finset.inf'_le _ h02).trans ?_
        beta_reduce
        rw [if_neg hne, hd.zero _ h02]
        norm_num
      · refine Finset.le_inf' _ _ fun p hp => ?_
        have h0 := triPath.plane.least_nonneg (fun _ => 3) p (triNet.toRot.dual.tail tri02)
        beta_reduce
        by_cases h : p = triNet.toRot.dual.tail tri01
        · subst h
          rw [if_pos rfl, hl _ _ (Ne.symm hne)]
          norm_num
        · rw [if_neg h]
          linarith
    rw [e2]
    norm_num

end SsspFlow.Congest
