import SsspFlow.PortalRound

/-!
# The chain of passes on the dual map of a path

Let `R` be a simple path of a connected plane network `N` with `L ≥ 1` edges, `Γ` the darts of the dual map with
`σ = 0`, and `P` the portal faces.

* `Net.RPath.gamma_all`: `Γ` joins every portal face to every face.
* `Net.RPath.dist_of_chain`, `Net.RPath.dist_face`: with `M = 1 + Σ g`, the distance in the dual network from a
  corner of a portal face to a corner of any face is the least cost in `Γ`, and is below `M`.
* `Net.natG`, `Net.costZ_natG`, `Net.RPath.dist_pass`: nonnegative integer capacities are natural costs that
  vanish off the arcs, so the same holds for the capacities of a pass.
* `Net.RPath.exact_chain`: `Plane.exact_chain` on the dual map, with the least costs in `Γ` between the portal
  faces. The portal bounds, the solutions of the portal systems, the largest solvable values and the cut stay
  hypotheses.
* `Net.RPath.exact_chain_content`, `triPath_exact`: an instance on every path, in which all hypotheses of
  `Plane.distOK_passes` and `exact_chain` hold together, with value `27` in the first pass and flow value `3`.
-/

set_option autoImplicit false

open scoped ENNReal

namespace SsspFlow.Congest

open XNode Kind FourColor FlowScaling

namespace Net

variable {V : Type} [Fintype V] [DecidableEq V] {N : Net V}

/-! ### `Γ` joins the portal faces to all faces -/

/-- Along a walk of the dual map, the end is joined in `Γ` to a portal face if the start is: after the last dart
with `σ ≠ 0` the walk stays in `Γ`, and that dart ends at a portal face. -/
theorem RPath.gamma_reach (R : N.RPath) : ∀ (Q : List N.G.Dart) (u f : N.toRot.dual.Vertex),
    N.toRot.dual.IsWalk u Q f → (∃ p ∈ R.portals, ∃ Q', R.plane.GChain p u Q') →
    ∃ p ∈ R.portals, ∃ Q', R.plane.GChain p f Q'
  | [], u, f, h, hp => by
    obtain rfl : u = f := h
    exact hp
  | x :: Q, u, f, h, ⟨p, hp, Q', hQ'⟩ => by
    obtain ⟨h1, h2⟩ := h
    by_cases hx : R.sig x = 0
    · exact RPath.gamma_reach R Q _ f h2 ⟨p, hp, Q' ++ [x],
        R.gchain_trans hQ' ((R.gchain_iff _ _ _).2 ⟨⟨h1, rfl⟩, by simpa using hx⟩)⟩
    · exact RPath.gamma_reach R Q _ f h2 ⟨_, (R.hRP x hx).2, [], (R.gchain_iff _ _ _).2 ⟨rfl, by simp⟩⟩

/-- **`Γ` joins every portal face to every face** of a connected network. -/
theorem RPath.gamma_all (R : N.RPath) (hL : 1 ≤ R.L) (hcon : N.toRot.Connected) :
    ∀ u ∈ R.portals, ∀ f, ∃ Q, R.plane.GChain u f Q := by
  intro u hu f
  obtain ⟨Q, hQ⟩ := ((RotSystem.connected_iff _).1 ((RotSystem.connected_dual _).2 hcon)).2 u f
  obtain ⟨p, hp, Q', hQ'⟩ := R.gamma_reach Q u f hQ ⟨u, hu, [], (R.gchain_iff _ _ _).2 ⟨rfl, by simp⟩⟩
  obtain ⟨Q₁, hQ₁⟩ := R.gamma_join hL u hu p hp
  exact ⟨_, R.gchain_trans hQ₁ hQ'⟩

/-! ### Distances from a portal corner to all corners -/

/-- The least cost between two faces joined in `Γ` is nonnegative and at most the sum of all costs. -/
theorem RPath.least_bounds_of_chain (R : N.RPath) (g : V → V → ℕ) {u v : N.toRot.dual.Vertex}
    (h : ∃ Q, R.plane.GChain u v Q) :
    0 ≤ R.plane.least (N.costZ g) u v ∧ R.plane.least (N.costZ g) u v < N.capM g := by
  classical
  have hC : ∀ e, R.plane.σ e = 0 → 0 ≤ N.costZ g e := fun _ _ => Int.natCast_nonneg _
  obtain ⟨Q₀, hQ₀⟩ := h
  rw [R.gchain_iff] at hQ₀
  obtain ⟨Q, hQ, hnd, hsub⟩ := exists_nodup_walk Q₀ hQ₀.1
  have hQ' : R.plane.GChain u v Q := (R.gchain_iff _ _ _).2 ⟨hQ, fun e he => hQ₀.2 e (hsub he)⟩
  obtain ⟨⟨Q', hQ'', hs⟩, hle⟩ := R.plane.least_spec hC hQ'
  refine ⟨hs ▸ R.plane.cost_nonneg hC hQ'', ?_⟩
  have h1 : (Q.map (N.costZ g)).sum ≤ ∑ x : N.G.Dart, N.costZ g x := by
    rw [← List.sum_toFinset _ hnd]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Int.natCast_nonneg _
  have h2 : ((N.capM g : ℕ) : ℤ) = 1 + ∑ x : N.G.Dart, N.costZ g x := by
    unfold capM costZ
    push_cast
    rfl
  linarith

/-- **Lemma D3 for any two faces joined in `Γ`.** Let `M = 1 + Σ g`, and let the lengths of the dual network be
those of the costs `g` with `M` on the pairs of the path and on all pairs without an arc. Then the distance between
the corners of two darts whose faces are joined in `Γ` is the least cost of a chain of `Γ` between the two faces,
and is less than `M`. -/
theorem RPath.dist_of_chain (R : N.RPath) (g : V → V → ℕ) {W : Type} [Fintype W] [DecidableEq W]
    (e : V × V × Kind ≃ W) {x₀ y : N.G.Dart}
    (hQ : ∃ Q, R.plane.GChain (N.toRot.dual.tail x₀) (N.toRot.dual.tail y) Q) :
    ∃ d : ℕ, R.plane.least (N.costZ g) (N.toRot.dual.tail x₀) (N.toRot.dual.tail y) = d ∧ d < N.capM g ∧
      dist (dualNet N e).G.Adj (lenOf (capLen (dualLen e (R.heavy g)) (N.capM g))) Set.univ
        (idx N e corner x₀) (idx N e corner y) = (d : ℝ≥0∞) := by
  have hC : ∀ e, R.plane.σ e = 0 → 0 ≤ N.costZ g e := fun _ _ => Int.natCast_nonneg _
  obtain ⟨h0, hlt⟩ := R.least_bounds_of_chain g hQ
  obtain ⟨d, hd⟩ : ∃ d : ℕ, R.plane.least (N.costZ g) (N.toRot.dual.tail x₀) (N.toRot.dual.tail y) = d :=
    ⟨_, (Int.toNat_of_nonneg h0).symm⟩
  rw [hd] at hlt
  have hlt' : d < N.capM g := by exact_mod_cast hlt
  obtain ⟨Q₀, hQ₀⟩ := hQ
  obtain ⟨⟨Q, hQ, hs⟩, -⟩ := R.plane.least_spec hC hQ₀
  rw [hd] at hs
  have hsum : ∀ q : List N.G.Dart, (∀ x ∈ q, R.sig x = 0) →
      (((q.map fun x => R.heavy g x.fst x.snd).sum : ℕ) : ℤ) = (q.map (N.costZ g)).sum := by
    intro q
    induction q with
    | nil => intro _; simp
    | cons x q ih =>
      intro h
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      rw [ih fun z hz => h z (List.mem_cons_of_mem _ hz), R.heavy_of_sig_zero g (h x List.mem_cons_self)]
      rfl
  have hI : (⨅ (q : List N.G.Dart) (_ : N.toRot.dual.IsWalk (N.toRot.dual.tail x₀) q (N.toRot.dual.tail y)),
      (((q.map fun x => R.heavy g x.fst x.snd).sum : ℕ) : ℝ≥0∞)) = (d : ℝ≥0∞) := by
    apply le_antisymm
    · refine (iInf₂_le Q ((R.gchain_iff _ _ _).1 hQ).1).trans ?_
      have h1 := hsum Q ((R.gchain_iff _ _ _).1 hQ).2
      rw [hs] at h1
      have h2 : (Q.map fun x => R.heavy g x.fst x.snd).sum = d := by exact_mod_cast h1
      rw [h2]
    · refine le_iInf₂ fun q hq => ?_
      by_cases hall : ∀ x ∈ q, R.sig x = 0
      · have h1 := (R.plane.least_spec hC ((R.gchain_iff _ _ _).2 ⟨hq, hall⟩)).2
        rw [← hsum q hall, hd] at h1
        exact_mod_cast h1
      · push Not at hall
        obtain ⟨x, hxq, hx0⟩ := hall
        have h1 : N.capM g ≤ (q.map fun x => R.heavy g x.fst x.snd).sum := by
          rw [← R.heavy_of_sig_ne g hx0]
          exact List.single_le_sum (fun _ _ => Nat.zero_le _) _
            (List.mem_map.2 ⟨x, hxq, rfl⟩)
        exact_mod_cast (hlt'.le.trans h1)
  have hdc := dist_corner (e := e) (R.heavy g) x₀ y
  rw [dsrcTop_single, hI] at hdc
  refine ⟨d, hd, hlt', ?_⟩
  rw [dist_cap _ _ _ _ (by rw [hdc]; exact_mod_cast hlt'), hdc]

/-- **The distances of the exact pass.** In a connected network, the distance in the dual network from a corner of
a portal face to a corner of any face is the least cost of a chain of `Γ` between the two faces, and is less than
`M = 1 + Σ g`. -/
theorem RPath.dist_face (R : N.RPath) (hL : 1 ≤ R.L) (hcon : N.toRot.Connected) (g : V → V → ℕ) {W : Type}
    [Fintype W] [DecidableEq W] (e : V × V × Kind ≃ W) {x₀ : N.G.Dart} (hx : N.toRot.dual.tail x₀ ∈ R.portals)
    (y : N.G.Dart) :
    ∃ d : ℕ, R.plane.least (N.costZ g) (N.toRot.dual.tail x₀) (N.toRot.dual.tail y) = d ∧ d < N.capM g ∧
      dist (dualNet N e).G.Adj (lenOf (capLen (dualLen e (R.heavy g)) (N.capM g))) Set.univ
        (idx N e corner x₀) (idx N e corner y) = (d : ℝ≥0∞) :=
  R.dist_of_chain g e (R.gamma_all hL hcon _ hx _)

/-! ### Integer capacities as natural costs -/

/-- Integer capacities on the darts as natural costs on the pairs of vertices, `0` off the arcs. -/
def natG (C : N.G.Dart → ℤ) (u w : V) : ℕ := if h : N.G.Adj u w then (C ⟨(u, w), h⟩).toNat else 0

theorem natG_off (C : N.G.Dart → ℤ) (u w : V) (h : ¬ N.G.Adj u w) : natG C u w = 0 := dif_neg h

/-- Nonnegative integer capacities are the costs of their natural form. -/
theorem costZ_natG {C : N.G.Dart → ℤ} (hC : ∀ e, 0 ≤ C e) : N.costZ (natG C) = C := by
  funext x
  unfold costZ natG
  rw [dif_pos x.adj]
  exact Int.toNat_of_nonneg (hC x)

/-- **The distances of the exact pass, for the capacities of a pass.** For nonnegative integer capacities `C` on
a connected network, the distance in the dual network with the costs of `C` from a corner of a portal face to a
corner of any face is `least C`, and is less than `M = 1 + Σ C`. -/
theorem RPath.dist_pass (R : N.RPath) (hL : 1 ≤ R.L) (hcon : N.toRot.Connected) {C : N.G.Dart → ℤ}
    (hC : ∀ e, 0 ≤ C e) {W : Type} [Fintype W] [DecidableEq W] (e : V × V × Kind ≃ W) {x₀ : N.G.Dart}
    (hx : N.toRot.dual.tail x₀ ∈ R.portals) (y : N.G.Dart) :
    ∃ d : ℕ, R.plane.least C (N.toRot.dual.tail x₀) (N.toRot.dual.tail y) = d ∧ d < N.capM (natG C) ∧
      dist (dualNet N e).G.Adj (lenOf (capLen (dualLen e (R.heavy (natG C))) (N.capM (natG C)))) Set.univ
        (idx N e corner x₀) (idx N e corner y) = (d : ℝ≥0∞) := by
  have h := R.dist_face hL hcon (natG C) e hx y
  rwa [costZ_natG hC] at h

/-! ### The chain of passes -/

theorem RPath.sig_cases (R : N.RPath) (x : N.G.Dart) : R.sig x = 0 ∨ R.sig x = 1 ∨ R.sig x = -1 := by
  by_cases h : R.sig x = 0
  · exact Or.inl h
  · obtain ⟨k, hk, rfl | rfl⟩ := R.sig_ne_zero h
    · exact Or.inr (Or.inr (R.sig_a hk))
    · exact Or.inr (Or.inl (R.sig_a_symm hk))

/-- **From portal bounds to an exact maximum flow, on the dual map of a path.** `Plane.exact_chain` with the
portal faces of the path and the least costs in `Γ`: if the bounds `b i` satisfy (B) for the least costs of the
capacities `C i`, `ψ i` solves the portal system with the largest solvable value `J i`, and a closed chain `Z`
with `σ`-sum `1` has capacity `λ`, the value of a flow below `c`, then after `τ` passes with `M (Λ + 1) ≤ 5^τ`
the quotient `⌈β_τ / 9^τ⌉` is `λ`, the reduced lengths are nonnegative, the floors of their distances are
potentials of a flow of value `λ` below `c`, and no flow below `c` has a larger value. -/
theorem RPath.exact_chain (R : N.RPath) (hL : 1 ≤ R.L) {c : N.G.Dart → ℤ} (hc : ∀ e, 0 ≤ c e) {lam : ℤ}
    (hfeas : R.plane.Feas c lam) {Z : List N.G.Dart} {z : N.toRot.dual.Vertex} (hZ : R.plane.Chain Z z z)
    (hZσ : (Z.map R.plane.σ).sum = 1) (hZc : (Z.map c).sum = lam) {C : ℕ → N.G.Dart → ℤ}
    {b : ℕ → N.toRot.dual.Vertex → N.toRot.dual.Vertex → ℤ} {ψ : ℕ → N.toRot.dual.Vertex → ℤ} {J : ℕ → ℤ}
    (hC0 : C 0 = c)
    (hCs : ∀ i e, C (i + 1) e = 9 * C i e -
      flow R.plane (fillS R.portals (R.portals_nonempty hL) ψ (fun i => R.plane.least (C i)) i) (J i) e)
    (hb : ∀ i, ∀ u ∈ R.portals, ∀ v ∈ R.portals,
      36 * R.plane.least (C i) u v ≤ 5 * b i u v ∧ b i u v ≤ 9 * R.plane.least (C i) u v)
    (hψ : ∀ i, R.plane.Sys R.portals (C i) (b i) (J i) (ψ i))
    (hJ : ∀ i J', (∃ ψ', R.plane.Sys R.portals (C i) (b i) J' ψ') → J' ≤ J i)
    {τ M : ℕ} {Λ : ℤ} (hM : 1 ≤ M) (hΛ : lam ≤ Λ) (hτ : (M : ℤ) * (Λ + 1) ≤ 5 ^ τ) (f₀ : N.toRot.dual.Vertex)
    (dr : N.toRot.dual.Vertex → ℤ) :
    let S : ℤ := 9 ^ τ
    let β := betaS J τ
    let Φ := phiS (fillS R.portals (R.portals_nonempty hL) ψ fun i => R.plane.least (C i)) τ
    let lo := (β + S - 1) / S
    (lo = lam ∧ ∀ e, 0 ≤ R.plane.red S lo β c Φ e) ∧
      ((∀ e, dr (R.plane.lft e) ≤ dr (R.plane.rgt e) + R.plane.red S lo β c Φ e) →
        (∀ x, ∃ Q, R.plane.Chain Q f₀ x ∧ Q.length < M ∧ (Q.map (R.plane.red S lo β c Φ)).sum = dr x) →
        ∀ e, flow R.plane (fun x => (dr x - Φ f₀ + Φ x) / S) lo e ≤ c e) ∧
      ∀ y, R.plane.Feas c y → y ≤ lo :=
  R.plane.exact_chain R.portals (R.portals_nonempty hL) R.hRP hc hfeas hZ hZσ hZc hC0 hCs
    (fun i => (R.plane.distOK_passes R.portals (R.portals_nonempty hL) R.hRP hc hC0 hCs (R.gamma_join hL)
      (fun i u hu v hv => (hb i u hu v hv).2) hψ i).2)
    hb hψ hJ
    (fun e => by
      show R.sig e ≤ 1
      rcases R.sig_cases e with h | h | h <;> rw [h] <;> norm_num)
    hM hΛ hτ f₀ dr

open Classical in
/-- **The hypotheses of `distOK_passes` and `exact_chain` hold together on every path, with a nonzero value.**
Take capacity `3` on the darts along the path and `0` on all others, zero bounds and potentials, and the values
`J_0 = 27`, `J_i = 0` for `i ≥ 1`. Then the capacities `C_i = 9^i c - σ β_i` satisfy the recursion of the passes,
the bounds satisfy (B), the potentials solve the portal systems with the largest solvable values, a closed chain
with `σ`-sum `1` has capacity `3`, and a flow of value `3` has potentials. The capacities of all passes are
nonnegative with least costs that satisfy `DistOK`, and the quotient `⌈β_1 / 9⌉` is `3`. -/
theorem RPath.exact_chain_content (R : N.RPath) (hL : 1 ≤ R.L) :
    ∃ (c : N.G.Dart → ℤ) (Z : List N.G.Dart) (z : N.toRot.dual.Vertex) (C : ℕ → N.G.Dart → ℤ)
      (b : ℕ → N.toRot.dual.Vertex → N.toRot.dual.Vertex → ℤ) (ψ : ℕ → N.toRot.dual.Vertex → ℤ) (J : ℕ → ℤ),
      (∀ e, 0 ≤ c e) ∧ R.plane.Feas c 3 ∧ R.plane.Chain Z z z ∧ (Z.map R.plane.σ).sum = 1 ∧
      (Z.map c).sum = 3 ∧ C 0 = c ∧
      (∀ i e, C (i + 1) e = 9 * C i e -
        flow R.plane (fillS R.portals (R.portals_nonempty hL) ψ (fun i => R.plane.least (C i)) i) (J i) e) ∧
      (∀ i, ∀ u ∈ R.portals, ∀ v ∈ R.portals,
        36 * R.plane.least (C i) u v ≤ 5 * b i u v ∧ b i u v ≤ 9 * R.plane.least (C i) u v) ∧
      (∀ i, R.plane.Sys R.portals (C i) (b i) (J i) (ψ i)) ∧
      (∀ i J', (∃ ψ', R.plane.Sys R.portals (C i) (b i) J' ψ') → J' ≤ J i) ∧
      J 0 = 27 ∧ (∃ e, R.plane.σ e ≠ 0 ∧ C 1 e = 27) ∧
      (∀ i, (∀ e, 0 ≤ C i e) ∧ R.plane.DistOK (C i) R.portals (R.plane.least (C i))) ∧
      (betaS J 1 + 9 ^ 1 - 1) / 9 ^ 1 = 3 := by
  obtain ⟨c, hcd⟩ : ∃ c : N.G.Dart → ℤ, c = fun e => if R.sig e = 1 then 3 else 0 := ⟨_, rfl⟩
  obtain ⟨J, hJd⟩ : ∃ J : ℕ → ℤ, J = fun i => if i = 0 then 27 else 0 := ⟨_, rfl⟩
  obtain ⟨C, hCd⟩ : ∃ C : ℕ → N.G.Dart → ℤ, C = fun i e => 9 ^ i * c e - R.sig e * betaS J i := ⟨_, rfl⟩
  have hβ : ∀ i, betaS J (i + 1) = 3 * 9 ^ (i + 1) := by
    intro i
    induction i with
    | zero => simp [betaS, hJd]
    | succ i ih =>
      rw [betaS, ih, hJd]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
      ring
  have hβ0 : betaS J 0 = 0 := rfl
  have hc1 : ∀ e, R.sig e = 1 → c e = 3 := fun e h => by rw [hcd]; exact if_pos h
  have hc0 : ∀ e, R.sig e ≠ 1 → c e = 0 := fun e h => by rw [hcd]; exact if_neg h
  have hc : ∀ e, 0 ≤ c e := fun e => by
    by_cases h : R.sig e = 1
    · rw [hc1 e h]; norm_num
    · rw [hc0 e h]
  -- the capacities of the passes, by the sign of the dart
  have hCz : ∀ i e, R.sig e = 0 → C i e = 0 := fun i e h => by
    rw [hCd]
    simp only
    rw [hc0 e (by rw [h]; norm_num), h]
    ring
  have hCp0 : ∀ e, R.sig e = 1 → C 0 e = 3 := fun e h => by
    rw [hCd]
    simp only
    rw [hc1 e h, hβ0]
    ring
  have hCps : ∀ i e, R.sig e = 1 → C (i + 1) e = 0 := fun i e h => by
    rw [hCd]
    simp only
    rw [hc1 e h, hβ, h]
    ring
  have hCm : ∀ i e, R.sig e = -1 → C i e = betaS J i := fun i e h => by
    rw [hCd]
    simp only
    rw [hc0 e (by rw [h]; norm_num), h]
    ring
  have hβn : ∀ i, 0 ≤ betaS J i := fun i => by
    cases i with
    | zero => exact le_rfl
    | succ i => rw [hβ]; positivity
  have hCn : ∀ i e, 0 ≤ C i e := fun i e => by
    rcases R.sig_cases e with h | h | h
    · rw [hCz i e h]
    · cases i with
      | zero => rw [hCp0 e h]; norm_num
      | succ i => rw [hCps i e h]
    · rw [hCm i e h]; exact hβn i
  -- all least costs vanish, since the capacities vanish on `Γ`
  have hleast : ∀ i u x, R.plane.least (C i) u x = 0 := by
    intro i u x
    unfold Plane.least
    split_ifs with h
    · obtain ⟨Q, hQ, hs⟩ := Nat.find_spec h
      have h0 : (Q.map (C i)).sum = 0 := List.sum_eq_zero fun y hy => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
        exact hCz i e (hQ.2 e he)
      rw [h0] at hs
      exact_mod_cast hs.symm
    · rfl
  have hfill : ∀ i x, fillS R.portals (R.portals_nonempty hL) (fun _ _ => (0 : ℤ))
      (fun i => R.plane.least (C i)) i x = 0 := by
    intro i x
    unfold fillS fill
    simp [hleast]
  have hJn : ∀ i, 0 ≤ J i := fun i => by
    rw [hJd]
    simp only
    split_ifs <;> norm_num
  have hJ0 : J 0 = 27 := by rw [hJd]; rfl
  have hJs : ∀ i, J (i + 1) = 0 := fun i => by rw [hJd]; simp
  -- the dart along the first edge of the path, and a chain of `Γ` back around it
  obtain ⟨x, hxd⟩ : ∃ x, x = (R.a 0).symm := ⟨_, rfl⟩
  have hx1 : R.sig x = 1 := by rw [hxd]; exact R.sig_a_symm hL
  have hxP := R.hRP x (by show R.sig x ≠ 0; rw [hx1]; norm_num)
  obtain ⟨Q, hQ⟩ := R.gamma_join hL _ hxP.2 _ hxP.1
  have hQσ : (Q.map R.plane.σ).sum = 0 := List.sum_eq_zero fun y hy => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    exact hQ.2 e he
  have hQc : (Q.map c).sum = 0 := List.sum_eq_zero fun y hy => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    exact hc0 e (by rw [show R.sig e = 0 from hQ.2 e he]; norm_num)
  have hC0 : C 0 = c := by
    rw [hCd]
    funext e
    simp [hβ0]
  have hCs : ∀ i e, C (i + 1) e = 9 * C i e -
      flow R.plane (fillS R.portals (R.portals_nonempty hL) (fun _ _ => (0 : ℤ))
        (fun i => R.plane.least (C i)) i) (J i) e := by
    intro i e
    unfold flow
    rw [hfill, hfill]
    show C (i + 1) e = 9 * C i e - (0 - 0 + R.sig e * J i)
    rw [hCd]
    simp only [betaS, pow_succ]
    ring
  have hb : ∀ i, ∀ u ∈ R.portals, ∀ v ∈ R.portals,
      36 * R.plane.least (C i) u v ≤ 5 * (0 : ℤ) ∧ (0 : ℤ) ≤ 9 * R.plane.least (C i) u v := fun i u _ v _ => by
    rw [hleast]
    norm_num
  have hψ : ∀ i, R.plane.Sys R.portals (C i) (fun _ _ => 0) (J i) fun _ => 0 := by
    intro i
    refine ⟨fun _ _ _ _ => by simp, fun e he => ?_⟩
    show (0 : ℤ) - 0 ≤ 9 * C i e - R.sig e * J i
    rcases R.sig_cases e with h | h | h
    · exact absurd h he
    · cases i with
      | zero => rw [hCp0 e h, hJ0, h]; norm_num
      | succ i => rw [hCps i e h, hJs, h]; norm_num
    · have h1 := hCn i e
      have h2 := hJn i
      rw [h]
      linarith
  have hJmax : ∀ i J', (∃ ψ', R.plane.Sys R.portals (C i) (fun _ _ => 0) J' ψ') → J' ≤ J i := by
    rintro i J' ⟨ψ', h1, h2⟩
    have h3 := h1 _ hxP.2 _ hxP.1
    have h4 : ψ' (R.plane.lft x) - ψ' (R.plane.rgt x) ≤ 9 * C i x - R.sig x * J' :=
      h2 x (by show R.sig x ≠ 0; rw [hx1]; norm_num)
    rw [hx1] at h4
    cases i with
    | zero => rw [hCp0 x hx1] at h4; rw [hJ0]; linarith
    | succ i => rw [hCps i x hx1] at h4; rw [hJs]; linarith
  refine ⟨c, x :: Q, R.plane.rgt x, C, fun _ _ _ => 0, fun _ _ => 0, J, hc, ⟨fun _ => 0, fun e => ?_⟩,
    (R.plane.chain_cons x Q _ _).2 ⟨rfl, hQ.1⟩, ?_, ?_, hC0, hCs, hb, hψ, hJmax, hJ0, ⟨R.a 0, ?_, ?_⟩,
    fun i => R.plane.distOK_passes R.portals (R.portals_nonempty hL) R.hRP hc hC0 hCs (R.gamma_join hL)
      (fun i u hu v hv => (hb i u hu v hv).2) hψ i, ?_⟩
  · show (0 : ℤ) - 0 ≤ c e - R.sig e * 3
    rcases R.sig_cases e with h | h | h
    · rw [hc0 e (by rw [h]; norm_num), h]; norm_num
    · rw [hc1 e h, h]; norm_num
    · rw [hc0 e (by rw [h]; norm_num), h]; norm_num
  · rw [List.map_cons, List.sum_cons, hQσ]
    show R.sig x + 0 = 1
    rw [hx1]
    norm_num
  · rw [List.map_cons, List.sum_cons, hQc, hc1 x hx1]
    norm_num
  · show R.sig (R.a 0) ≠ 0
    rw [R.sig_a hL]
    norm_num
  · rw [hCm 1 _ (R.sig_a hL), hβ]
    norm_num
  · rw [hβ]
    norm_num

end Net

/-- **The instance on the triangle.** On the dual map of the triangle with the path `0, 1, 2` and its portal
faces, the hypotheses of `distOK_passes` and `exact_chain` hold together, with value `27` in the first pass, a
dart with `σ ≠ 0` of residual capacity `27`, and flow value `3`. -/
theorem triPath_exact :
    ∃ (c : triNet.G.Dart → ℤ) (Z : List triNet.G.Dart) (z : triNet.toRot.dual.Vertex)
      (C : ℕ → triNet.G.Dart → ℤ) (b : ℕ → triNet.toRot.dual.Vertex → triNet.toRot.dual.Vertex → ℤ)
      (ψ : ℕ → triNet.toRot.dual.Vertex → ℤ) (J : ℕ → ℤ),
      (∀ e, 0 ≤ c e) ∧ triPath.plane.Feas c 3 ∧ triPath.plane.Chain Z z z ∧ (Z.map triPath.plane.σ).sum = 1 ∧
      (Z.map c).sum = 3 ∧ C 0 = c ∧
      (∀ i e, C (i + 1) e = 9 * C i e -
        flow triPath.plane (fillS triPath.portals (triPath.portals_nonempty (by decide)) ψ
          (fun i => triPath.plane.least (C i)) i) (J i) e) ∧
      (∀ i, ∀ u ∈ triPath.portals, ∀ v ∈ triPath.portals,
        36 * triPath.plane.least (C i) u v ≤ 5 * b i u v ∧ b i u v ≤ 9 * triPath.plane.least (C i) u v) ∧
      (∀ i, triPath.plane.Sys triPath.portals (C i) (b i) (J i) (ψ i)) ∧
      (∀ i J', (∃ ψ', triPath.plane.Sys triPath.portals (C i) (b i) J' ψ') → J' ≤ J i) ∧
      J 0 = 27 ∧ (∃ e, triPath.plane.σ e ≠ 0 ∧ C 1 e = 27) ∧
      (∀ i, (∀ e, 0 ≤ C i e) ∧ triPath.plane.DistOK (C i) triPath.portals (triPath.plane.least (C i))) ∧
      (betaS J 1 + 9 ^ 1 - 1) / 9 ^ 1 = 3 :=
  triPath.exact_chain_content (by decide)

end SsspFlow.Congest
