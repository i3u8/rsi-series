import SsspFlow.PortalCost

/-!
# The portal bounds from the values at the portal corners

Let `R` be a simple path of a plane network `N` with `L ≥ 1` edges, `g` natural costs that vanish off the arcs,
`M = 1 + Σ g`, and `ℓ_M` the lengths of the dual network for `g`, with `M` on the pairs of `R` and on the missing
arcs. The dual network has `n` nodes. The scaled lengths are `𝓛 = 18 n ℓ_M + 1` (`Net.RPath.scaled`).

* `walk_shorten`: a walk has a walk between the same ends without a repeated node that is not longer.
* `dist_scale`: for lengths `𝓛 = k ℓ + 1` on `n` nodes, `k d ≤ D < k d + n` for the distances `d` under `ℓ` and
  `D` under `𝓛`.
* `Net.RPath.dist_scaled`: between two portal corners, the least cost `d` in `Γ` and the distance `D` under `𝓛`
  satisfy `18 n d ≤ D < 18 n d + n`.
* `roundDown_spec`: a value between `U D` and `(1 + 1/12) U D` rounds to a natural number `δ` with
  `D ≤ δ ≤ (13/12) D`.
* `Net.RPath.portal_bounds`: for a value `o` between `U D` and `(1 + 1/12) U D`, the number
  `b = ⌊6 δ / (13 n)⌋` satisfies the portal bounds `36 d ≤ 5 b` and `b ≤ 9 d`.
* `Net.RPath.lensIn_scaled`: the scaled lengths lie in `[1, 18 n M + 1]`.
* `portalBounds_of_boxes`: from the realization of metrics, distance labels, the names of the faces and the
  aggregation primitive, one algorithm on the dual network computes in `C (log n + 1)^c (8 D + 6) 12` rounds
  values at every node whose rounding satisfies the portal bounds for the least costs in `Γ` between all portal
  corners.
* `triPath_portal`: on the triangle with the path `0, 1, 2`, the hypotheses on the network hold together, and the
  portal bound between the two corners beside the first edge is at least `22`.
-/

set_option autoImplicit false

open scoped ENNReal

namespace SsspFlow.Congest

open XNode Kind FourColor FlowScaling
open Cslib.Congest Cslib.Congest.Algorithm

/-! ### Walks without a repeated node -/

section Shorten

variable {V : Type} {adj : V → V → Prop}

/-- The part of a walk from a visited node on. -/
theorem walk_suffix (w : V → V → ℝ≥0∞) {a b h : V} (p : Walk adj a b) (hp : h ∈ p.support) :
    ∃ p₂ : Walk adj h b, p₂.support <:+ p.support ∧ p₂.wt w ≤ p.wt w := by
  induction p with
  | nil a =>
    obtain rfl : h = a := by simpa using hp
    exact ⟨.nil h, List.suffix_refl _, le_rfl⟩
  | cons e p ih =>
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨.cons e p, List.suffix_refl _, le_rfl⟩
    · obtain ⟨p₂, h₁, h₂⟩ := ih hp
      exact ⟨p₂, h₁.trans (List.suffix_cons _ _), h₂.trans (by rw [Walk.wt_cons]; exact le_add_self)⟩

/-- A walk has a walk between the same ends, without a repeated node, that is not longer. -/
theorem walk_shorten (w : V → V → ℝ≥0∞) {a b : V} (p : Walk adj a b) :
    ∃ p' : Walk adj a b, p'.support.Nodup ∧ p'.wt w ≤ p.wt w := by
  induction p with
  | nil a => exact ⟨.nil a, by simp, le_rfl⟩
  | @cons a c b e p ih =>
    obtain ⟨p', hnd, hw⟩ := ih
    by_cases ha : a ∈ p'.support
    · obtain ⟨p₂, h₁, h₂⟩ := walk_suffix w p' ha
      exact ⟨p₂, hnd.sublist h₁.sublist, (h₂.trans hw).trans (by rw [Walk.wt_cons]; exact le_add_self)⟩
    · refine ⟨.cons e p', ?_, ?_⟩
      · rw [Walk.support_cons]
        exact List.nodup_cons.2 ⟨ha, hnd⟩
      · rw [Walk.wt_cons, Walk.wt_cons]
        gcongr

/-- The length of a walk under `𝓛 = k ℓ + 1` is `k` times its length under `ℓ` plus its number of arcs. -/
theorem wt_scale (ℓ 𝓛 : V → V → ℕ) (k : ℕ) (h𝓛 : ∀ a b, 𝓛 a b = k * ℓ a b + 1) {a b : V} (p : Walk adj a b) :
    ∃ m s : ℕ, p.wt (lenOf ℓ) = m ∧ p.wt (lenOf 𝓛) = ((k * m + s : ℕ) : ℝ≥0∞) ∧ s + 1 = p.support.length := by
  induction p with
  | nil a => exact ⟨0, 0, by simp, by simp, by simp⟩
  | @cons a c b e p ih =>
    obtain ⟨m, s, h1, h2, h3⟩ := ih
    refine ⟨ℓ a c + m, s + 1, ?_, ?_, ?_⟩
    · rw [Walk.wt_cons, h1, lenOf]
      push_cast
      rfl
    · rw [Walk.wt_cons, h2, lenOf, h𝓛]
      push_cast
      ring
    · rw [Walk.support_cons, List.length_cons, h3]

/-- A distance under natural lengths is attained. -/
theorem dist_attained (ℓ : V → V → ℕ) {a b : V} (p₀ : Walk adj a b) :
    ∃ (m : ℕ) (p : Walk adj a b), p.wt (lenOf ℓ) = m ∧ dist adj (lenOf ℓ) Set.univ a b = m := by
  classical
  have hex : ∃ k : ℕ, ∃ p : Walk adj a b, p.wt (lenOf ℓ) = k := by
    obtain ⟨k, hk⟩ := wt_nat ℓ p₀
    exact ⟨k, p₀, hk⟩
  obtain ⟨p, hp⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, p, hp, le_antisymm ((iInf₂_le p (by simp)).trans_eq hp) (le_iInf₂ fun q _ => ?_)⟩
  obtain ⟨k, hk⟩ := wt_nat ℓ q
  rw [hk]
  exact_mod_cast Nat.find_min' hex ⟨q, hk⟩

/-- A finite distance has a walk. -/
theorem walk_of_dist_lt_top {w : V → V → ℝ≥0∞} {a b : V} (h : dist adj w Set.univ a b < ⊤) :
    Nonempty (Walk adj a b) := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  unfold dist at h
  rw [iInf_of_empty] at h
  exact lt_irrefl _ h

/-- **The distance sandwich.** On `n` nodes, with lengths `𝓛 = k ℓ + 1`, the distance `d` under `ℓ` and the
distance `D` under `𝓛` satisfy `k d ≤ D < k d + n`: a shortest walk under `ℓ` can be taken without a repeated
node, so with fewer than `n` arcs. -/
theorem dist_scale [Fintype V] (ℓ 𝓛 : V → V → ℕ) (k : ℕ) (h𝓛 : ∀ a b, 𝓛 a b = k * ℓ a b + 1) {a b : V}
    (p₀ : Walk adj a b) :
    ∃ d D : ℕ, dist adj (lenOf ℓ) Set.univ a b = d ∧ dist adj (lenOf 𝓛) Set.univ a b = D ∧ k * d ≤ D ∧
      D < k * d + Fintype.card V := by
  obtain ⟨d, p, hp, hd⟩ := dist_attained ℓ p₀
  obtain ⟨D, q, hq, hD⟩ := dist_attained 𝓛 p₀
  refine ⟨d, D, hd, hD, ?_, ?_⟩
  · obtain ⟨m, s, h1, h2, -⟩ := wt_scale ℓ 𝓛 k h𝓛 q
    have hdm : d ≤ m := by
      have h : dist adj (lenOf ℓ) Set.univ a b ≤ q.wt (lenOf ℓ) := iInf₂_le q (by simp)
      rw [hd, h1] at h
      exact_mod_cast h
    have hDm : D = k * m + s := by
      rw [hq] at h2
      exact_mod_cast h2
    have := Nat.mul_le_mul_left k hdm
    omega
  · obtain ⟨p', hnd, hw⟩ := walk_shorten (lenOf ℓ) p
    obtain ⟨m, s, h1, h2, h3⟩ := wt_scale ℓ 𝓛 k h𝓛 p'
    have hmd : m ≤ d := by
      rw [h1, hp] at hw
      exact_mod_cast hw
    have hs : s + 1 ≤ Fintype.card V := h3 ▸ hnd.length_le_card
    have hDm : D ≤ k * m + s := by
      have h : dist adj (lenOf 𝓛) Set.univ a b ≤ p'.wt (lenOf 𝓛) := iInf₂_le p' (by simp)
      rw [hD, h2] at h
      exact_mod_cast h
    have := Nat.mul_le_mul_left k hmd
    omega

end Shorten

/-! ### Rounding -/

/-- The value `o`, divided by the unit `U` and rounded down. -/
noncomputable def roundDown (U : ℕ) (o : ℝ≥0∞) : ℕ := ⌊o.toReal⌋₊ / U

/-- The portal bound of a value `o` with unit `U` on `n` nodes: `⌊6 δ / (13 n)⌋` for the rounded value `δ`. -/
noncomputable def portalB (n U : ℕ) (o : ℝ≥0∞) : ℕ := 6 * roundDown U o / (13 * n)

/-- **The rounding step.** A value between `U D` and `(1 + 1/12) U D` rounds to `δ` with `D ≤ δ` and
`12 δ ≤ 13 D`. -/
theorem roundDown_spec {U D : ℕ} (hU : 1 ≤ U) {o : ℝ≥0∞} (h1 : (U : ℝ≥0∞) * D ≤ o)
    (h2 : o ≤ (1 + ((12 : ℕ) : ℝ≥0∞)⁻¹) * U * D) : D ≤ roundDown U o ∧ 12 * roundDown U o ≤ 13 * D := by
  have htop : (1 + ((12 : ℕ) : ℝ≥0∞)⁻¹) * U * D ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ (ENNReal.natCast_ne_top _)) (ENNReal.natCast_ne_top _)
    simp
  have ho : o ≠ ⊤ := ne_top_of_le_ne_top htop h2
  have r1 : ((U * D : ℕ) : ℝ) ≤ o.toReal := by
    have := ENNReal.toReal_mono ho h1
    simpa using this
  have r2 : o.toReal ≤ (1 + 1 / 12) * U * D := by
    have := ENNReal.toReal_mono htop h2
    simpa [ENNReal.toReal_mul, ENNReal.toReal_add] using this
  have f1 : U * D ≤ ⌊o.toReal⌋₊ := Nat.le_floor r1
  have f2 : (⌊o.toReal⌋₊ : ℝ) ≤ o.toReal := Nat.floor_le ENNReal.toReal_nonneg
  constructor
  · unfold roundDown
    rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
    exact f1
  · have h3 : U * roundDown U o ≤ ⌊o.toReal⌋₊ := Nat.mul_div_le _ _
    have h4 : ((U * roundDown U o : ℕ) : ℝ) ≤ (⌊o.toReal⌋₊ : ℝ) := by exact_mod_cast h3
    have h4' := h4.trans (f2.trans r2)
    push_cast at h4'
    have h5 : (12 : ℝ) * ((U * roundDown U o : ℕ) : ℝ) ≤ 13 * ((U * D : ℕ) : ℝ) := by
      push_cast
      linarith
    have h6 : 12 * (U * roundDown U o) ≤ 13 * (U * D) := by exact_mod_cast h5
    have h7 : U * (12 * roundDown U o) ≤ U * (13 * D) := by linarith
    exact Nat.le_of_mul_le_mul_left h7 (by omega)

/-- **Lemma N(6), arithmetic.** If `18 n d ≤ D < 18 n d + n` and the value `o` lies between `U D` and
`(1 + 1/12) U D`, then its portal bound `b` satisfies `36 d ≤ 5 b` and `b ≤ 9 d`. -/
theorem portalB_spec {n U d D : ℕ} (hn : 0 < n) (hU : 1 ≤ U) (h1 : 18 * n * d ≤ D) (h2 : D < 18 * n * d + n)
    {o : ℝ≥0∞} (ho1 : (U : ℝ≥0∞) * D ≤ o) (ho2 : o ≤ (1 + ((12 : ℕ) : ℝ≥0∞)⁻¹) * U * D) :
    36 * d ≤ 5 * portalB n U o ∧ portalB n U o ≤ 9 * d :=
  portal_bound hn h1 h2 (roundDown_spec hU ho1 ho2).1 (roundDown_spec hU ho1 ho2).2

/-! ### The scaled lengths of the dual network -/

/-- A network of bounded diameter with two nodes has no isolated node. -/
theorem exists_adj_of_diam {W : Type} [Fintype W] [DecidableEq W] (M : Net W) {D : ℕ} (hD : M.DiamLE D) {a b : W}
    (hab : a ≠ b) : ∃ c, M.G.Adj a c := by
  obtain ⟨p, -⟩ := hD a b
  cases p with
  | nil => exact absurd rfl hab
  | cons h _ => exact ⟨_, h⟩

theorem diamLE_mono {W : Type} [Fintype W] [DecidableEq W] {M : Net W} {D D' : ℕ} (hD : M.DiamLE D) (h : D ≤ D') :
    M.DiamLE D' := fun u v => by
  obtain ⟨p, hp⟩ := hD u v
  exact ⟨p, hp.trans h⟩

/-- The capped lengths of the dual network are at most the cap, if the costs are. -/
theorem capLen_dual_le {V : Type} [Fintype V] [DecidableEq V] {W : Type} [Fintype W] [DecidableEq W] (e : V × V × Kind ≃ W) (h : V → V → ℕ) (M : ℕ)
    (hM : ∀ u w, h u w ≤ M) (a b : W) : capLen (dualLen e h) M a b ≤ M := by
  unfold capLen
  split_ifs with ht
  · exact le_rfl
  · unfold dualLen at ht ⊢
    cases hd : dualW e (fun u v => (h u v : ℤ)) a b with
    | none =>
      rw [hd] at ht
      exact absurd rfl ht
    | some y =>
      simp only [ENat.toNat_natCast]
      unfold dualW at hd
      split_ifs at hd
      rcases kindW_cases hd with ⟨-, -, rfl⟩ | ⟨rfl, -⟩
      · simpa using hM _ _
      · simp

namespace Net

variable {V : Type} [Fintype V] [DecidableEq V] {N : Net V}

/-- The dual dart `x` ends at the face of the reverse dart. -/
theorem tail_rot_symm (x : N.G.Dart) : N.toRot.dual.tail (N.rotPerm.symm x) = N.toRot.dual.tail x.symm :=
  (dualHead_eq x).symm

/-- The portal corners: the two corners beside every edge of the path. -/
def RPath.Corner (R : N.RPath) (z : N.G.Dart) : Prop :=
  ∃ k, k < R.L ∧ (z = R.a k ∨ z = N.rotPerm.symm (R.a k))

/-- The face of a portal corner is a portal face. -/
theorem RPath.corner_portal (R : N.RPath) {z : N.G.Dart} (h : R.Corner z) : N.toRot.dual.tail z ∈ R.portals := by
  obtain ⟨k, hk, rfl | rfl⟩ := h
  · exact R.mem_portals.2 ⟨k, hk, Or.inl rfl⟩
  · exact R.mem_portals.2 ⟨k, hk, Or.inr (tail_rot_symm _)⟩

/-- Every portal face is the face of a portal corner. -/
theorem RPath.portal_corner (R : N.RPath) {f : N.toRot.dual.Vertex} (h : f ∈ R.portals) :
    ∃ z, R.Corner z ∧ N.toRot.dual.tail z = f := by
  obtain ⟨k, hk, rfl | rfl⟩ := R.mem_portals.1 h
  · exact ⟨_, ⟨k, hk, Or.inl rfl⟩, rfl⟩
  · exact ⟨_, ⟨k, hk, Or.inr rfl⟩, tail_rot_symm _⟩

/-- Costs that vanish off the arcs are below `M = 1 + Σ g`, also with `M` on the pairs of the path. -/
theorem RPath.heavy_le (R : N.RPath) {g : V → V → ℕ} (hg : ∀ u w, ¬ N.G.Adj u w → g u w = 0) (u w : V) :
    R.heavy g u w ≤ N.capM g := by
  unfold RPath.heavy
  split_ifs
  · exact le_rfl
  · by_cases h : N.G.Adj u w
    · have h1 : g u w ≤ ∑ x : N.G.Dart, g x.fst x.snd :=
        Finset.single_le_sum (f := fun x : N.G.Dart => g x.fst x.snd) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ (⟨(u, w), h⟩ : N.G.Dart))
      unfold capM
      omega
    · rw [hg u w h]
      exact Nat.zero_le _

/-- The scaled lengths `𝓛 = 18 n ℓ_M + 1` of the dual network on `n` nodes. -/
noncomputable def RPath.scaled (R : N.RPath) (g : V → V → ℕ) {n : ℕ} (e : V × V × Kind ≃ Fin n) (a b : Fin n) : ℕ :=
  18 * n * capLen (dualLen e (R.heavy g)) (N.capM g) a b + 1

/-- The scaled lengths lie in `[1, 18 n M + 1]`. -/
theorem RPath.lensIn_scaled (R : N.RPath) {g : V → V → ℕ} (hg : ∀ u w, ¬ N.G.Adj u w → g u w = 0) {n : ℕ}
    (e : V × V × Kind ≃ Fin n) {B : ℕ} (hB : 18 * n * N.capM g + 1 ≤ B) : (dualNet N e).LensIn (R.scaled g e) B := by
  intro a b _
  have h := capLen_dual_le e (R.heavy g) (N.capM g) (R.heavy_le hg) a b
  have h' := Nat.mul_le_mul_left (18 * n) h
  unfold RPath.scaled
  omega

/-- **Lemma N(6), the distance sandwich.** Between two portal corners, the least cost `d` of a chain of `Γ`
between their faces and the distance `D` of the dual network under the scaled lengths satisfy
`18 n d ≤ D < 18 n d + n`. -/
theorem RPath.dist_scaled (R : N.RPath) (hL : 1 ≤ R.L) (g : V → V → ℕ) {n : ℕ} (e : V × V × Kind ≃ Fin n)
    {z z' : N.G.Dart} (hz : R.Corner z) (hz' : R.Corner z') :
    ∃ d D : ℕ, R.plane.least (N.costZ g) (N.toRot.dual.tail z) (N.toRot.dual.tail z') = d ∧ d < N.capM g ∧
      dist (dualNet N e).G.Adj (lenOf (R.scaled g e)) Set.univ (idx N e corner z) (idx N e corner z') = D ∧
      18 * n * d ≤ D ∧ D < 18 * n * d + n := by
  obtain ⟨d, h1, h2, h3⟩ := R.dist_portal hL g e (R.corner_portal hz) (R.corner_portal hz')
  obtain ⟨p₀⟩ := walk_of_dist_lt_top (h3 ▸ ENNReal.natCast_lt_top d)
  obtain ⟨d', D, e1, e2, e3, e4⟩ := dist_scale (capLen (dualLen e (R.heavy g)) (N.capM g)) (R.scaled g e) (18 * n)
    (fun _ _ => rfl) p₀
  have hdd : d' = d := by
    rw [h3] at e1
    exact_mod_cast e1.symm
  subst hdd
  rw [Fintype.card_fin] at e4
  exact ⟨d', D, h1, h2, e2, e3, e4⟩

/-- **Lemma N(6), the portal bounds (B).** Let `o` be a value between `U D` and `(1 + 1/12) U D` for the distance
`D` between two portal corners under the scaled lengths. Then `b = ⌊6 δ / (13 n)⌋`, for `δ` the rounding of
`o / U`, satisfies `36 d ≤ 5 b` and `b ≤ 9 d` for the least cost `d` in `Γ` between the two faces. -/
theorem RPath.portal_bounds (R : N.RPath) (hL : 1 ≤ R.L) (g : V → V → ℕ) {n : ℕ} (e : V × V × Kind ≃ Fin n)
    {U : ℕ} (hU : 1 ≤ U) {z z' : N.G.Dart} (hz : R.Corner z) (hz' : R.Corner z') {o : ℝ≥0∞}
    (h1 : (U : ℝ≥0∞) * dist (dualNet N e).G.Adj (lenOf (R.scaled g e)) Set.univ (idx N e corner z)
      (idx N e corner z') ≤ o)
    (h2 : o ≤ (1 + ((12 : ℕ) : ℝ≥0∞)⁻¹) * U * dist (dualNet N e).G.Adj (lenOf (R.scaled g e)) Set.univ
      (idx N e corner z) (idx N e corner z')) :
    36 * R.plane.least (N.costZ g) (N.toRot.dual.tail z) (N.toRot.dual.tail z') ≤ 5 * (portalB n U o : ℤ) ∧
      (portalB n U o : ℤ) ≤ 9 * R.plane.least (N.costZ g) (N.toRot.dual.tail z) (N.toRot.dual.tail z') := by
  obtain ⟨d, D, hd, -, hD, s1, s2⟩ := R.dist_scaled hL g e hz hz'
  rw [hD] at h1 h2
  obtain ⟨b1, b2⟩ := portalB_spec (Fin.pos (idx N e corner z)) hU s1 s2 h1 h2
  rw [hd]
  exact ⟨by exact_mod_cast b1, by exact_mod_cast b2⟩

end Net

/-! ### From the boxes to the portal bounds -/

/-- **The portal bounds in `Õ(D)` rounds.** From the realization of metrics, distance labels, the names of the
faces and the aggregation primitive: one algorithm, fixed before the network, with messages of `C (log n + 1)^c`
bits, such that for every connected planar network `N` of diameter at most `D` whose dual network has `n` nodes,
every simple path `R` of `N` with between `1` and `D` edges, and all costs `g` that vanish off the arcs with
`18 n (1 + Σ g) + 1 ≤ (n + 2)^K`, the following holds. The dual network has a path `Q` through all portal corners
and flagged darts at its two ends, and after `C (log n + 1)^c (8 D + 6) 12` rounds on the dual network with the
scaled lengths, every node holds for any two portal corners a value whose portal bound `b` satisfies
`36 d ≤ 5 b` and `b ≤ 9 d`, for the least cost `d` of a chain of `Γ` between the faces of the two corners. -/
theorem portalBounds_of_boxes {Cr Cl cl : ℕ} (hC : RealizationBox Cr) (hL : DistanceLabelBox Cl cl)
    (hF : FaceIdBox) (hA : AggBox) (K : ℕ) (hK : 4 ≤ K) :
    ∃ C c : ℕ, ∀ n D : ℕ, 1 ≤ D →
      ∃ (σ : Type) (A : Algorithm (Fin n) (FlagIn n) σ (C * (logN n + 1) ^ c)) (U : ℕ)
        (out : Fin n → σ → Fin n → Fin n → ℝ≥0∞), 1 ≤ U ∧
        ∀ {V : Type} [Fintype V] [DecidableEq V] (N : Net V) (e : V × V × Kind ≃ Fin n) (R : N.RPath)
          (g : V → V → ℕ),
          N.toRot.Planar → N.toRot.Connected → (∀ v, ∃ u, N.G.Adj v u) → N.DiamLE D → 1 ≤ R.L → R.L ≤ D →
          (∀ u w, ¬ N.G.Adj u w → g u w = 0) → 18 * n * N.capM g + 1 ≤ (n + 2) ^ K →
          ∃ (Q : SPath (dualNet N e)) (x y : (dualNet N e).G.Dart × Bool),
            Q.i = 0 ∧ Q.m ≤ 8 * D + 6 ∧ x.1.fst = Q.s Q.m ∧ y.1.fst = Q.s 0 ∧ x.2 = true ∧ y.2 = true ∧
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
  intro V _ _ N e R g hpl hcon hiso hdiam hL1 hLD hg hB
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
    fun v z z' hz hz' => ?_⟩
  obtain ⟨j, hj, hjz⟩ := hcor z hz
  obtain ⟨j', hj', hjz'⟩ := hcor z' hz'
  have h := hval (dualNet N e) (R.scaled g e) Q (⟨(Q.s Q.m, cx), hx⟩, true) (⟨(Q.s 0, cy), hy⟩, true)
    (dualNet_planar hpl hiso hdiam hcon) hdiam' (R.lensIn_scaled hg e hB) (by omega) rfl rfl rfl rfl v j j' hj hj'
  rw [hjz, hjz'] at h
  exact R.portal_bounds hL1 g e hU hz hz' h.1 h.2

/-! ### An instance -/

/-- Cost `3` on every arc of the triangle, and `0` off the arcs. -/
def triG (u w : Fin 3) : ℕ := if u = w then 0 else 3

/-- **The hypotheses on the network in `portalBounds_of_boxes` hold together, and the bounds have content.** On
the triangle with the path `0, 1, 2` and cost `3` on every arc, with `n = 45` nodes of the dual network and
`K = 4`: the network is planar, connected, without isolated nodes and of diameter at most `2`, the costs vanish
off the arcs and are small enough, and the two corners beside the first edge are portal corners. The least cost
`d` between their faces is at least `3`, the distance `D` under the scaled lengths satisfies
`18 n d ≤ D < 18 n d + n`, and the portal bound `b` of the exact value `U D` satisfies `36 d ≤ 5 b ≤ 45 d`, so
`b ≥ 22`. -/
theorem triPath_portal (e : Fin 3 × Fin 3 × Kind ≃ Fin 45) :
    triNet.toRot.Planar ∧ triNet.toRot.Connected ∧ (∀ v, ∃ u, triNet.G.Adj v u) ∧ triNet.DiamLE 2 ∧
      1 ≤ triPath.L ∧ triPath.L ≤ 2 ∧ (∀ u w, ¬ triNet.G.Adj u w → triG u w = 0) ∧
      18 * 45 * triNet.capM triG + 1 ≤ (45 + 2) ^ 4 ∧
      triPath.Corner (triPath.a 0) ∧ triPath.Corner (triNet.rotPerm.symm (triPath.a 0)) ∧
      ∃ d D : ℕ, 3 ≤ d ∧
        triPath.plane.least (triNet.costZ triG) (triNet.toRot.dual.tail (triPath.a 0))
          (triNet.toRot.dual.tail (triNet.rotPerm.symm (triPath.a 0))) = d ∧
        dist (dualNet triNet e).G.Adj (lenOf (triPath.scaled triG e)) Set.univ
          (idx triNet e corner (triPath.a 0)) (idx triNet e corner (triNet.rotPerm.symm (triPath.a 0))) = D ∧
        18 * 45 * d ≤ D ∧ D < 18 * 45 * d + 45 ∧
        ∀ U : ℕ, 1 ≤ U → 36 * d ≤ 5 * portalB 45 U ((U : ℝ≥0∞) * D) ∧ portalB 45 U ((U : ℝ≥0∞) * D) ≤ 9 * d ∧
          22 ≤ portalB 45 U ((U : ℝ≥0∞) * D) := by
  have hL : 1 ≤ triPath.L := by decide
  have hz : triPath.Corner (triPath.a 0) := ⟨0, hL, Or.inl rfl⟩
  have hz' : triPath.Corner (triNet.rotPerm.symm (triPath.a 0)) := ⟨0, hL, Or.inr rfl⟩
  have hcap : triNet.capM triG ≤ 28 := by
    have h1 : ∑ x : triNet.G.Dart, triG x.fst x.snd ≤ ∑ _x : triNet.G.Dart, 3 :=
      Finset.sum_le_sum fun x _ => by unfold triG; split_ifs <;> omega
    have h2 : Fintype.card triNet.G.Dart ≤ Fintype.card (Fin 3 × Fin 3) :=
      Fintype.card_le_of_injective _ SimpleGraph.Dart.toProd_injective
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod, Fintype.card_fin] at h1 h2
    unfold Net.capM
    omega
  refine ⟨triNet_planar, triNet_connected, by decide, diamLE_mono triNet_diam (by norm_num), hL, by decide,
    fun u w h => ?_, by omega, hz, hz', ?_⟩
  · have : u = w := by
      by_contra hne
      exact h hne
    simp [triG, this]
  obtain ⟨d, D, hd, -, hD, s1, s2⟩ := triPath.dist_scaled hL triG e hz hz'
  have hC : ∀ x, triPath.plane.σ x = 0 → 0 ≤ triNet.costZ triG x := fun _ _ => Int.natCast_nonneg _
  have hd3 : 3 ≤ d := by
    obtain ⟨Q₀, hQ₀⟩ := triPath.gamma_join hL _ (triPath.corner_portal hz) _ (triPath.corner_portal hz')
    obtain ⟨⟨Q, hQ, hs⟩, -⟩ := triPath.plane.least_spec hC hQ₀
    rw [hd] at hs
    have hne : Q ≠ [] := fun h => by
      rw [h] at hQ
      exact tri_faces_ne ((hQ.1.2.2.2 rfl).trans (Net.tail_rot_symm _))
    obtain ⟨q, Q', rfl⟩ := List.exists_cons_of_ne_nil hne
    have h4 : (0 : ℤ) ≤ (Q'.map (triNet.costZ triG)).sum := sum_nonneg_of fun _ _ => Int.natCast_nonneg _
    have h5 : triNet.costZ triG q = 3 := by
      have : q.fst ≠ q.snd := q.adj
      simp [Net.costZ, triG, this]
    simp only [List.map_cons, List.sum_cons, h5] at hs
    omega
  refine ⟨d, D, hd3, hd, hD, s1, s2, fun U hU => ?_⟩
  have ho2 : (U : ℝ≥0∞) * D ≤ (1 + ((12 : ℕ) : ℝ≥0∞)⁻¹) * U * D := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left' le_self_add
  obtain ⟨b1, b2⟩ := portalB_spec (n := 45) (by norm_num) hU s1 s2 le_rfl ho2
  exact ⟨b1, b2, by omega⟩

end SsspFlow.Congest
