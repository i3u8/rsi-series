import SsspFlow.Zigzag
import SsspFlow.LeastCost

/-!
# The least costs of the portal system, from distances between portal corners

Let `R` be a simple path of a plane network `N` with `L ≥ 1` edges, `σ` its sign on the darts (`1` along `R`, `-1`
against it, `0` elsewhere), `Γ` the darts of the dual map with `σ = 0`, and `P` the faces beside the edges of `R`.

* `Net.dualPlane`, `Net.chain_iff_isWalk`: the dual map of `N` is a `Plane`, and its chains are the walks of the
  dual map.
* `Net.RPath.gamma_join` (Lemma D2): `Γ` joins any two faces of `P`. The proof rotates around the vertices of `R`.
* `Net.RPath.hRP`, `Net.RPath.distOK`: `P` holds both faces of every dart with `σ ≠ 0`, and the least costs in `Γ`
  satisfy `Plane.DistOK`; so `Plane.pass_le` applies (`Net.RPath.pass_le`).
* `dist_cap` (Lemma D1): replacing the missing arcs by arcs of length `M` changes no distance below `M`.
* `Net.RPath.dist_portal` (Lemma D3): with the cost `M = 1 + Σ g` on the pairs of `R` and on the missing arcs, the
  distance in the dual network between corners of two faces of `P` is the least cost in `Γ`, and is below `M`.
* `Plane.distOK_passes`: along the passes, the capacities stay nonnegative and their least costs satisfy `DistOK`,
  the hypothesis `hd` of `Plane.exact_chain`.
* `portal_bound`: the arithmetic of the portal bounds. If `18 n d ≤ D < 18 n d + n` and `D ≤ δ ≤ (13/12) D`, then
  `b = ⌊6 δ / (13 n)⌋` satisfies `36 d ≤ 5 b` and `b ≤ 9 d`.
* `triPath_dist`, `edge0_passes`, `portal_bound_content`: instances in which the hypotheses hold together.
-/

set_option autoImplicit false

open scoped ENNReal

namespace SsspFlow.FlowScaling

variable {Dart F : Type*} (G : Plane Dart F)

theorem Plane.chain_nil (u v : F) : G.Chain [] u v ↔ u = v := by
  simp [Plane.Chain]

theorem Plane.chain_cons (x : Dart) (Q : List Dart) (u v : F) :
    G.Chain (x :: Q) u v ↔ G.rgt x = u ∧ G.Chain Q (G.lft x) v := by
  cases Q with
  | nil => simp [Plane.Chain]
  | cons y Q =>
    simp only [Plane.Chain, List.isChain_cons_cons, List.head?_cons, Option.mem_def, Option.some.injEq,
      forall_eq', List.getLast?_cons_cons, reduceCtorEq, false_imp_iff, and_true]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨h3, h2, h1.symm, h4⟩
    · rintro ⟨h3, h2, h1, h4⟩
      exact ⟨⟨h1.symm, h2⟩, h3, h4⟩

/-- **The costs of the passes.** If `Γ` joins any two faces of `P`, then along the passes with the least costs of
`Γ` the capacities stay nonnegative, and the least costs satisfy `DistOK`. -/
theorem Plane.distOK_passes (P : Finset F) (hP : P.Nonempty)
    (hRP : ∀ e, G.σ e ≠ 0 → G.rgt e ∈ P ∧ G.lft e ∈ P) {c : Dart → ℤ} (hc : ∀ e, 0 ≤ c e)
    {C : ℕ → Dart → ℤ} {b : ℕ → F → F → ℤ} {ψ : ℕ → F → ℤ} {J : ℕ → ℤ} (hC0 : C 0 = c)
    (hCs : ∀ i e, C (i + 1) e = 9 * C i e - flow G (fillS P hP ψ (fun i => G.least (C i)) i) (J i) e)
    (hΓ : ∀ u ∈ P, ∀ v ∈ P, ∃ Q, G.GChain u v Q)
    (hb : ∀ i, ∀ u ∈ P, ∀ v ∈ P, b i u v ≤ 9 * G.least (C i) u v)
    (hψ : ∀ i, G.Sys P (C i) (b i) (J i) (ψ i)) (i : ℕ) :
    (∀ e, 0 ≤ C i e) ∧ G.DistOK (C i) P (G.least (C i)) := by
  have hn : ∀ i, ∀ e, 0 ≤ C i e := by
    intro i
    induction i with
    | zero => intro e; rw [hC0]; exact hc e
    | succ i ih =>
      intro e
      have hd : G.DistOK (C i) P (G.least (C i)) := G.distOK_least (fun e _ => ih e) P hΓ
      have hle : flow G (fillS P hP ψ (fun i => G.least (C i)) i) (J i) e ≤ 9 * C i e :=
        G.pass_le P hP hRP (C i) (G.least (C i)) (b i) (ψ i) (J i) hd (hb i) (hψ i) e
      rw [hCs]
      linarith
  exact ⟨hn i, G.distOK_least (fun e _ => hn i e) P hΓ⟩

/-- **The hypotheses of `distOK_passes` hold together.** On one edge with `σ = 0` between two faces and capacity
`3`, with zero potentials, zero bounds and value `0` in every pass, the capacities of the passes are defined by the
recursion, and all hypotheses hold. -/
theorem edge0_passes : ∃ (C : ℕ → Fin 2 → ℤ) (hP : ({true, false} : Finset Bool).Nonempty),
    C 0 = (fun _ => 3) ∧
      (∀ i e, C (i + 1) e = 9 * C i e -
        flow edge0 (fillS {true, false} hP (fun _ _ => 0) (fun i => edge0.least (C i)) i) 0 e) ∧
      (∀ u ∈ ({true, false} : Finset Bool), ∀ v ∈ ({true, false} : Finset Bool), ∃ Q, edge0.GChain u v Q) ∧
      (∀ i, edge0.Sys {true, false} (C i) (fun _ _ => 0) 0 fun _ => 0) ∧
      ∀ i, (∀ e, 0 ≤ C i e) ∧ edge0.DistOK (C i) {true, false} (edge0.least (C i)) := by
  have hP : ({true, false} : Finset Bool).Nonempty := ⟨true, by simp⟩
  let C : ℕ → Fin 2 → ℤ := fun i => Nat.rec (fun _ => 3)
    (fun _ Ci e => 9 * Ci e - flow edge0 (fill {true, false} hP (fun _ => 0) fun u v => 9 * edge0.least Ci u v) 0 e) i
  have h1 : edge0.GChain true false [0] :=
    ⟨⟨List.isChain_singleton _, fun a ha => by simp at ha; subst ha; rfl,
      fun a ha => by simp at ha; subst ha; rfl, fun h => by simp at h⟩, fun _ _ => rfl⟩
  have h2 : edge0.GChain false true [1] :=
    ⟨⟨List.isChain_singleton _, fun a ha => by simp at ha; subst ha; rfl,
      fun a ha => by simp at ha; subst ha; rfl, fun h => by simp at h⟩, fun _ _ => rfl⟩
  have hΓ : ∀ u ∈ ({true, false} : Finset Bool), ∀ v ∈ ({true, false} : Finset Bool),
      ∃ Q, edge0.GChain u v Q := by
    intro u _ v _
    cases u <;> cases v
    · exact ⟨[], ⟨List.isChain_nil, by simp, by simp, fun _ => rfl⟩, by simp⟩
    · exact ⟨[1], h2⟩
    · exact ⟨[0], h1⟩
    · exact ⟨[], ⟨List.isChain_nil, by simp, by simp, fun _ => rfl⟩, by simp⟩
  have hl : ∀ (C' : Fin 2 → ℤ) (u v : Bool), 0 ≤ edge0.least C' u v := by
    intro C' u v
    unfold Plane.least
    split_ifs <;> simp
  have hC0 : C 0 = fun _ => 3 := rfl
  have hCs : ∀ i e, C (i + 1) e = 9 * C i e -
      flow edge0 (fillS {true, false} hP (fun _ _ => 0) (fun i => edge0.least (C i)) i) 0 e := fun _ _ => rfl
  have hψ : ∀ i, edge0.Sys {true, false} (C i) (fun _ _ => 0) 0 fun _ => 0 :=
    fun i => ⟨fun _ _ _ _ => by simp, fun e he => absurd rfl he⟩
  exact ⟨C, hP, hC0, hCs, hΓ, hψ, fun i => edge0.distOK_passes {true, false} hP (fun e he => absurd rfl he)
    (c := fun _ => 3) (fun _ => by norm_num) hC0 hCs hΓ (fun i u _ v _ => by have := hl (C i) u v; linarith) hψ i⟩

/-- **The arithmetic of the portal bounds.** Let `d` be a least cost and `D` a distance under the lengths
`18 n ℓ + 1` in a network in which shortest paths have fewer than `n` arcs, so `18 n d ≤ D < 18 n d + n`. If `δ` is
between `D` and `(1 + 1/12) D`, then `b = ⌊δ / ((1 + 1/12) 2 n)⌋ = ⌊6 δ / (13 n)⌋` satisfies
`9 d / (1 + 3/12) ≤ b ≤ 9 d`. -/
theorem portal_bound {n d D δ : ℕ} (hn : 0 < n) (h1 : 18 * n * d ≤ D) (h2 : D < 18 * n * d + n) (h3 : D ≤ δ)
    (h4 : 12 * δ ≤ 13 * D) : 36 * d ≤ 5 * (6 * δ / (13 * n)) ∧ 6 * δ / (13 * n) ≤ 9 * d := by
  have hpos : 0 < 13 * n := by omega
  obtain ⟨b, hb⟩ : ∃ b, b = 6 * δ / (13 * n) := ⟨_, rfl⟩
  rw [← hb]
  have hb1 : b * (13 * n) ≤ 6 * δ := by rw [hb]; exact Nat.div_mul_le_self _ _
  have hb2 : 6 * δ < 13 * n * (b + 1) := by rw [hb]; exact Nat.lt_mul_div_succ _ hpos
  constructor
  · have h5 : n * (108 * d) < n * (13 * (b + 1)) := by nlinarith
    have h6 := Nat.lt_of_mul_lt_mul_left h5
    omega
  · by_contra hlt
    have h5 : (9 * d + 1) * (13 * n) ≤ b * (13 * n) := Nat.mul_le_mul_right _ (by omega)
    nlinarith

/-- `portal_bound` on numbers: `n = 1`, `d = 1`, `D = 18`, `δ = 19` give `b = 8`, between `36 / 5` and `9`. -/
theorem portal_bound_content : 36 * 1 ≤ 5 * (6 * 19 / (13 * 1)) ∧ 6 * 19 / (13 * 1) ≤ 9 * 1 ∧ 6 * 19 / (13 * 1) = 8 :=
  ⟨(portal_bound (n := 1) (d := 1) (D := 18) (δ := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1, (portal_bound (n := 1) (d := 1) (D := 18) (δ := 19) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2, by norm_num⟩

end SsspFlow.FlowScaling

namespace SsspFlow.Congest

open XNode Kind FourColor FlowScaling

/-! ### Walks of a rotation system -/

section Walks

variable {D : Type*} [Fintype D] [DecidableEq D] {R : RotSystem D}

theorem isWalk_split : ∀ (p q : List D) {u w : R.Vertex}, R.IsWalk u (p ++ q) w →
    ∃ v, R.IsWalk u p v ∧ R.IsWalk v q w
  | [], _, u, _, h => ⟨u, rfl, h⟩
  | _ :: p, q, _, _, h => by
    obtain ⟨v, h1, h2⟩ := isWalk_split p q h.2
    exact ⟨v, ⟨h.1, h1⟩, h2⟩

/-- A walk has a walk between the same ends, without a repeated dart, among its darts. -/
theorem exists_nodup_walk : ∀ (q : List D) {u w : R.Vertex}, R.IsWalk u q w →
    ∃ q', R.IsWalk u q' w ∧ q'.Nodup ∧ q' ⊆ q
  | [], _, _, h => ⟨[], h, List.nodup_nil, List.Subset.refl _⟩
  | x :: q, u, w, h => by
    obtain ⟨q', h1, h2, h3⟩ := exists_nodup_walk q h.2
    by_cases hx : x ∈ q'
    · obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hx
      obtain ⟨v, -, h4⟩ := isWalk_split l1 (x :: l2) h1
      refine ⟨x :: l2, ⟨h.1, h4.2⟩, (List.nodup_append.1 h2).2.1, fun z hz => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h3 (List.mem_append_right _ (List.mem_cons_of_mem _ hz)))
    · exact ⟨x :: q', ⟨h.1, h1⟩, List.nodup_cons.2 ⟨hx, h2⟩, List.cons_subset_cons _ h3⟩

end Walks

/-! ### Capped lengths -/

section Cap

variable {W : Type} {adj : W → W → Prop}

open Classical in
/-- The lengths `ℓ`, with `M` where there is no arc. -/
noncomputable def capLen (ℓ : W → W → ℕ∞) (M : ℕ) (a b : W) : ℕ := if ℓ a b = ⊤ then M else (ℓ a b).toNat

theorem capLen_cases (ℓ : W → W → ℕ∞) (M : ℕ) (a b : W) :
    (ℓ a b = ⊤ ∧ capLen ℓ M a b = M) ∨ lenOf (capLen ℓ M) a b = lenTop ℓ a b := by
  by_cases h : ℓ a b = ⊤
  · exact Or.inl ⟨h, if_pos h⟩
  · right
    have h1 : capLen ℓ M a b = (ℓ a b).toNat := if_neg h
    show ((capLen ℓ M a b : ℕ) : ℝ≥0∞) = ((ℓ a b : ℕ∞) : ℝ≥0∞)
    rw [h1]
    conv_rhs => rw [← ENat.coe_toNat h]
    simp

theorem wt_cap_le (ℓ : W → W → ℕ∞) (M : ℕ) : ∀ {a b : W} (p : Walk adj a b),
    p.wt (lenOf (capLen ℓ M)) ≤ p.wt (lenTop ℓ)
  | _, _, .nil _ => le_rfl
  | a, _, @Walk.cons _ _ _ c _ _ p => by
    rw [Walk.wt_cons, Walk.wt_cons]
    refine add_le_add ?_ (wt_cap_le ℓ M p)
    rcases capLen_cases ℓ M a c with ⟨h1, -⟩ | h1
    · simp [lenTop, h1]
    · exact h1.le

theorem wt_cap_cases (ℓ : W → W → ℕ∞) (M : ℕ) : ∀ {a b : W} (p : Walk adj a b),
    p.wt (lenOf (capLen ℓ M)) = p.wt (lenTop ℓ) ∨ (M : ℝ≥0∞) ≤ p.wt (lenOf (capLen ℓ M))
  | _, _, .nil _ => Or.inl rfl
  | a, _, @Walk.cons _ _ _ c _ _ p => by
    rw [Walk.wt_cons, Walk.wt_cons]
    rcases capLen_cases ℓ M a c with ⟨-, h1⟩ | h1
    · right
      exact le_add_right (by simp [lenOf, h1])
    · rcases wt_cap_cases ℓ M p with h2 | h2
      · left
        rw [h1, h2]
      · right
        exact le_add_left h2

/-- **Lemma D1 (heavy pairs do not matter).** A distance below `M` does not change when the missing arcs get
length `M`. -/
theorem dist_cap (ℓ : W → W → ℕ∞) (M : ℕ) (a b : W) (h : dist adj (lenTop ℓ) Set.univ a b < M) :
    dist adj (lenOf (capLen ℓ M)) Set.univ a b = dist adj (lenTop ℓ) Set.univ a b := by
  unfold dist at h ⊢
  refine le_antisymm (iInf₂_mono fun p _ => wt_cap_le ℓ M p) (le_iInf₂ fun p hp => ?_)
  rcases wt_cap_cases ℓ M p with h1 | h1
  · rw [h1]
    exact iInf₂_le p hp
  · exact h.le.trans h1

/-- The distance from a virtual source with one offset `0` is the distance from that node. -/
theorem dsrcTop_single [Fintype W] [DecidableEq W] (M : Net W) (ℓ : W → W → ℕ∞) (c v : W) :
    M.dsrcTop ℓ (fun a => if a = c then 0 else ⊤) v = dist M.G.Adj (lenTop ℓ) Set.univ c v := by
  unfold Net.dsrcTop dsrc
  apply le_antisymm
  · refine (iInf_le _ c).trans ?_
    simp [offTop]
  · refine le_iInf fun a => ?_
    by_cases ha : a = c
    · subst ha
      simp [offTop]
    · simp [offTop, ha]

end Cap

namespace Net

variable {V : Type} [Fintype V] [DecidableEq V] (N : Net V)

/-! ### The dual map as a plane -/

/-- The dual map as a plane: the dart `x` is the dual arc from the face of its corner, `tail x`, to `head x`. -/
def dualPlane (σ : N.G.Dart → ℤ) (hσ : ∀ x, σ x.symm = -σ x) : Plane N.G.Dart N.toRot.dual.Vertex where
  rev := SimpleGraph.Dart.symm
  rgt := N.toRot.dual.tail
  σ := σ
  rev_rev := SimpleGraph.Dart.symm_symm
  σ_rev := hσ

/-- The chains of the plane are the walks of the dual map. -/
theorem chain_iff_isWalk (σ : N.G.Dart → ℤ) (hσ : ∀ x, σ x.symm = -σ x) (Q : List N.G.Dart)
    (u v : N.toRot.dual.Vertex) : (N.dualPlane σ hσ).Chain Q u v ↔ N.toRot.dual.IsWalk u Q v := by
  induction Q generalizing u with
  | nil => rw [Plane.chain_nil]; rfl
  | cons x Q ih => rw [Plane.chain_cons, ih]; rfl

/-- The costs of the darts, as integers. -/
def costZ (g : V → V → ℕ) (x : N.G.Dart) : ℤ := (g x.fst x.snd : ℤ)

/-- One more than the sum of all costs. -/
def capM (g : V → V → ℕ) : ℕ := 1 + ∑ x : N.G.Dart, g x.fst x.snd

variable {N}

theorem rot_iter_fst (i : ℕ) (x : N.G.Dart) : ((⇑N.rotPerm)^[i] x).fst = x.fst := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', rotPerm_fst, ih]

/-! ### The sign of a path -/

theorem RPath.a_ne_symm (R : N.RPath) {j k : ℕ} (hj : j < R.L) (hk : k < R.L) : R.a k ≠ (R.a j).symm := by
  intro e
  have h1 : R.v (k + 1) = R.v j := by
    rw [← R.fst k hk, e]
    exact R.snd j hj
  have h2 : R.v k = R.v (j + 1) := by
    rw [← R.snd k hk, e]
    exact R.fst j hj
  have := R.inj _ _ (by omega) (by omega) h1
  have := R.inj _ _ (by omega) (by omega) h2
  omega

open Classical in
/-- The sign of a dart: `1` along the path, `-1` against it, `0` otherwise. -/
noncomputable def RPath.sig (R : N.RPath) (x : N.G.Dart) : ℤ :=
  if ∃ k, k < R.L ∧ x = (R.a k).symm then 1 else if ∃ k, k < R.L ∧ x = R.a k then -1 else 0

theorem RPath.sig_symm (R : N.RPath) (x : N.G.Dart) : R.sig x.symm = -R.sig x := by
  unfold RPath.sig
  by_cases h1 : ∃ k, k < R.L ∧ x = (R.a k).symm
  · obtain ⟨k, hk, rfl⟩ := h1
    have h2 : ¬ ∃ j, j < R.L ∧ (R.a k).symm.symm = (R.a j).symm := by
      rintro ⟨j, hj, e⟩
      rw [SimpleGraph.Dart.symm_symm] at e
      exact R.a_ne_symm hj hk e
    have h3 : ∃ j, j < R.L ∧ (R.a k).symm.symm = R.a j := ⟨k, hk, SimpleGraph.Dart.symm_symm _⟩
    have h4 : ∃ j, j < R.L ∧ (R.a k).symm = (R.a j).symm := ⟨k, hk, rfl⟩
    rw [if_neg h2, if_pos h3, if_pos h4]
  · by_cases h2 : ∃ k, k < R.L ∧ x = R.a k
    · obtain ⟨k, hk, rfl⟩ := h2
      have h3 : ∃ j, j < R.L ∧ (R.a k).symm = (R.a j).symm := ⟨k, hk, rfl⟩
      rw [if_pos h3, if_neg h1, if_pos ⟨k, hk, rfl⟩]
      norm_num
    · have h3 : ¬ ∃ j, j < R.L ∧ x.symm = (R.a j).symm := by
        rintro ⟨j, hj, e⟩
        exact h2 ⟨j, hj, SimpleGraph.Dart.symm_involutive.injective e⟩
      have h4 : ¬ ∃ j, j < R.L ∧ x.symm = R.a j := by
        rintro ⟨j, hj, e⟩
        exact h1 ⟨j, hj, by rw [← e, SimpleGraph.Dart.symm_symm]⟩
      rw [if_neg h3, if_neg h4, if_neg h1, if_neg h2]
      norm_num

theorem RPath.sig_ne_zero (R : N.RPath) {x : N.G.Dart} (h : R.sig x ≠ 0) :
    ∃ k, k < R.L ∧ (x = R.a k ∨ x = (R.a k).symm) := by
  unfold RPath.sig at h
  by_cases h1 : ∃ k, k < R.L ∧ x = (R.a k).symm
  · obtain ⟨k, hk, e⟩ := h1
    exact ⟨k, hk, Or.inr e⟩
  · by_cases h2 : ∃ k, k < R.L ∧ x = R.a k
    · obtain ⟨k, hk, e⟩ := h2
      exact ⟨k, hk, Or.inl e⟩
    · rw [if_neg h1, if_neg h2] at h
      exact absurd rfl h

theorem RPath.sig_a_symm (R : N.RPath) {k : ℕ} (hk : k < R.L) : R.sig (R.a k).symm = 1 := by
  unfold RPath.sig
  rw [if_pos ⟨k, hk, rfl⟩]

theorem RPath.sig_a (R : N.RPath) {k : ℕ} (hk : k < R.L) : R.sig (R.a k) = -1 := by
  have := R.sig_symm (R.a k).symm
  rw [SimpleGraph.Dart.symm_symm, R.sig_a_symm hk] at this
  exact this

/-- The darts with `σ ≠ 0` at the vertex `v (k + 1)` are the dart back along the path and the dart on along it. -/
theorem RPath.sig_at (R : N.RPath) {k : ℕ} (hk : k < R.L) {x : N.G.Dart} (hx : x.fst = R.v (k + 1))
    (h : R.sig x ≠ 0) : x = R.a k ∨ (k + 1 < R.L ∧ x = (R.a (k + 1)).symm) := by
  obtain ⟨j, hj, e | e⟩ := R.sig_ne_zero h
  · rw [e, R.fst j hj] at hx
    have := R.inj _ _ (by omega) (by omega) hx
    obtain rfl : j = k := by omega
    exact Or.inl e
  · have hx' : R.v j = R.v (k + 1) := by
      rw [← R.snd j hj, ← hx, e]
      rfl
    have := R.inj _ _ (by omega) (by omega) hx'
    subst this
    exact Or.inr ⟨hj, e⟩

/-- The dual map with the sign of the path. -/
noncomputable def RPath.plane (R : N.RPath) : Plane N.G.Dart N.toRot.dual.Vertex := N.dualPlane R.sig R.sig_symm

theorem RPath.gchain_iff (R : N.RPath) (f g : N.toRot.dual.Vertex) (Q : List N.G.Dart) :
    R.plane.GChain f g Q ↔ N.toRot.dual.IsWalk f Q g ∧ ∀ e ∈ Q, R.sig e = 0 :=
  and_congr (N.chain_iff_isWalk R.sig R.sig_symm Q f g) Iff.rfl

/-! ### `Γ` joins the portal faces -/

/-- Two faces are joined in `Γ`, in both directions. -/
def RPath.Jn (R : N.RPath) (f g : N.toRot.dual.Vertex) : Prop :=
  (∃ Q, R.plane.GChain f g Q) ∧ ∃ Q, R.plane.GChain g f Q

theorem RPath.jn_refl (R : N.RPath) (f : N.toRot.dual.Vertex) : R.Jn f f :=
  ⟨⟨[], (R.gchain_iff _ _ _).2 ⟨rfl, by simp⟩⟩, ⟨[], (R.gchain_iff _ _ _).2 ⟨rfl, by simp⟩⟩⟩

theorem RPath.Jn.symm {R : N.RPath} {f g : N.toRot.dual.Vertex} (h : R.Jn f g) : R.Jn g f := ⟨h.2, h.1⟩

theorem RPath.gchain_trans (R : N.RPath) {f g h : N.toRot.dual.Vertex} {Q₁ Q₂ : List N.G.Dart}
    (h₁ : R.plane.GChain f g Q₁) (h₂ : R.plane.GChain g h Q₂) : R.plane.GChain f h (Q₁ ++ Q₂) := by
  rw [R.gchain_iff] at h₁ h₂ ⊢
  exact ⟨h₁.1.append h₂.1, fun e he => (List.mem_append.1 he).elim (h₁.2 e) (h₂.2 e)⟩

theorem RPath.Jn.trans {R : N.RPath} {f g h : N.toRot.dual.Vertex} (h₁ : R.Jn f g) (h₂ : R.Jn g h) :
    R.Jn f h := by
  obtain ⟨⟨Q₁, a₁⟩, ⟨Q₁', b₁⟩⟩ := h₁
  obtain ⟨⟨Q₂, a₂⟩, ⟨Q₂', b₂⟩⟩ := h₂
  exact ⟨⟨_, R.gchain_trans a₁ a₂⟩, ⟨_, R.gchain_trans b₂ b₁⟩⟩

/-- The faces of the corners before and after a dart with `σ = 0` are joined. -/
theorem RPath.jn_rot (R : N.RPath) (x : N.G.Dart) (h : R.sig (N.rotPerm x) = 0) :
    R.Jn (N.toRot.dual.tail x) (N.toRot.dual.tail (N.rotPerm x)) := by
  have hh : N.toRot.dual.head (N.rotPerm x) = N.toRot.dual.tail x := by
    rw [dualHead_eq, Equiv.symm_apply_apply]
  refine ⟨⟨[(N.rotPerm x).symm], (R.gchain_iff _ _ _).2 ⟨⟨hh, N.toRot.dual.head_rev (N.rotPerm x)⟩, ?_⟩⟩,
    ⟨[N.rotPerm x], (R.gchain_iff _ _ _).2 ⟨⟨rfl, hh⟩, ?_⟩⟩⟩
  · intro e he
    rw [List.mem_singleton.1 he, R.sig_symm, h, neg_zero]
  · intro e he
    rw [List.mem_singleton.1 he, h]

theorem RPath.jn_iter (R : N.RPath) (x : N.G.Dart) : ∀ j : ℕ,
    (∀ i, 1 ≤ i → i ≤ j → R.sig ((⇑N.rotPerm)^[i] x) = 0) →
    R.Jn (N.toRot.dual.tail x) (N.toRot.dual.tail ((⇑N.rotPerm)^[j] x))
  | 0, _ => R.jn_refl _
  | j + 1, h => by
    have h1 := R.jn_iter x j fun i hi hij => h i hi (by omega)
    have h0 := h (j + 1) (by omega) le_rfl
    rw [Function.iterate_succ_apply'] at h0 ⊢
    exact h1.trans (R.jn_rot _ h0)

/-- **Rotating around a vertex.** If `x` and `y` are darts at one vertex, and all darts with `σ ≠ 0` at that
vertex are `x` or `y`, then the face of the corner of `x` and the face of the corner before `y` are joined. -/
theorem RPath.jn_vertex (R : N.RPath) {x y : N.G.Dart} (hxy : x.fst = y.fst)
    (h : ∀ z : N.G.Dart, z.fst = x.fst → R.sig z ≠ 0 → z = x ∨ z = y) :
    R.Jn (N.toRot.dual.tail x) (N.toRot.dual.tail (N.rotPerm.symm y)) := by
  classical
  have hex : ∃ m, 1 ≤ m ∧ (⇑N.rotPerm)^[m] x = y := by
    have h1 : FourColor.fconnect (⇑N.rotPerm) (N.rotPerm x) y :=
      (N.toRot.tail_eq_iff _ _).1 (N.tail_eq_iff.2 (show (N.rotPerm x).fst = y.fst from hxy))
    obtain ⟨n, hn⟩ := FourColor.fconnect_iff_iterate.1 h1
    exact ⟨n + 1, by omega, by rw [Function.iterate_succ_apply]; exact hn⟩
  obtain ⟨m, hm1, hm, hmin⟩ : ∃ m, 1 ≤ m ∧ (⇑N.rotPerm)^[m] x = y ∧
      ∀ i, i < m → ¬ (1 ≤ i ∧ (⇑N.rotPerm)^[i] x = y) :=
    ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun i hi => Nat.find_min hex hi⟩
  have hz : ∀ i, 1 ≤ i → i ≤ m - 1 → R.sig ((⇑N.rotPerm)^[i] x) = 0 := by
    intro i hi him
    by_contra hne
    rcases h _ (rot_iter_fst i x) hne with e | e
    · refine hmin (m - i) (by omega) ⟨by omega, ?_⟩
      have h2 : (⇑N.rotPerm)^[m - i + i] x = y := by
        rw [Nat.sub_add_cancel (by omega)]
        exact hm
      rwa [Function.iterate_add_apply, e] at h2
    · exact hmin i (by omega) ⟨hi, e⟩
  have hj := R.jn_iter x (m - 1) hz
  have he : (⇑N.rotPerm)^[m - 1] x = N.rotPerm.symm y := by
    rw [Equiv.eq_symm_apply, ← Function.iterate_succ_apply' (⇑N.rotPerm) (m - 1) x,
      show (m - 1).succ = m by omega]
    exact hm
  rwa [he] at hj

theorem RPath.jn_a (R : N.RPath) {k : ℕ} (hk : k + 1 < R.L) :
    R.Jn (N.toRot.dual.tail (R.a k)) (N.toRot.dual.tail (R.a (k + 1))) := by
  have h := R.jn_vertex (x := R.a k) (y := (R.a (k + 1)).symm)
    (by rw [R.fst k (by omega)]; exact (R.snd (k + 1) hk).symm) fun z hz hs => by
      rcases R.sig_at (k := k) (by omega) (hz.trans (R.fst k (by omega))) hs with e | ⟨-, e⟩
      exacts [Or.inl e, Or.inr e]
  rw [← dualHead_eq] at h
  exact (N.toRot.dual.head_rev (R.a (k + 1))) ▸ h

theorem RPath.jn_b (R : N.RPath) {k : ℕ} (hk : k + 1 < R.L) :
    R.Jn (N.toRot.dual.tail (R.a (k + 1)).symm) (N.toRot.dual.tail (R.a k).symm) := by
  have h := R.jn_vertex (x := (R.a (k + 1)).symm) (y := R.a k)
    (show (R.a (k + 1)).snd = (R.a k).fst by rw [R.snd (k + 1) hk, R.fst k (by omega)]) fun z hz hs => by
      have hz' : z.fst = R.v (k + 1) := hz.trans (R.snd (k + 1) hk)
      rcases R.sig_at (k := k) (by omega) hz' hs with e | ⟨-, e⟩
      exacts [Or.inr e, Or.inl e]
  rw [← dualHead_eq] at h
  exact h

theorem RPath.jn_last (R : N.RPath) (hL : 1 ≤ R.L) :
    R.Jn (N.toRot.dual.tail (R.a (R.L - 1))) (N.toRot.dual.tail (R.a (R.L - 1)).symm) := by
  have h := R.jn_vertex (x := R.a (R.L - 1)) (y := R.a (R.L - 1)) rfl fun z hz hs => by
    have hz' : z.fst = R.v (R.L - 1 + 1) := hz.trans (R.fst _ (by omega))
    rcases R.sig_at (k := R.L - 1) (by omega) hz' hs with e | ⟨h, -⟩
    · exact Or.inl e
    · omega
  rw [← dualHead_eq] at h
  exact h

theorem RPath.jn_a_last (R : N.RPath) : ∀ d k : ℕ, k + d + 1 = R.L →
    R.Jn (N.toRot.dual.tail (R.a k)) (N.toRot.dual.tail (R.a (R.L - 1)))
  | 0, k, h => by
    have : k = R.L - 1 := by omega
    rw [this]
    exact R.jn_refl _
  | d + 1, k, h => (R.jn_a (by omega)).trans (R.jn_a_last d (k + 1) (by omega))

theorem RPath.jn_b_last (R : N.RPath) : ∀ d k : ℕ, k + d + 1 = R.L →
    R.Jn (N.toRot.dual.tail (R.a k).symm) (N.toRot.dual.tail (R.a (R.L - 1)).symm)
  | 0, k, h => by
    have : k = R.L - 1 := by omega
    rw [this]
    exact R.jn_refl _
  | d + 1, k, h => (R.jn_b (k := k) (by omega)).symm.trans (R.jn_b_last d (k + 1) (by omega))

open Classical in
/-- The portal faces: the two faces beside every edge of the path. -/
noncomputable def RPath.portals (R : N.RPath) : Finset N.toRot.dual.Vertex :=
  (Finset.range R.L).image (fun k => N.toRot.dual.tail (R.a k)) ∪
    (Finset.range R.L).image (fun k => N.toRot.dual.tail (R.a k).symm)

theorem RPath.mem_portals (R : N.RPath) {f : N.toRot.dual.Vertex} : f ∈ R.portals ↔
    ∃ k, k < R.L ∧ (f = N.toRot.dual.tail (R.a k) ∨ f = N.toRot.dual.tail (R.a k).symm) := by
  unfold RPath.portals
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact ⟨k, hk, Or.inl rfl⟩
    · exact ⟨k, hk, Or.inr rfl⟩
  · rintro ⟨k, hk, rfl | rfl⟩
    · exact Or.inl ⟨k, hk, rfl⟩
    · exact Or.inr ⟨k, hk, rfl⟩

/-- **Lemma D2.** `Γ` joins any two portal faces. -/
theorem RPath.gamma_join (R : N.RPath) (hL : 1 ≤ R.L) :
    ∀ u ∈ R.portals, ∀ v ∈ R.portals, ∃ Q, R.plane.GChain u v Q := by
  have key : ∀ u ∈ R.portals, R.Jn u (N.toRot.dual.tail (R.a (R.L - 1))) := by
    intro u hu
    obtain ⟨k, hk, rfl | rfl⟩ := R.mem_portals.1 hu
    · exact R.jn_a_last (R.L - 1 - k) k (by omega)
    · exact (R.jn_b_last (R.L - 1 - k) k (by omega)).trans (R.jn_last hL).symm
  intro u hu v hv
  exact ((key u hu).trans (key v hv).symm).1

/-- The portal faces hold both faces of every dart with `σ ≠ 0`: the hypothesis `hRP` of `Plane.pass_le`. -/
theorem RPath.hRP (R : N.RPath) :
    ∀ e, R.plane.σ e ≠ 0 → R.plane.rgt e ∈ R.portals ∧ R.plane.lft e ∈ R.portals := by
  intro e he
  obtain ⟨k, hk, rfl | rfl⟩ := R.sig_ne_zero he
  · exact ⟨R.mem_portals.2 ⟨k, hk, Or.inl rfl⟩, R.mem_portals.2 ⟨k, hk, Or.inr rfl⟩⟩
  · refine ⟨R.mem_portals.2 ⟨k, hk, Or.inr rfl⟩, R.mem_portals.2 ⟨k, hk, Or.inl ?_⟩⟩
    show N.toRot.dual.tail (R.a k).symm.symm = _
    rw [SimpleGraph.Dart.symm_symm]

theorem RPath.portals_nonempty (R : N.RPath) (hL : 1 ≤ R.L) : R.portals.Nonempty :=
  ⟨_, R.mem_portals.2 ⟨0, hL, Or.inl rfl⟩⟩

/-- **The least costs of the portal system.** For costs that are nonnegative on `Γ`, the least costs of chains
of `Γ` between the portal faces satisfy `DistOK`. -/
theorem RPath.distOK (R : N.RPath) (hL : 1 ≤ R.L) {C : N.G.Dart → ℤ} (hC : ∀ e, R.sig e = 0 → 0 ≤ C e) :
    R.plane.DistOK C R.portals (R.plane.least C) :=
  R.plane.distOK_least hC R.portals (R.gamma_join hL)

/-- **Part 1 of the Step Lemma on the dual map.** With the least costs of `Γ` between the portal faces, the filled
potentials of a solution of the portal system give a flow below `9 C`. -/
theorem RPath.pass_le (R : N.RPath) (hL : 1 ≤ R.L) {C : N.G.Dart → ℤ} (hC : ∀ e, R.sig e = 0 → 0 ≤ C e)
    (b : N.toRot.dual.Vertex → N.toRot.dual.Vertex → ℤ) (ψ : N.toRot.dual.Vertex → ℤ) (J : ℤ)
    (hb : ∀ u ∈ R.portals, ∀ v ∈ R.portals, b u v ≤ 9 * R.plane.least C u v)
    (hψ : R.plane.Sys R.portals C b J ψ) (e : N.G.Dart) :
    flow R.plane (fill R.portals (R.portals_nonempty hL) ψ fun u v => 9 * R.plane.least C u v) J e ≤ 9 * C e :=
  R.plane.pass_le R.portals (R.portals_nonempty hL) R.hRP C _ b ψ J (R.distOK hL hC) hb hψ e

/-- The least cost between two portal faces is nonnegative and at most the sum of all costs. -/
theorem RPath.least_bounds (R : N.RPath) (hL : 1 ≤ R.L) (g : V → V → ℕ) {u v : N.toRot.dual.Vertex}
    (hu : u ∈ R.portals) (hv : v ∈ R.portals) :
    0 ≤ R.plane.least (N.costZ g) u v ∧ R.plane.least (N.costZ g) u v < N.capM g := by
  classical
  have hC : ∀ e, R.plane.σ e = 0 → 0 ≤ N.costZ g e := fun _ _ => Int.natCast_nonneg _
  obtain ⟨Q₀, hQ₀⟩ := R.gamma_join hL u hu v hv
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

/-! ### Distances between portal corners -/

open Classical in
/-- The costs with `M = capM g` on the pairs of the path, in both directions. -/
noncomputable def RPath.heavy (R : N.RPath) (g : V → V → ℕ) (u w : V) : ℕ :=
  if ∃ k, k < R.L ∧ ((u = R.v k ∧ w = R.v (k + 1)) ∨ (u = R.v (k + 1) ∧ w = R.v k)) then N.capM g else g u w

theorem RPath.heavy_of_sig_zero (R : N.RPath) (g : V → V → ℕ) {x : N.G.Dart} (h : R.sig x = 0) :
    R.heavy g x.fst x.snd = g x.fst x.snd := by
  unfold RPath.heavy
  refine if_neg ?_
  rintro ⟨k, hk, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · have e : x = (R.a k).symm :=
      SimpleGraph.Dart.ext _ _ (Prod.ext (h1.trans (R.snd k hk).symm) (h2.trans (R.fst k hk).symm))
    rw [e, R.sig_a_symm hk] at h
    exact absurd h (by norm_num)
  · have e : x = R.a k :=
      SimpleGraph.Dart.ext _ _ (Prod.ext (h1.trans (R.fst k hk).symm) (h2.trans (R.snd k hk).symm))
    rw [e, R.sig_a hk] at h
    exact absurd h (by norm_num)

theorem RPath.heavy_of_sig_ne (R : N.RPath) (g : V → V → ℕ) {x : N.G.Dart} (h : R.sig x ≠ 0) :
    R.heavy g x.fst x.snd = N.capM g := by
  unfold RPath.heavy
  refine if_pos ?_
  obtain ⟨k, hk, rfl | rfl⟩ := R.sig_ne_zero h
  · exact ⟨k, hk, Or.inr ⟨R.fst k hk, R.snd k hk⟩⟩
  · exact ⟨k, hk, Or.inl ⟨R.snd k hk, R.fst k hk⟩⟩

/-- **Lemma D3.** Let `M = 1 + Σ g`, and let the lengths of the dual network be those of the costs `g` with `M` on
the pairs of the path and on all pairs without an arc. Then the distance between the corners of two darts whose
faces are portal faces is the least cost of a chain of `Γ` between the two faces, and is less than `M`. -/
theorem RPath.dist_portal (R : N.RPath) (hL : 1 ≤ R.L) (g : V → V → ℕ) {W : Type} [Fintype W] [DecidableEq W]
    (e : V × V × Kind ≃ W) {x₀ y : N.G.Dart} (hx : N.toRot.dual.tail x₀ ∈ R.portals)
    (hy : N.toRot.dual.tail y ∈ R.portals) :
    ∃ d : ℕ, R.plane.least (N.costZ g) (N.toRot.dual.tail x₀) (N.toRot.dual.tail y) = d ∧ d < N.capM g ∧
      dist (dualNet N e).G.Adj (lenOf (capLen (dualLen e (R.heavy g)) (N.capM g))) Set.univ
        (idx N e corner x₀) (idx N e corner y) = (d : ℝ≥0∞) := by
  have hC : ∀ e, R.plane.σ e = 0 → 0 ≤ N.costZ g e := fun _ _ => Int.natCast_nonneg _
  obtain ⟨h0, hlt⟩ := R.least_bounds hL g hx hy
  obtain ⟨d, hd⟩ : ∃ d : ℕ, R.plane.least (N.costZ g) (N.toRot.dual.tail x₀) (N.toRot.dual.tail y) = d :=
    ⟨_, (Int.toNat_of_nonneg h0).symm⟩
  rw [hd] at hlt
  have hlt' : d < N.capM g := by exact_mod_cast hlt
  obtain ⟨Q₀, hQ₀⟩ := R.gamma_join hL _ hx _ hy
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

end Net

/-! ### An instance -/

/-- The side of a dart of the triangle: whether it runs along the cyclic order. -/
def triSide (d : triNet.G.Dart) : Bool := decide ((d.snd : ℕ) = ((d.fst : ℕ) + 1) % 3)

/-- The two faces beside the first edge of the path `0, 1, 2` of the triangle are different. -/
theorem tri_faces_ne :
    triNet.toRot.dual.tail (triPath.a 0) ≠ triNet.toRot.dual.tail (triPath.a 0).symm := by
  intro h
  have hinv : ∀ x, triSide (triNet.toRot.dual.rot x) = triSide x := by decide
  have h1 : FourColor.fconnect (⇑triNet.toRot.dual.rot) (triPath.a 0) (triPath.a 0).symm :=
    (triNet.toRot.dual.tail_eq_iff _ _).1 h
  obtain ⟨n, hn⟩ := FourColor.fconnect_iff_iterate.1 h1
  have hq : ∀ (n : ℕ) (x : triNet.G.Dart), triSide ((⇑triNet.toRot.dual.rot)^[n] x) = triSide x := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [Function.iterate_succ_apply, ih, hinv]
  have h2 := hq n (triPath.a 0)
  rw [hn] at h2
  have e1 : (triPath.a 0).fst = 1 := triPath.fst 0 (by decide)
  have e2 : (triPath.a 0).snd = 0 := triPath.snd 0 (by decide)
  simp [triSide, e1, e2] at h2

/-- **The hypotheses of `gamma_join`, `distOK` and `dist_portal` hold together, and the conclusion has content.**
On the triangle with the path `0, 1, 2` and cost `3` on every dart, the two faces beside the first edge are
different portal faces, the least cost between them in `Γ` is a number `d` with `3 ≤ d < M`, the least costs satisfy
`DistOK`, and `d` is the distance between the two corners in the dual network. -/
theorem triPath_dist :
    triPath.plane.DistOK (triNet.costZ fun _ _ => 3) triPath.portals
        (triPath.plane.least (triNet.costZ fun _ _ => 3)) ∧
      ∃ d : ℕ, 3 ≤ d ∧
        triPath.plane.least (triNet.costZ fun _ _ => 3) (triNet.toRot.dual.tail (triPath.a 0))
          (triNet.toRot.dual.tail (triPath.a 0).symm) = d ∧
        d < triNet.capM (fun _ _ => 3) ∧
        dist (dualNet triNet (Equiv.refl (Fin 3 × Fin 3 × Kind))).G.Adj
          (lenOf (capLen (dualLen (Equiv.refl _) (triPath.heavy fun _ _ => 3)) (triNet.capM fun _ _ => 3)))
          Set.univ (idx triNet (Equiv.refl _) corner (triPath.a 0))
          (idx triNet (Equiv.refl _) corner (triPath.a 0).symm) = (d : ℝ≥0∞) := by
  have hL : 1 ≤ triPath.L := by decide
  have hC : ∀ e, triPath.plane.σ e = 0 → 0 ≤ triNet.costZ (fun _ _ => 3) e := fun _ _ => Int.natCast_nonneg _
  have hx : triNet.toRot.dual.tail (triPath.a 0) ∈ triPath.portals :=
    triPath.mem_portals.2 ⟨0, hL, Or.inl rfl⟩
  have hy : triNet.toRot.dual.tail (triPath.a 0).symm ∈ triPath.portals :=
    triPath.mem_portals.2 ⟨0, hL, Or.inr rfl⟩
  refine ⟨triPath.distOK hL hC, ?_⟩
  obtain ⟨d, h1, h2, h3⟩ := triPath.dist_portal hL (fun _ _ => 3) (Equiv.refl (Fin 3 × Fin 3 × Kind)) hx hy
  refine ⟨d, ?_, h1, h2, h3⟩
  obtain ⟨Q₀, hQ₀⟩ := triPath.gamma_join hL _ hx _ hy
  obtain ⟨⟨Q, hQ, hs⟩, -⟩ := triPath.plane.least_spec hC hQ₀
  rw [h1] at hs
  have hne : Q ≠ [] := fun h => by
    rw [h] at hQ
    exact tri_faces_ne (hQ.1.2.2.2 rfl)
  obtain ⟨q, Q', rfl⟩ := List.exists_cons_of_ne_nil hne
  have h4 : (0 : ℤ) ≤ (Q'.map (triNet.costZ fun _ _ => 3)).sum :=
    sum_nonneg_of fun _ _ => Int.natCast_nonneg _
  have h5 : triNet.costZ (fun _ _ => 3) q = 3 := rfl
  simp only [List.map_cons, List.sum_cons, h5] at hs
  omega

end SsspFlow.Congest
