import SsspFlow.CutWeak
import SsspFlow.CutPathExists

/-!
# Cut duality, upper direction: every walk between the copies gives an `st`-cut

`H` is the network, `C` a cut path of its dual map `H.dual` with end corners `cs` at `s` and `ct`
at `t`, and `W` a walk of the cut `C.cut` from the copy `p_q^0` to the copy `p_q^1` of a vertex of
the path. The walk is a closed walk of the doubled map, so its signed dart counts are a circulation
there, and on a planar connected map a circulation is the difference of a potential that is constant
on the faces. The potential drops by one from `(cs, true)` to `(ct, true)`, its upper level set is
an `st`-set of the network, and every dart that leaves the set has its reverse on the walk.

* `sum_count_of_isWalk`: the walk count identity. For `q` constant on the vertices of a rotation
  system and a walk `W` from the tail of `xa` to the tail of `xb`, the sum of
  `q y * (count y W - count (rev y) W)` over all darts `y` is `q xa - q xb`.
* `exists_cut_le_walk`: for a planar connected dual and lengths `w` that agree on the two darts of
  an edge, a walk of the cut from `p_q^0` to `p_q^1` gives an `st`-set whose cut is at most the
  length of the walk.
* `le_lamD_of_isLeast`: hence the minimum `st`-cut is at most every `λ_q`.
* `le_lamD_instance`: the hypotheses of `le_lamD_of_isLeast` hold together on the one-edge map with
  unit lengths, where the minimum cut is positive.
-/

set_option autoImplicit false

namespace SsspFlow

open FourColor
open scoped ENNReal

noncomputable section

namespace RotSystem

section Walks

variable {Z : Type*} [Fintype Z] [DecidableEq Z] (M : RotSystem Z)

/-- A function that is invariant under the rotation is constant on the vertices. -/
theorem apply_eq_of_tail_eq {A : Type*} (q : Z → A) (hq : ∀ x, q (M.rot x) = q x) {x y : Z}
    (h : M.tail x = M.tail y) : q x = q y := by
  have hc : fconnect M.rot x y := (M.tail_eq_iff x y).1 h
  clear h
  induction hc with
  | refl => rfl
  | @tail a c _ hac ih =>
    obtain rfl : M.rot a = c := hac
    rw [ih, hq]

/-- **Walk count identity.** Let `q` be constant on the vertices and `W` a walk from the tail of
`xa` to the tail of `xb`. Then the sum of `q y * (count y W - count (rev y) W)` over all darts `y`
is `q xa - q xb`. -/
theorem sum_count_of_isWalk {A : Type*} [CommRing A] (q : Z → A) (hq : ∀ x, q (M.rot x) = q x)
    {W : List Z} {xa xb : Z} (h : M.IsWalk (M.tail xa) W (M.tail xb)) :
    ∑ y, q y * ((W.count y : A) - (W.count (M.rev y) : A)) = q xa - q xb := by
  induction W generalizing xa with
  | nil =>
    have h' : M.tail xa = M.tail xb := h
    simp [M.apply_eq_of_tail_eq q hq h']
  | cons x W ih =>
    obtain ⟨h1, h2⟩ := h
    have e1 : ∑ y, q y * (if x = y then (1 : A) else 0) = q x := by simp
    have e2 : ∑ y, q y * (if x = M.rev y then (1 : A) else 0) = q (M.rev x) := by
      rw [Finset.sum_eq_single (M.rev x)]
      · simp [M.rev_rev]
      · intro b _ hb
        rw [ite_eq_right, mul_zero]
        intro hx
        exact hb (by rw [hx, M.rev_rev])
      · intro hx
        exact absurd (Finset.mem_univ _) hx
    have key : ∀ y, q y * (((x :: W).count y : A) - ((x :: W).count (M.rev y) : A)) =
        q y * ((W.count y : A) - (W.count (M.rev y) : A)) +
          (q y * (if x = y then (1 : A) else 0) - q y * (if x = M.rev y then (1 : A) else 0)) := by
      intro y
      simp only [List.count_cons, beq_iff_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero]
      ring
    rw [Finset.sum_congr rfl fun y _ => key y, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ih (xa := M.rev x) h2, e1, e2, M.apply_eq_of_tail_eq q hq h1]
    ring

end Walks

namespace CutPath

variable {D : Type*} [Fintype D] [DecidableEq D] {R : RotSystem D} (C : R.CutPath)

/-- A walk of the cut is a walk of the doubled map. -/
theorem isWalk_double {W : List (D × Bool)} {z z' : D × Bool}
    (h : C.cut.IsWalk (C.cut.tail z) W (C.cut.tail z')) :
    R.double.IsWalk (R.double.tail z) W (R.double.tail z') := by
  induction W generalizing z with
  | nil =>
    exact (R.double.tail_eq_iff _ _).2 (C.fconnect_double_of_cut ((C.cut.tail_eq_iff z z').1 h))
  | cons y W ih =>
    obtain ⟨h1, h2⟩ := h
    exact ⟨(R.double.tail_eq_iff _ _).2 (C.fconnect_double_of_cut ((C.cut.tail_eq_iff y z).1 h1)),
      ih (z := C.cut.rev y) h2⟩

theorem cut_rot_nodeReturn (y : D × Bool) :
    C.cut.rot (R.double.nodeReturn C.Γ y) = R.double.rot y := by
  rw [R.double.split_rot_apply]
  exact congrArg _ (Equiv.symm_apply_apply (R.double.nodeReturn C.Γ) y)

/-- **Jumps of a potential across the cut.** Let `π` be a potential of `G` on the doubled map,
`π (rot⁻¹ y) - π y = G y`, and `f` constant on the vertices of the cut. Then the sum of `f * G` is
the sum of the jumps `π y - π (ν y)` of `π` across the corners of the cut, weighted with `f`, where
`ν` is the first return of the rotation to the corners. -/
theorem sum_mul_jump (π G : D × Bool → ℤ) (hπ : ∀ y, π (R.double.rot.symm y) - π y = G y)
    (f : D × Bool → ℤ) (hf : ∀ z, f (C.cut.rot z) = f z) :
    ∑ z, f z * G z = ∑ y, f (R.double.nodeReturn C.Γ y) * (π y - π (R.double.nodeReturn C.Γ y)) := by
  have h1 : ∑ y, f (R.double.nodeReturn C.Γ y) * π (R.double.nodeReturn C.Γ y) = ∑ z, f z * π z :=
    Equiv.sum_comp (R.double.nodeReturn C.Γ) fun z => f z * π z
  have h2 : ∑ y, f (R.double.nodeReturn C.Γ y) * π y = ∑ z, f z * π (R.double.rot.symm z) := by
    refine Eq.trans ?_ (Equiv.sum_comp R.double.rot fun z => f z * π (R.double.rot.symm z))
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Equiv.symm_apply_apply, ← C.cut_rot_nodeReturn y, hf]
  have h3 : ∀ z, f z * G z = f z * π (R.double.rot.symm z) - f z * π z := fun z => by
    rw [← hπ]
    ring
  simp only [h3, mul_sub, Finset.sum_sub_distrib, h1, h2]

variable (π G : D × Bool → ℤ) (hπ : ∀ y, π (R.double.rot.symm y) - π y = G y) {W : List (D × Bool)}
  {q : ℕ} (hq : q ≤ C.m) (hW : C.cut.IsWalk (C.cut.tail (C.k 0 q)) W (C.cut.tail (C.k 1 q)))
  (hG : ∀ z, G z = (W.count z : ℤ) - (W.count (R.double.rev z) : ℤ))

include hπ hq hW hG in
/-- For the signed counts `G` of a walk of the cut from `p_q^0` to `p_q^1`, a potential of `G`
jumps by one across the two corners at `p_q` and not at all across the corners at the other
vertices of the path. -/
theorem jump_k {j : ℕ} (hj : j ≤ C.m) : π (C.k 1 j) - π (C.k 0 j) = if q = j then 1 else 0 := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : D × Bool → ℤ,
      ∀ z, f z = if C.cut.tail z = C.cut.tail (C.k 0 j) then 1 else 0 := ⟨_, fun _ => rfl⟩
  have hfr : ∀ z, f (C.cut.rot z) = f z := fun z => by rw [hf, hf, C.cut.tail_rot]
  have hL : ∑ z, f z * G z = f (C.k 0 q) - f (C.k 1 q) := by
    simp only [hG]
    exact C.cut.sum_count_of_isWalk f hfr hW
  have hS : ∑ y, f (R.double.nodeReturn C.Γ y) * (π y - π (R.double.nodeReturn C.Γ y)) =
      π (C.k 1 j) - π (C.k 0 j) := by
    rw [Finset.sum_eq_single (C.k 1 j)]
    · rw [C.nodeReturn_k1 hj, hf, ite_eq_left rfl, one_mul]
    · intro y _ hy
      by_cases hyΓ : y ∈ C.Γ
      · have hν : R.double.nodeReturn C.Γ y ∈ C.Γ := (firstReturn_mem_iff _ _ _).2 hyΓ
        rw [hf, ite_eq_right, zero_mul]
        intro h
        have h' := C.cut_tail_inj hν (C.k_mem hj) h
        apply hy
        rw [← C.nodeReturn_inv_k0 hj, ← h']
        exact (Equiv.symm_apply_apply (R.double.nodeReturn C.Γ) y).symm
      · rw [(R.double.fixesOff_nodeReturn C.Γ) y hyΓ, sub_self, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h0 : f (C.k 0 q) = if q = j then 1 else 0 := by
    rw [hf]
    by_cases hqj : q = j
    · subst hqj
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right hqj, ite_eq_right]
      intro h
      exact hqj ((C.k_eq_iff hq hj).1 (C.cut_tail_inj (C.k_mem hq) (C.k_mem hj) h)).2
  have h1 : f (C.k 1 q) = 0 := by
    rw [hf, ite_eq_right]
    intro h
    have h' := ((C.k_eq_iff hq hj).1 (C.cut_tail_inj (C.k_mem hq) (C.k_mem hj) h)).1
    exact absurd h' (by decide)
  rw [← hS, ← C.sum_mul_jump π G hπ f hfr, hL, h0, h1, sub_zero]

include hπ hq hW hG in
/-- A face-constant potential of the signed counts of a walk of the cut from `p_q^0` to `p_q^1`
drops by one from the end corner `(cs, true)` to the end corner `(ct, true)`. -/
theorem potential_ends (hπf : ∀ x, π (R.double.facePerm x) = π x) :
    π (C.cs, true) = π (C.ct, true) + 1 := by
  have hstep : ∀ j, j < C.m → π (C.k 1 (j + 1)) = π (C.k 0 j) := fun j hj => by
    rw [k_one, C.k1_succ, ← R.double_face_false, hπf]
    simp [k0, hj]
  have hind : ∀ j, j ≤ C.m → π (C.k 1 0) = π (C.k 0 j) + if q ≤ j then 1 else 0 := by
    intro j
    induction j with
    | zero =>
      intro h0
      have h := C.jump_k π G hπ hq hW hG h0
      split_ifs at h ⊢ <;> omega
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := C.jump_k π G hπ hq hW hG hj
      rw [hstep j (by omega)] at h2
      split_ifs at h1 h2 ⊢ <;> omega
  have h := hind C.m le_rfl
  rw [ite_eq_left hq] at h
  simpa [k0, k1] using h

end CutPath

variable {E : Type*} [Fintype E] [DecidableEq E] {H : RotSystem E}

/-- **Every walk between the two copies gives a cut.** Let the dual map of `H` be planar and
connected, the lengths `w` agree on the two darts of an edge, and `C` be a cut path of the dual map
with end corners `cs` at `s` and `ct` at `t`. For a walk `W` of the cut from the copy `p_q^0` to
the copy `p_q^1` there is a vertex set that contains `s` and not `t` whose cut is at most the length
of `W`. -/
theorem exists_cut_le_walk (hR : H.dual.Planar) (hC : H.dual.Connected) (C : H.dual.CutPath)
    (w : E → ℕ) (hw : ∀ x, w (H.rev x) = w x) {q : ℕ} (hq : q ≤ C.m) {W : List (E × Bool)}
    (hW : C.cut.IsWalk (C.cut.tail (C.k 0 q)) W (C.cut.tail (C.k 1 q))) :
    ∃ S : Set H.Vertex, H.tail C.cs ∈ S ∧ H.tail C.ct ∉ S ∧
      H.cutVal w S ≤ ((W.map Prod.fst).map w).sum := by
  classical
  obtain ⟨G, hG⟩ : ∃ G : E × Bool → ℤ,
      ∀ z, G z = (W.count z : ℤ) - (W.count (H.dual.double.rev z) : ℤ) := ⟨_, fun _ => rfl⟩
  have hGrev : ∀ y, G (H.dual.double.rev y) = - G y := fun y => by
    rw [hG, hG, H.dual.double.rev_rev]
    ring
  have hclosed : H.dual.double.IsWalk (H.dual.double.tail (C.k 0 q)) W
      (H.dual.double.tail (C.k 0 q)) := by
    have h := C.isWalk_double hW
    rwa [show H.dual.double.tail (C.k 1 q) = H.dual.double.tail (C.k 0 q) from
      (H.dual.double.tail_eq_iff _ _).2 (C.fconnect_k hq)] at h
  have hGq : ∀ y, (G y : ℚ) = (W.count y : ℚ) - (W.count (H.dual.double.rev y) : ℚ) := fun y => by
    rw [hG, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  have hcons : ∀ f : E × Bool → ℚ, (∀ x, f (H.dual.double.rot x) = f x) →
      ∑ y, f y * (G y : ℚ) = 0 := by
    intro f hf
    have h := H.dual.double.sum_count_of_isWalk f hf hclosed
    rw [sub_self] at h
    simpa only [hGq] using h
  obtain ⟨π, hπ1, hπ⟩ := H.dual.double.exists_face_potential (H.dual.double_planar hR hC)
    (H.dual.double_connected hC) G hGrev hcons
  have hπf : ∀ x, π (H.dual.double.facePerm x) = π x := hπ1
  have hends := C.potential_ends π G hπ hq hW hG hπf
  have hconst : ∀ d d', H.tail d = H.tail d' → π (d, true) = π (d', true) := by
    intro d d' h
    rw [← H.dual_faceOf_eq_iff, faceOf_eq_iff] at h
    have h' : fconnect H.dual.facePerm d d' := (fconnect_congr H.dual.facePerm_apply).2 h
    clear h
    induction h' with
    | refl => rfl
    | @tail a c _ hac ih =>
      obtain rfl : H.dual.facePerm a = c := hac
      exact ih.trans (hπf (a, true)).symm
  obtain ⟨S, hS⟩ : ∃ S : Set H.Vertex,
      ∀ u, u ∈ S ↔ ∀ d, H.tail d = u → π (C.cs, true) ≤ π (d, true) :=
    ⟨{u | ∀ d, H.tail d = u → π (C.cs, true) ≤ π (d, true)}, fun _ => Iff.rfl⟩
  refine ⟨S, (hS _).2 fun d hd => (hconst _ _ hd.symm).le, fun h => ?_, ?_⟩
  · have := (hS _).1 h C.ct rfl
    omega
  have hmem : ∀ x ∈ H.cutDarts S, H.rev x ∈ W.map Prod.fst := by
    intro x hx
    rw [cutDarts, Finset.mem_filter] at hx
    obtain ⟨-, hx1, hx2⟩ := hx
    have a1 : π (C.cs, true) ≤ π (x, true) := (hS _).1 hx1 x rfl
    have a2 : π (H.rev x, true) < π (C.cs, true) := by
      by_contra hlt
      exact hx2 ((hS _).2 fun d hd => (not_lt.1 hlt).trans (hconst (H.rev x) d hd.symm).le)
    have b1 : π (x, false) - π (x, true) = G (x, true) := hπ (x, true)
    have b2 : π (H.rev x, false) - π (H.rev x, true) = G (H.rev x, true) := hπ (H.rev x, true)
    have b3 : π (H.rev x, false) = π (x, false) := hπf (x, false)
    have c1 : H.dual.double.rev (x, true) = (H.rev x, false) := rfl
    have c2 : H.dual.double.rev (H.rev x, true) = (x, false) := by
      rw [RotSystem.double_rev, dual_rev, H.rev_rev]
      rfl
    rw [hG, c1] at b1
    rw [hG, c2] at b2
    have hpos : 0 < W.count (H.rev x, true) + W.count (H.rev x, false) := by omega
    rcases Nat.add_pos_iff_pos_or_pos.1 hpos with h | h
    · exact List.mem_map.2 ⟨_, List.count_pos_iff.1 h, rfl⟩
    · exact List.mem_map.2 ⟨_, List.count_pos_iff.1 h, rfl⟩
  calc H.cutVal w S = ∑ x ∈ H.cutDarts S, w (H.rev x) :=
        Finset.sum_congr rfl fun x _ => (hw x).symm
    _ = ∑ y ∈ (H.cutDarts S).image H.rev, w y :=
        (Finset.sum_image fun a _ b _ h => by
          have h' := congrArg H.rev h
          rwa [H.rev_rev, H.rev_rev] at h').symm
    _ ≤ ∑ y ∈ (W.map Prod.fst).toFinset, w y :=
        Finset.sum_le_sum_of_subset fun y hy => by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
          exact List.mem_toFinset.2 (hmem x hx)
    _ ≤ ((W.map Prod.fst).map w).sum := by
        rw [Finset.sum_list_map_count]
        refine Finset.sum_le_sum fun y hy => ?_
        rw [smul_eq_mul]
        exact Nat.le_mul_of_pos_left _ (List.count_pos_iff.2 (List.mem_toFinset.1 hy))

/-- **Cut duality, upper direction.** Let the dual map of `H` be planar and connected, the lengths
`w` agree on the two darts of an edge, and `C` be a cut path of the dual map with end corners `cs`
at `s` and `ct` at `t`. Then the minimum `st`-cut is at most the distance `λ_q` in the cut between
the two copies of every vertex `p_q` of the path. -/
theorem le_lamD_of_isLeast (hR : H.dual.Planar) (hC : H.dual.Connected) (C : H.dual.CutPath)
    (w : E → ℕ) (hw : ∀ x, w (H.rev x) = w x) {v : ℕ}
    (hv : IsLeast (H.cutVals w (H.tail C.cs) (H.tail C.ct)) v) :
    ∀ q ≤ C.m, (v : ℝ≥0∞) ≤ C.lamD (Nat.cast ∘ w) q := by
  intro q hq
  unfold CutPath.lamD walkDist
  refine le_iInf₂ fun W hW => ?_
  obtain ⟨S, hs, ht, hS⟩ := exists_cut_le_walk hR hC C w hw hq hW
  rw [sum_cast_fst]
  have h1 : v ≤ H.cutVal w S := hv.2 ⟨S, hs, ht, rfl⟩
  rw [List.map_map] at hS
  exact_mod_cast h1.trans hS

theorem edgeMap_tail_ne : edgeMap.tail true ≠ edgeMap.tail false := by
  rw [Ne, tail_eq_iff]
  intro h
  obtain ⟨n, hn⟩ := fconnect_iff_iterate.1 h
  have hid : edgeMap.toHypermap.node = id := funext fun _ => rfl
  rw [hid, Function.iterate_id] at hn
  exact Bool.noConfusion hn

theorem edgeMap_connected : edgeMap.Connected := by
  rw [connected_iff]
  refine ⟨⟨true⟩, fun u v => ?_⟩
  obtain ⟨x, rfl⟩ := edgeMap.exists_tail_eq u
  obtain ⟨y, rfl⟩ := edgeMap.exists_tail_eq v
  cases x <;> cases y
  · exact ⟨[], rfl⟩
  · exact ⟨[false], rfl, rfl⟩
  · exact ⟨[true], rfl, rfl⟩
  · exact ⟨[], rfl⟩

theorem edgeMap_planar : edgeMap.Planar := by
  have h := edgeMap.genus_formula
  rw [show edgeMap.numComponents = 1 from edgeMap_connected, numEdges_eq, ← natCard_vertex,
    ← natCard_face] at h
  have hV : 1 < Nat.card edgeMap.Vertex :=
    Finite.one_lt_card_iff_nontrivial.2 ⟨⟨_, _, edgeMap_tail_ne⟩⟩
  have hF : 0 < Nat.card edgeMap.Face := Nat.card_pos_iff.2 ⟨⟨edgeMap.faceOf true⟩, inferInstance⟩
  have hc : Fintype.card Bool / 2 = 1 := by decide
  rw [hc] at h
  show edgeMap.toHypermap.genus = 0
  omega

/-- **The hypotheses of `le_lamD_of_isLeast` hold together.** On the one-edge map with unit lengths
the dual map is planar and connected, it has a cut path with end corners at the two vertices, and
the minimum cut between them exists and is positive. -/
theorem le_lamD_instance :
    ∃ (C : edgeMap.dual.CutPath) (v : ℕ), edgeMap.dual.Planar ∧ edgeMap.dual.Connected ∧
      (∀ x, (fun _ : Bool => 1) (edgeMap.rev x) = (fun _ : Bool => 1) x) ∧
      IsLeast (edgeMap.cutVals (fun _ => 1) (edgeMap.tail C.cs) (edgeMap.tail C.ct)) v ∧
      1 ≤ v ∧ ∀ q ≤ C.m, (v : ℝ≥0∞) ≤ C.lamD (Nat.cast ∘ fun _ : Bool => 1) q := by
  classical
  obtain ⟨C, hs, ht, -⟩ :=
    edgeMap.exists_shortest_cutPath_dual edgeMap_connected (fun _ => 1) edgeMap_tail_ne
  obtain ⟨v, hv⟩ := edgeMap.exists_isLeast_cutVals (fun _ => 1) C.tail_cs_ne
  have hR := edgeMap.planar_dual.2 edgeMap_planar
  have hC := edgeMap.connected_dual.2 edgeMap_connected
  refine ⟨C, v, hR, hC, fun _ => rfl, hv, ?_, le_lamD_of_isLeast hR hC C _ (fun _ => rfl) hv⟩
  obtain ⟨S, hsS, htS, rfl⟩ := hv.1
  rw [hs] at hsS
  rw [ht] at htS
  have hmem : true ∈ edgeMap.cutDarts S := by
    rw [cutDarts, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hsS, htS⟩
  exact Finset.single_le_sum (f := fun _ : Bool => 1) (fun _ _ => Nat.zero_le _) hmem

end RotSystem

end

end SsspFlow
