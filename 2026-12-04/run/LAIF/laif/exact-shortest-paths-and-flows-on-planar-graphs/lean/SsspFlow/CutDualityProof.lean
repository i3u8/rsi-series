import SsspFlow.CutLower
import SsspFlow.CutPathTheoremD

/-!
# Cut duality along a shortest dual path, and Theorem D without the duality hypothesis

The two directions of the duality of planar minimum cuts and shortest paths in the cut along a
shortest dual path: every walk between the two copies of a vertex of the path gives an `st`-cut of
at most its length (`le_lamD_of_isLeast`, on a planar connected dual map), and every `st`-cut gives
a walk between the two copies of some vertex of the path of at most its capacity
(`exists_lamD_le`).

* `cutDuality`: `CutDuality E` holds for every dart type `E`.
* `theoremD_correct_cut`: the correctness of Theorem D, with the duality proved.
* `RData.theoremD_net_of_cited_cut`: Theorem D from the network and the cited results, with the
  duality proved.
* `exists_walk_le_cut_instance`: the hypotheses of `exists_walk_le_cut` hold together on the
  one-edge map with unit lengths, and there the walk has exactly the length of the cut, which is
  positive.
* `cutDuality_instance`: the hypotheses of the duality hold together on the one-edge map with unit
  lengths, where the minimum cut is positive and equal to some `λ_t`.
-/

set_option autoImplicit false

namespace SsspFlow

open FourColor SsspFlow.Congest Cslib.Congest.Algorithm
open scoped ENNReal

namespace RotSystem

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- **Cut duality along a shortest dual path.** Let the dual map of `H` be planar and connected,
the lengths `w` agree on the two darts of an edge, and `C` be a shortest path of the dual map from
a face at `s` to a face at `t`, with end corners `cs` at `s` and `ct` at `t`. Then the minimum
`st`-cut is the least distance `λ_t` in the cut along the path between the two copies of a vertex
`p_t` of the path. -/
theorem cutDuality : CutDuality E := by
  intro H hR hC C w hw hP v hv
  obtain ⟨t, ht, hle⟩ := exists_lamD_le C w hw hP hv
  have hall := le_lamD_of_isLeast hR hC C w hw hv
  exact ⟨t, ht, le_antisymm hle (hall t ht), hall⟩

/-- **Theorem D, correctness.** Let the dual map be planar and connected, the capacities `c` agree
on the two darts of an edge, `K` exceed the number of darts, and the path `C` be shortest for the
lengths `K c + 1`. Then a run of the recursion on the cut exists, and for every run the least
computed length `v` gives the minimum `st`-cut `v / K` for `c`. -/
theorem theoremD_correct_cut {G : RotSystem E} (hR : G.dual.Planar) (hC : G.dual.Connected)
    (C : G.dual.CutPath) (c : E → ℕ) {K : ℕ}
    (hgc : ∀ x, (Nat.cast ∘ (fun x => K * c x + 1) : E → ℝ≥0∞) (G.dual.rev x) =
      (Nat.cast ∘ (fun x => K * c x + 1) : E → ℝ≥0∞) x)
    (hc : ∀ x, c (G.rev x) = c x) (hK : Fintype.card E < K)
    (hP : ∀ q, G.dual.IsWalk (C.v 0) q (C.v C.m) →
      C.pos (fun x => K * c x + 1) C.m ≤ (q.map fun x => K * c x + 1).sum) :
    Nonempty (CutPath.Run hR hC hgc C.Γ (C.liveOne (Nat.cast ∘ fun x => K * c x + 1)) 0 C.m) ∧
      ∀ r : CutPath.Run hR hC hgc C.Γ (C.liveOne (Nat.cast ∘ fun x => K * c x + 1)) 0 C.m,
        ∃ v : ℕ, IsLeast (Prod.snd '' r.vals) (v : ℝ≥0∞) ∧
          IsLeast (G.cutVals c (G.tail C.cs) (G.tail C.ct)) (v / K) :=
  theoremD_correct hR hC C c hgc hc hK hP cutDuality

namespace RData

open Classical in
/-- **Theorem D from the network and the cited results.** The algorithm of
`theoremD_net_of_cited` computes the minimum `st`-cut at every node, with the Exact SSSP bound
from the realization of metrics, the distance labels and the names of the faces, and with the cut
duality proved. -/
theorem theoremD_net_of_cited_cut {Cr Cl cl : ℕ} (hCr : RealizationBox Cr)
    (hL : DistanceLabelBox Cl cl) (hF : FaceIdBox) (K : ℕ) : ∃ C c : ℕ, ∀ n D : ℕ,
    ∃ (σ : Type) (B : ℕ) (A : Cslib.Congest.Algorithm (Fin n) (DualHostIn (Fin n)) σ B) (T : ℕ)
      (out : Fin n → σ → ℕ),
    B ≤ C * logN (n * (n * 21)) ^ c ∧ T ≤ C * logN (n * (n * 21)) ^ c * (D + 1) ∧
    ∀ (N : Net (Fin n)) (c₀ : Fin n → Fin n → ℕ) (s t : Fin n),
      N.toRot.Planar → N.toRot.Connected → N.DiamLE D →
      (∀ v, ∃ u, N.G.Adj v u) → s ≠ t → (∀ u v, c₀ u v = c₀ v u) →
      (∀ u v, (n * n + 1) * c₀ u v + 1 ≤ (n * (n * 5) + 2) ^ K) →
      ∀ (s' t' : N.toRot.Vertex), N.vnode s' = s → N.vnode t' = t → ∀ w,
        IsLeast (N.toRot.cutVals (fun d => c₀ d.fst d.snd) s' t')
          (out w (A.run N.G (dualHostOf N c₀ s t) T w)) := by
  obtain ⟨C, c, h⟩ := theoremD_net_of_cited hCr hL hF K
  refine ⟨C, c, fun n D => ?_⟩
  obtain ⟨σ, B, A, T, out, hB, hT, h'⟩ := h n D
  exact ⟨σ, B, A, T, out, hB, hT, fun N c₀ s t hp hc hd => h' N c₀ s t hp hc hd cutDuality⟩

end RData

/-- **The hypotheses of `exists_walk_le_cut` hold together, and its bound is attained.** On the
one-edge map with unit lengths there are a shortest cut path of the dual map, a vertex set `S` with
`s ∈ S` and `t ∉ S`, and a walk of the cut between the two copies of a vertex of the path whose
length is exactly the cut of `S`, which is positive. -/
theorem exists_walk_le_cut_instance :
    ∃ (C : edgeMap.dual.CutPath) (S : Set edgeMap.Vertex) (q : ℕ) (W : List (Bool × Bool)),
      (∀ x, (fun _ : Bool => 1) (edgeMap.rev x) = (fun _ : Bool => 1) x) ∧
      (∀ p, edgeMap.dual.IsWalk (C.v 0) p (C.v C.m) →
        C.pos (fun _ => 1) C.m ≤ (p.map fun _ => 1).sum) ∧
      edgeMap.tail C.cs ∈ S ∧ edgeMap.tail C.ct ∉ S ∧ q ≤ C.m ∧
      C.cut.IsWalk (C.cut.tail (C.k 0 q)) W (C.cut.tail (C.k 1 q)) ∧
      (W.map ((fun _ : Bool => 1) ∘ Prod.fst)).sum = edgeMap.cutVal (fun _ => 1) S ∧
      1 ≤ edgeMap.cutVal (fun _ => 1) S := by
  classical
  obtain ⟨C, hs, ht, hP⟩ :=
    edgeMap.exists_shortest_cutPath_dual edgeMap_connected (fun _ => 1) edgeMap_tail_ne
  obtain ⟨v, hv⟩ := edgeMap.exists_isLeast_cutVals (fun _ => 1) C.tail_cs_ne
  have hR := edgeMap.planar_dual.2 edgeMap_planar
  have hC := edgeMap.connected_dual.2 edgeMap_connected
  obtain ⟨S, hsS, htS, rfl⟩ := hv.1
  obtain ⟨q, hq, W, hW, hle⟩ := exists_walk_le_cut C (fun _ => 1) (fun _ => rfl) hP S hsS htS
  obtain ⟨S', hs', ht', hS'⟩ := exists_cut_le_walk hR hC C (fun _ => 1) (fun _ => rfl) hq hW
  have hmin : edgeMap.cutVal (fun _ => 1) S ≤ edgeMap.cutVal (fun _ => 1) S' :=
    hv.2 ⟨S', hs', ht', rfl⟩
  rw [List.map_map] at hS'
  refine ⟨C, S, q, W, fun _ => rfl, hP, hsS, htS, hq, hW, le_antisymm hle (hmin.trans hS'), ?_⟩
  have hsS' := hsS
  have htS' := htS
  rw [hs] at hsS'
  rw [ht] at htS'
  have hmem : true ∈ edgeMap.cutDarts S := by
    rw [cutDarts, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hsS', htS'⟩
  exact Finset.single_le_sum (f := fun _ : Bool => 1) (fun _ _ => Nat.zero_le _) hmem

/-- **The hypotheses of the cut duality hold together.** On the one-edge map with unit lengths the
dual map is planar and connected, it has a shortest cut path with end corners at the two vertices,
and the minimum cut between them is positive and equal to some `λ_t`. -/
theorem cutDuality_instance :
    ∃ (C : edgeMap.dual.CutPath) (v : ℕ), edgeMap.dual.Planar ∧ edgeMap.dual.Connected ∧
      (∀ x, (fun _ : Bool => 1) (edgeMap.rev x) = (fun _ : Bool => 1) x) ∧
      (∀ p, edgeMap.dual.IsWalk (C.v 0) p (C.v C.m) →
        C.pos (fun _ => 1) C.m ≤ (p.map fun _ => 1).sum) ∧
      IsLeast (edgeMap.cutVals (fun _ => 1) (edgeMap.tail C.cs) (edgeMap.tail C.ct)) v ∧
      1 ≤ v ∧ ∃ t, t ≤ C.m ∧ C.lamD (Nat.cast ∘ fun _ : Bool => 1) t = v := by
  classical
  obtain ⟨C, hs, ht, hP⟩ :=
    edgeMap.exists_shortest_cutPath_dual edgeMap_connected (fun _ => 1) edgeMap_tail_ne
  obtain ⟨v, hv⟩ := edgeMap.exists_isLeast_cutVals (fun _ => 1) C.tail_cs_ne
  have hR := edgeMap.planar_dual.2 edgeMap_planar
  have hC := edgeMap.connected_dual.2 edgeMap_connected
  obtain ⟨t, htm, heq, -⟩ := cutDuality edgeMap hR hC C (fun _ => 1) (fun _ => rfl) hP v hv
  refine ⟨C, v, hR, hC, fun _ => rfl, hP, hv, ?_, t, htm, heq⟩
  obtain ⟨S, hsS, htS, rfl⟩ := hv.1
  rw [hs] at hsS
  rw [ht] at htS
  have hmem : true ∈ edgeMap.cutDarts S := by
    rw [cutDarts, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hsS, htS⟩
  exact Finset.single_le_sum (f := fun _ : Bool => 1) (fun _ _ => Nat.zero_le _) hmem

end RotSystem

end SsspFlow
