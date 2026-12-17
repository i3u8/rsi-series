import SsspFlow.CutChain
import SsspFlow.ExactPass

/-!
# The distances of the reduced lengths

Step 3 of the passes takes the distances of the nonnegative reduced lengths from one face, over all darts of the
dual map. These are the least costs of chains, they are attained along chains without repeated darts, and one
run on the dual network computes them.

* `Plane.all`: the same darts and faces with all signs `0`, so that `least` ranges over all chains.
* `Plane.exists_nodup_chain`: a chain has a chain between the same ends, without a repeated dart, among its
  darts.
* `Plane.Exact.flow_least`: if `M` exceeds the number of darts and every face is joined to `f₀` by a chain, the
  conclusion of `Exact` holds for the least costs of the reduced lengths from `f₀`: their floors are potentials
  of a flow of value `λ` below `c`.
* `Plane.sum_red_le`: the reduced lengths sum to at most `S (Σ c + m)` for `m` darts.
* `Net.RPath.dist_all`: the distance in the dual network between two corners, for nonnegative costs on all
  darts, is the least cost of a chain between their faces.
* `exactDist_of_bound`: from the Exact SSSP Theorem, one algorithm on the dual network after whose run of
  `C (log n)^c (5 D + 6)` rounds every corner holds the least cost of a chain from the face of the source.
* `exactStep3_of_bound`: with the reduced lengths of `Exact`, the values of this run give potentials of a flow
  of value `λ` below `c`.
* `triPath_step3`: on the triangle with capacity `3` on every dart the hypotheses hold together with `M = 10`
  and `λ = 6`.
-/

set_option autoImplicit false

open scoped ENNReal

namespace SsspFlow.FlowScaling

variable {Dart F : Type*} (G : Plane Dart F)

/-- The same darts and faces with all signs `0`: every chain is a chain of `Γ`. -/
def Plane.all : Plane Dart F where
  rev := G.rev
  rgt := G.rgt
  σ := fun _ => 0
  rev_rev := G.rev_rev
  σ_rev := fun _ => by simp

theorem Plane.all_gchain (u x : F) (Q : List Dart) : G.all.GChain u x Q ↔ G.Chain Q u x :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ _ => rfl⟩⟩

theorem Plane.chain_split : ∀ (p q : List Dart) {u w : F}, G.Chain (p ++ q) u w →
    ∃ v, G.Chain p u v ∧ G.Chain q v w
  | [], _, u, _, h => ⟨u, (G.chain_nil u u).2 rfl, h⟩
  | a :: p, q, u, w, h => by
    obtain ⟨h1, h2⟩ := (G.chain_cons a (p ++ q) u w).1 h
    obtain ⟨v, h3, h4⟩ := Plane.chain_split p q h2
    exact ⟨v, (G.chain_cons a p u v).2 ⟨h1, h3⟩, h4⟩

/-- A chain has a chain between the same ends, without a repeated dart, among its darts. -/
theorem Plane.exists_nodup_chain : ∀ (q : List Dart) {u w : F}, G.Chain q u w →
    ∃ q', G.Chain q' u w ∧ q'.Nodup ∧ q' ⊆ q
  | [], _, _, h => ⟨[], h, List.nodup_nil, List.Subset.refl _⟩
  | x :: q, u, w, h => by
    classical
    obtain ⟨hx, hq⟩ := (G.chain_cons x q u w).1 h
    obtain ⟨q', h1, h2, h3⟩ := Plane.exists_nodup_chain q hq
    by_cases hxq : x ∈ q'
    · obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hxq
      obtain ⟨v, -, h4⟩ := G.chain_split l1 (x :: l2) h1
      refine ⟨x :: l2, (G.chain_cons x l2 u w).2 ⟨hx, ((G.chain_cons x l2 v w).1 h4).2⟩,
        (List.nodup_append.1 h2).2.1, fun z hz => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h3 (List.mem_append_right _ (List.mem_cons_of_mem _ hz)))
    · exact ⟨x :: q', (G.chain_cons x q' u w).2 ⟨hx, h1⟩, List.nodup_cons.2 ⟨hxq, h2⟩,
        List.cons_subset_cons _ h3⟩

/-- For nonnegative costs, a list without repetitions costs at most any list that holds its elements. -/
theorem sum_le_of_nodup_subset [Fintype Dart] [DecidableEq Dart] {ℓ : Dart → ℤ} (hℓ : ∀ e, 0 ≤ ℓ e)
    {q' q : List Dart} (hnd : q'.Nodup) (hsub : q' ⊆ q) : (q'.map ℓ).sum ≤ (q.map ℓ).sum := by
  rw [sum_map_count, sum_map_count]
  refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (hℓ y)
  by_cases hy : y ∈ q'
  · rw [List.count_eq_one_of_mem hnd hy]
    exact_mod_cast List.count_pos_iff.2 (hsub hy)
  · rw [List.count_eq_zero_of_not_mem hy]
    exact_mod_cast Nat.zero_le _

/-- **Step 3 with the least costs.** Let `Exact` hold with `M` larger than the number of darts, and let every
face be joined to `f₀` by a chain. Then the least costs of chains from `f₀` for the reduced lengths are
nonnegative, and their floors are potentials of a flow of value `λ` below `c`. -/
theorem Plane.Exact.flow_least [Fintype Dart] [DecidableEq Dart] {c : Dart → ℤ} {lam : ℤ} {M : ℕ} {S β : ℤ}
    {Φ : F → ℤ} (hex : G.Exact c lam M S β Φ) (hM : Fintype.card Dart < M) (f₀ : F)
    (hreach : ∀ x, ∃ Q, G.Chain Q f₀ x) :
    (∀ e, 0 ≤ G.red S lam β c Φ e) ∧ (∀ x, 0 ≤ G.all.least (G.red S lam β c Φ) f₀ x) ∧
      ∀ e, flow G (fun x => (G.all.least (G.red S lam β c Φ) f₀ x - Φ f₀ + Φ x) / S) lam e ≤ c e := by
  classical
  unfold Plane.Exact at hex
  obtain ⟨⟨h1, hnn⟩, h2, -⟩ := hex
  rw [h1] at hnn h2
  have hC : ∀ e, G.all.σ e = 0 → 0 ≤ G.red S lam β c Φ e := fun e _ => hnn e
  refine ⟨hnn, fun x => G.all.least_nonneg _ _ _, h2 f₀ _ (fun e => ?_) fun x => ?_⟩
  · exact (G.all.distOK_least hC {f₀} fun u hu v hv => ⟨[], by
      rw [Finset.mem_singleton] at hu hv
      rw [hu, hv]
      exact (G.all_gchain _ _ _).2 ((G.chain_nil _ _).2 rfl)⟩).arc e rfl f₀ (Finset.mem_singleton_self _)
  · obtain ⟨Q₀, hQ₀⟩ := hreach x
    obtain ⟨⟨Q, hQ, hs⟩, -⟩ := G.all.least_spec hC ((G.all_gchain _ _ _).2 hQ₀)
    obtain ⟨Q', hQ', hnd, hsub⟩ := G.exists_nodup_chain Q ((G.all_gchain _ _ _).1 hQ)
    have hle := (G.all.least_spec hC ((G.all_gchain _ _ _).2 hQ')).2
    have hge := sum_le_of_nodup_subset hnn hnd hsub
    rw [hs] at hge
    exact ⟨Q', hQ', lt_of_le_of_lt hnd.length_le_card hM, le_antisymm hge hle⟩

/-- The reduced lengths of a dart and of its reverse sum to `S (c + c') + 2 (S λ - β)`. -/
theorem Plane.red_add_rev (S lam β : ℤ) (c : Dart → ℤ) (Φ : F → ℤ) (e : Dart) :
    G.red S lam β c Φ e + G.red S lam β c Φ (G.rev e) = S * (c e + c (G.rev e)) + 2 * (S * lam - β) := by
  unfold Plane.red Plane.lft
  rw [G.rev_rev, G.σ_rev]
  ring

/-- **The size of the reduced lengths.** If `⌈β / S⌉ = λ` with `S > 0`, the reduced lengths of all `m` darts sum
to at most `S (Σ c + m)`. -/
theorem Plane.sum_red_le [Fintype Dart] {S lam β : ℤ} (hS : 0 < S) (hlam : (β + S - 1) / S = lam)
    (c : Dart → ℤ) (Φ : F → ℤ) :
    ∑ e, G.red S lam β c Φ e ≤ S * (∑ e, c e + Fintype.card Dart) := by
  have h1 : ∑ e, G.red S lam β c Φ (G.rev e) = ∑ e, G.red S lam β c Φ e :=
    Equiv.sum_comp (Function.Involutive.toPerm G.rev G.rev_rev) _
  have h2 : ∑ e, c (G.rev e) = ∑ e, c e := Equiv.sum_comp (Function.Involutive.toPerm G.rev G.rev_rev) _
  have h3 : ∑ e, (G.red S lam β c Φ e + G.red S lam β c Φ (G.rev e)) =
      ∑ e, (S * (c e + c (G.rev e)) + 2 * (S * lam - β)) :=
    Finset.sum_congr rfl fun e _ => G.red_add_rev S lam β c Φ e
  rw [Finset.sum_add_distrib, h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, h2,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h3
  have h4 : S * lam - β ≤ S - 1 := by
    have := Int.ediv_mul_le (β + S - 1) hS.ne'
    rw [hlam] at this
    linarith [mul_comm lam S]
  have h5 : (Fintype.card Dart : ℤ) * (2 * (S * lam - β)) ≤ Fintype.card Dart * (2 * S) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  nlinarith

end SsspFlow.FlowScaling

namespace SsspFlow.Congest

open XNode Kind FourColor FlowScaling
open Cslib.Congest Cslib.Congest.Algorithm

namespace Net

variable {V : Type} [Fintype V] [DecidableEq V] {N : Net V} {W : Type} [Fintype W] [DecidableEq W]

theorem le_capM {g : V → V → ℕ} (hg : ∀ u w, ¬ N.G.Adj u w → g u w = 0) (u w : V) : g u w ≤ N.capM g := by
  by_cases h : N.G.Adj u w
  · have h1 : g u w ≤ ∑ x : N.G.Dart, g x.fst x.snd :=
      Finset.single_le_sum (f := fun x : N.G.Dart => g x.fst x.snd) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (⟨(u, w), h⟩ : N.G.Dart))
    unfold capM
    omega
  · rw [hg u w h]
    exact Nat.zero_le _

/-- **The distances over all darts.** For nonnegative integer costs `C` on a connected network, the distance in
the dual network with the costs of `C` from a corner of a face to a corner of any face is the least cost of a
chain between the two faces, and is less than `M = 1 + Σ C`. -/
theorem RPath.dist_all (R : N.RPath) (hcon : N.toRot.Connected) {C : N.G.Dart → ℤ} (hC : ∀ e, 0 ≤ C e)
    (e : V × V × Kind ≃ W) (x₀ y : N.G.Dart) :
    ∃ d : ℕ, R.plane.all.least C (N.toRot.dual.tail x₀) (N.toRot.dual.tail y) = d ∧ d < N.capM (natG C) ∧
      dist (dualNet N e).G.Adj (lenOf (capLen (dualLen e (natG C)) (N.capM (natG C)))) Set.univ
        (idx N e corner x₀) (idx N e corner y) = (d : ℝ≥0∞) := by
  classical
  have hC' : ∀ e, R.plane.all.σ e = 0 → 0 ≤ C e := fun e _ => hC e
  have hiff : ∀ (u v : N.toRot.dual.Vertex) (Q : List N.G.Dart),
      R.plane.all.GChain u v Q ↔ N.toRot.dual.IsWalk u Q v := fun u v Q =>
    (R.plane.all_gchain u v Q).trans (N.chain_iff_isWalk R.sig R.sig_symm Q u v)
  obtain ⟨Q₀, hQ₀⟩ := ((N.toRot.dual.connected_iff).1 (N.toRot.connected_dual.2 hcon)).2
    (N.toRot.dual.tail x₀) (N.toRot.dual.tail y)
  obtain ⟨Q₁, hQ₁, hnd, -⟩ := exists_nodup_walk Q₀ hQ₀
  obtain ⟨⟨Q, hQ, hs⟩, hle⟩ := R.plane.all.least_spec hC' ((hiff _ _ _).2 hQ₁)
  have h0 := R.plane.all.least_nonneg C (N.toRot.dual.tail x₀) (N.toRot.dual.tail y)
  have h1 : (Q₁.map C).sum ≤ ∑ x : N.G.Dart, C x := by
    rw [← List.sum_toFinset _ hnd]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hC x
  have h2 := capM_natG (N := N) hC
  obtain ⟨d, hd⟩ : ∃ d : ℕ, R.plane.all.least C (N.toRot.dual.tail x₀) (N.toRot.dual.tail y) = d :=
    ⟨_, (Int.toNat_of_nonneg h0).symm⟩
  have hlt' : d < N.capM (natG C) := by
    have : (d : ℤ) < ((N.capM (natG C) : ℕ) : ℤ) := by
      rw [← hd, h2]
      linarith
    exact_mod_cast this
  have hsum : ∀ q : List N.G.Dart,
      (((q.map fun x => natG C x.fst x.snd).sum : ℕ) : ℤ) = (q.map C).sum := by
    intro q
    induction q with
    | nil => simp
    | cons x q ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      rw [ih]
      congr 1
      exact congrFun (costZ_natG hC) x
  have hI : (⨅ (q : List N.G.Dart) (_ : N.toRot.dual.IsWalk (N.toRot.dual.tail x₀) q (N.toRot.dual.tail y)),
      (((q.map fun x => natG C x.fst x.snd).sum : ℕ) : ℝ≥0∞)) = (d : ℝ≥0∞) := by
    apply le_antisymm
    · refine (iInf₂_le Q ((hiff _ _ _).1 hQ)).trans ?_
      have h3 := hsum Q
      rw [hs, hd] at h3
      have h4 : (Q.map fun x => natG C x.fst x.snd).sum = d := by exact_mod_cast h3
      rw [h4]
    · refine le_iInf₂ fun q hq => ?_
      have h3 := (R.plane.all.least_spec hC' ((hiff _ _ _).2 hq)).2
      rw [← hsum q, hd] at h3
      exact_mod_cast h3
  have hdc := dist_corner (e := e) (natG C) x₀ y
  rw [dsrcTop_single, hI] at hdc
  refine ⟨d, hd, hlt', ?_⟩
  rw [dist_cap _ _ _ _ (by rw [hdc]; exact_mod_cast hlt'), hdc]

/-- The lengths of the distance run: those of the dual network for the costs `ℓ`, with `M = 1 + Σ ℓ` on the
missing arcs. -/
noncomputable def distLen (N : Net V) (e : V × V × Kind ≃ W) (ℓ : N.G.Dart → ℤ) (a b : W) : ℕ∞ :=
  (capLen (dualLen e (natG ℓ)) (N.capM (natG ℓ)) a b : ℕ)

/-- The offsets of the distance run: `0` at the corner of the dart `x₀`, and `⊤` at all other nodes. -/
def distOff (N : Net V) (e : V × V × Kind ≃ W) (x₀ : N.G.Dart) (a : W) : ℕ∞ :=
  if a = idx N e corner x₀ then 0 else ⊤

end Net

/-- **The distances of Step 3 in `Õ(D)` rounds.** From the Exact SSSP Theorem: one algorithm, fixed before the
network, with messages of `C (log n)^c` bits, such that for every connected planar network `N` without isolated
nodes and of diameter at most `D` whose dual network has `n` nodes, every simple path `R`, nonnegative lengths
`ℓ` on the darts with `1 + Σ ℓ ≤ (n + 2)^K` and every dart `x₀`, the following holds. After
`C (log n)^c (5 D + 6)` rounds on the dual network with the lengths `ℓ` and the corner of `x₀` as the source,
the corner of every dart holds the least cost of a chain of the dual map from the face of `x₀` to its face. -/
theorem exactDist_of_bound (hE : ExactSsspBound) (K : ℕ) :
    ∃ C c : ℕ, ∀ n D : ℕ, 1 ≤ D →
      ∃ (σ : Type) (A : Algorithm (Fin n) (OracleIn (Fin n)) σ (C * logN n ^ c))
        (out : Fin n → σ → ℕ∞ × Option (Fin n)),
        ∀ {V : Type} [Fintype V] [DecidableEq V] (N : Net V) (e : V × V × Kind ≃ Fin n) (R : N.RPath),
          N.toRot.Planar → N.toRot.Connected → (∀ v, ∃ u, N.G.Adj v u) → N.DiamLE D →
          ∀ (ℓ : N.G.Dart → ℤ) (x₀ : N.G.Dart),
            (∀ d, 0 ≤ ℓ d) → N.capM (Net.natG ℓ) ≤ (n + 2) ^ K →
            ∀ y : N.G.Dart,
              (((out (idx N e corner y) (A.run (dualNet N e).G
                ((dualNet N e).oracleIn (N.distLen e ℓ) (N.distOff e x₀))
                (C * logN n ^ c * (5 * D + 6)) (idx N e corner y))).1 : ℕ∞) : ℝ≥0∞) =
                (((R.plane.all.least ℓ (N.toRot.dual.tail x₀) (N.toRot.dual.tail y)).toNat : ℕ) : ℝ≥0∞) := by
  obtain ⟨C, c, h⟩ := hE K
  refine ⟨C, c, fun n D _ => ?_⟩
  obtain ⟨σ, A, out, hA⟩ := h n (5 * D + 6) (by omega)
  refine ⟨σ, A, out, ?_⟩
  intro V _ _ N e R hpl hcon hiso hdiam ℓ x₀ hℓ hsize y
  have hval : OracleValid (dualNet N e) 0 ((n + 2) ^ K) (N.distLen e ℓ) (N.distOff e x₀) := by
    refine ⟨fun u v _ => Or.inr ⟨by simp, ?_⟩, fun v => ?_⟩
    · have h1 := capLen_dual_le e (Net.natG ℓ) (N.capM (Net.natG ℓ)) (Net.le_capM (Net.natG_off _)) u v
      unfold Net.distLen
      exact_mod_cast h1.trans hsize
    · unfold Net.distOff
      split_ifs
      · exact Or.inr (by simp)
      · exact Or.inl rfl
  have hspec := hA (dualNet N e) (N.distLen e ℓ) (N.distOff e x₀) (dualNet_planar hpl hiso hdiam hcon)
    (dualNet_diam hdiam) hval
  have hlen : lenTop (N.distLen e ℓ) =
      lenOf (capLen (dualLen e (Net.natG ℓ)) (N.capM (Net.natG ℓ))) := by
    funext a b
    simp [lenTop, lenOf, Net.distLen]
  have hoff : N.distOff e x₀ = fun a => if a = idx N e corner x₀ then (0 : ℕ∞) else ⊤ := rfl
  obtain ⟨d, hd, -, hdd⟩ := R.dist_all hcon hℓ e x₀ y
  rw [hspec.dist_eq (idx N e corner y), hoff, dsrcTop_single, hlen, hdd, hd]
  simp

/-- **Step 3 in `Õ(D)` rounds.** From the Exact SSSP Theorem, with the algorithm of `exactDist_of_bound`: let
`Exact` hold for capacities `c`, the value `λ`, a bound `M` larger than the number `m` of darts, the scale
`S > 0`, the flow `β` and the potentials `Φ`, with `1 + S (Σ c + m) ≤ (n + 2)^K`. Then the reduced lengths are
nonnegative, and for every dart `x₀` there are values `dr ≥ 0` on the faces such that after
`C (log n)^c (5 D + 6)` rounds on the dual network with the reduced lengths and the corner of `x₀` as the source
the corner of every dart holds `dr` of its face, and the floors `(dr(x) - Φ(f₀) + Φ(x)) / S`, with `f₀` the face
of `x₀`, are potentials of a flow of value `λ` below `c`. -/
theorem exactStep3_of_bound (hE : ExactSsspBound) (K : ℕ) :
    ∃ C c : ℕ, ∀ n D : ℕ, 1 ≤ D →
      ∃ (σ : Type) (A : Algorithm (Fin n) (OracleIn (Fin n)) σ (C * logN n ^ c))
        (out : Fin n → σ → ℕ∞ × Option (Fin n)),
        ∀ {V : Type} [Fintype V] [DecidableEq V] (N : Net V) (e : V × V × Kind ≃ Fin n) (R : N.RPath),
          N.toRot.Planar → N.toRot.Connected → (∀ v, ∃ u, N.G.Adj v u) → N.DiamLE D →
          ∀ (cap : N.G.Dart → ℤ) (lam : ℤ) (M : ℕ) (S β : ℤ) (Φ : N.toRot.dual.Vertex → ℤ) (x₀ : N.G.Dart),
            R.plane.Exact cap lam M S β Φ → Fintype.card N.G.Dart < M → 0 < S →
            1 + S * (∑ d, cap d + Fintype.card N.G.Dart) ≤ (((n + 2) ^ K : ℕ) : ℤ) →
            (∀ d, 0 ≤ R.plane.red S lam β cap Φ d) ∧
            ∃ dr : N.toRot.dual.Vertex → ℤ,
              (∀ y : N.G.Dart, 0 ≤ dr (N.toRot.dual.tail y) ∧
                (((out (idx N e corner y) (A.run (dualNet N e).G
                  ((dualNet N e).oracleIn (N.distLen e (R.plane.red S lam β cap Φ)) (N.distOff e x₀))
                  (C * logN n ^ c * (5 * D + 6)) (idx N e corner y))).1 : ℕ∞) : ℝ≥0∞) =
                  (((dr (N.toRot.dual.tail y)).toNat : ℕ) : ℝ≥0∞)) ∧
              ∀ d, flow R.plane (fun x => (dr x - Φ (N.toRot.dual.tail x₀) + Φ x) / S) lam d ≤ cap d := by
  obtain ⟨C, c, h⟩ := exactDist_of_bound hE K
  refine ⟨C, c, fun n D hD => ?_⟩
  obtain ⟨σ, A, out, hA⟩ := h n D hD
  refine ⟨σ, A, out, ?_⟩
  intro V _ _ N e R hpl hcon hiso hdiam cap lam M S β Φ x₀ hex hM hS hsize
  classical
  have hreach : ∀ x, ∃ Q, R.plane.Chain Q (N.toRot.dual.tail x₀) x := fun x => by
    obtain ⟨Q, hQ⟩ := ((N.toRot.dual.connected_iff).1 (N.toRot.connected_dual.2 hcon)).2
      (N.toRot.dual.tail x₀) x
    exact ⟨Q, (N.chain_iff_isWalk R.sig R.sig_symm Q _ _).2 hQ⟩
  obtain ⟨hnn, h0, hflow⟩ := hex.flow_least R.plane hM (N.toRot.dual.tail x₀) hreach
  have hlam : (β + S - 1) / S = lam := by
    unfold Plane.Exact at hex
    exact hex.1.1
  have hsz : N.capM (Net.natG (R.plane.red S lam β cap Φ)) ≤ (n + 2) ^ K := by
    have h1 := Net.capM_natG (N := N) hnn
    have h2 := R.plane.sum_red_le hS hlam cap Φ
    have h3 : ((N.capM (Net.natG (R.plane.red S lam β cap Φ)) : ℕ) : ℤ) ≤ (((n + 2) ^ K : ℕ) : ℤ) := by
      rw [h1]
      linarith
    exact_mod_cast h3
  exact ⟨hnn, _, fun y => ⟨h0 _, hA N e R hpl hcon hiso hdiam _ x₀ hnn hsz y⟩, hflow⟩

/-- **The hypotheses of `Exact.flow_least` and `exactStep3_of_bound` hold together.** On the triangle with the
path `0, 1, 2`, capacity `3` on every dart, `n = 45`, `K = 4`, `τ = 3` and `M = 10`: the network is planar and
connected, three passes with the bounds `9 d` exist, `Exact` holds for them with the flow value `6` and
`M = 10`, which exceeds the number of darts, and the size condition `1 + 9^3 (Σ c + m) ≤ 47^4` holds. -/
theorem triPath_step3 :
    triNet.toRot.Planar ∧ triNet.toRot.Connected ∧
      ∃ (C : ℕ → triNet.G.Dart → ℤ) (ψ : ℕ → triNet.toRot.dual.Vertex → ℤ) (J : ℕ → ℤ),
        triPath.plane.Passes triPath.portals (triPath.portals_nonempty (by decide)) 3 (fun _ => 3)
          (fun X u v => 9 * triPath.plane.least X u v) C ψ J ∧
        triPath.plane.Exact (fun _ => 3) 6 10 (9 ^ 3) (betaS J 3)
          (phiS (fillS triPath.portals (triPath.portals_nonempty (by decide)) ψ
            fun i => triPath.plane.least (C i)) 3) ∧
        Fintype.card triNet.G.Dart < 10 ∧ (0 : ℤ) < 9 ^ 3 ∧
        1 + (9 : ℤ) ^ 3 * (∑ _d : triNet.G.Dart, (3 : ℤ) + Fintype.card triNet.G.Dart) ≤
          (((45 + 2) ^ 4 : ℕ) : ℤ) := by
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
    (triPath.gamma_join hL) tri_cut.1 tri_cut.2.1 hc 3 (fun X u v => 9 * triPath.plane.least X u v) hB
  have hex := triPath.plane.exact_passes triPath.portals (triPath.portals_nonempty hL) triPath.hRP
    (triPath.gamma_join hL) tri_cut.1 tri_cut.2.1 hc hp (fun i _ hCi => hB (C i) hCi) tri_feas tri_cut.2.2 hσ
    (M := 10) (Λ := 6) (by norm_num) le_rfl (by norm_num)
  have h2 : Fintype.card triNet.G.Dart ≤ Fintype.card (Fin 3 × Fin 3) :=
    Fintype.card_le_of_injective _ SimpleGraph.Dart.toProd_injective
  simp only [Fintype.card_prod, Fintype.card_fin] at h2
  have h4 : ∑ _d : triNet.G.Dart, (3 : ℤ) = 3 * (Fintype.card triNet.G.Dart : ℤ) := by
    simp [Finset.sum_const, Finset.card_univ, mul_comm]
  have h5 : (Fintype.card triNet.G.Dart : ℤ) ≤ 9 := by exact_mod_cast h2
  refine ⟨triNet_planar, triNet_connected, C, ψ, J, hp, hex, by omega, by norm_num, ?_⟩
  rw [h4]
  norm_num
  linarith

end SsspFlow.Congest
