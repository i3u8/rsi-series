import SsspFlow.LabelFinal

/-!
# A tree along a path, and the program with a prescribed first cut

`SPath`: a path `s 0, …, s m` of a network with the root at `s i`. With the arcs of the path marked, the tree of
least weights runs along the path (`par_path`), so every vertex of the path is an ancestor of `s 0` or of `s m`
(`anc_path`), and the depth of a node is at most its distance from the root plus `m` (`depN_path_le`).

`progF`: the program of the nodes, with the marked arcs and the flags of the two corners of a prescribed first cut
as local input. After its phases, every node holds the values of the root bag between any two vertices of the path,
within the factors of the estimates of the distance in the whole graph (`path_values`), and the run of `forcedAlg`
gives these memories after `KP * T` rounds (`run_forcedAlg`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped ENNReal

namespace SsspFlow.Congest

open Cslib.Congest Cslib.Congest.Algorithm FourColor RotSystem RotSystem.RootedTree

variable {n : ℕ}

/-- A path `s 0, …, s m` of a network, with the root at `s i`. -/
structure SPath (N : Net (Fin n)) where
  m : ℕ
  s : ℕ → Fin n
  i : ℕ
  hi : i ≤ m
  inj : ∀ j k, j ≤ m → k ≤ m → s j = s k → j = k
  adj : ∀ j, j < m → N.G.Adj (s j) (s (j + 1))

namespace SPath

variable {N : Net (Fin n)} (Q : SPath N)

open Classical in
/-- The arcs of the path, in both directions. -/
noncomputable def sp (u v : Fin n) : Bool :=
  decide (∃ j, j < Q.m ∧ ((u = Q.s j ∧ v = Q.s (j + 1)) ∨ (v = Q.s j ∧ u = Q.s (j + 1))))

/-- The root of the tree. -/
def r : Fin n := Q.s Q.i

theorem sp_iff (u v : Fin n) : Q.sp u v = true ↔
    ∃ j, j < Q.m ∧ ((u = Q.s j ∧ v = Q.s (j + 1)) ∨ (v = Q.s j ∧ u = Q.s (j + 1))) := by
  unfold sp
  simp

theorem wt_fwd {j : ℕ} (hj : j < Q.m) : wtS Q.sp (Q.s j) (Q.s (j + 1)) = 1 := by
  unfold wtS wtL
  rw [if_pos ((Q.sp_iff _ _).2 ⟨j, hj, Or.inl ⟨rfl, rfl⟩⟩)]

theorem wt_bwd {j : ℕ} (hj : j < Q.m) : wtS Q.sp (Q.s (j + 1)) (Q.s j) = 1 := by
  unfold wtS wtL
  rw [if_pos ((Q.sp_iff _ _).2 ⟨j, hj, Or.inr ⟨rfl, rfl⟩⟩)]

theorem wt_one {u v : Fin n} (h : Q.sp u v = true) : wtS Q.sp u v = 1 := by
  unfold wtS wtL
  rw [if_pos h]

theorem wt_big {u v : Fin n} (h : ¬ Q.sp u v = true) : wtS Q.sp u v = n + 1 := by
  unfold wtS wtL
  rw [if_neg h]

theorem m_lt : Q.m < n := by
  have h := Finset.card_le_card_of_injOn Q.s (s := Finset.range (Q.m + 1)) (t := Finset.univ)
    (by intro a _; exact Finset.mem_univ _)
    (by
      intro j hj k hk e
      simp only [Finset.coe_range, Set.mem_Iio] at hj hk
      exact Q.inj j k (by omega) (by omega) e)
  simp only [Finset.card_range, Finset.card_univ, Fintype.card_fin] at h
  omega

/-- **Paths exist.** Every edge is a path with one edge and its root at an end. -/
theorem exists_edge {u v : Fin n} (h : N.G.Adj u v) : ∃ Q : SPath N, Q.m = 1 ∧ Q.s 0 = u ∧ Q.s 1 = v :=
  ⟨{ m := 1
     s := fun j => if j = 0 then u else v
     i := 0
     hi := by omega
     inj := fun j k hj hk e => by
       rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl <;>
         rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl <;> simp_all [h.ne, h.ne.symm]
     adj := fun j hj => by
       obtain rfl : j = 0 := by omega
       simpa using h }, rfl, rfl, rfl⟩

variable (hG : N.G.Connected)
include hG

/-- Along the path, the weight is at most the distance from the root on the path. -/
theorem key_le : ∀ k j, j ≤ Q.m → Q.i - j + (j - Q.i) = k → N.keyN Q.sp Q.r (Q.s j) ≤ k := by
  intro k
  induction k with
  | zero =>
    intro j _ hk
    have e : j = Q.i := by omega
    subst e
    exact (N.keyN_root Q.sp (r := Q.r)).le
  | succ k ih =>
    intro j hj hk
    have hm := Q.hi
    rcases Nat.lt_or_ge j Q.i with h | h
    · have e := N.keyN_le_adj Q.sp hG (r := Q.r) (Q.adj j (by omega)).symm
      rw [Q.wt_bwd (by omega)] at e
      have := ih (j + 1) (by omega) (by omega)
      omega
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have e := N.keyN_le_adj Q.sp hG (r := Q.r) (Q.adj j' (by omega))
      rw [Q.wt_fwd (by omega)] at e
      have := ih j' (by omega) (by omega)
      omega

/-- A node of weight at most `n` lies on the path, with its distance on the path at most its weight. -/
theorem pos_le_key : ∀ k (v : Fin n), N.keyN Q.sp Q.r v = k → k < n + 1 →
    ∃ j, j ≤ Q.m ∧ v = Q.s j ∧ Q.i - j + (j - Q.i) ≤ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro v hk hlt
  by_cases hv : v = Q.r
  · exact ⟨Q.i, Q.hi, hv, by omega⟩
  obtain ⟨u, -, hu⟩ := N.keyN_par Q.sp hG hv
  have hsp : Q.sp u v = true := by
    by_contra hf
    have := Q.wt_big hf
    omega
  have hw := Q.wt_one hsp
  obtain ⟨j', hj', hu', h3⟩ := ih (N.keyN Q.sp Q.r u) (by omega) u rfl (by omega)
  obtain ⟨e, he, h1 | h1⟩ := (Q.sp_iff u v).1 hsp
  · have := Q.inj j' e hj' (by omega) (hu'.symm.trans h1.1)
    exact ⟨e + 1, by omega, h1.2, by omega⟩
  · have := Q.inj j' (e + 1) hj' (by omega) (hu'.symm.trans h1.2)
    exact ⟨e, by omega, h1.1, by omega⟩

/-- **The weight of a vertex of the path** is its distance from the root on the path. -/
theorem key_path {j : ℕ} (hj : j ≤ Q.m) : N.keyN Q.sp Q.r (Q.s j) = Q.i - j + (j - Q.i) := by
  have h1 := Q.key_le hG _ j hj rfl
  have hm := Q.m_lt
  have hi := Q.hi
  obtain ⟨j', hj', e, h2⟩ := Q.pos_le_key hG _ (Q.s j) rfl (by omega)
  have := Q.inj j j' hj hj' e
  omega

/-- **The parent of a vertex of the path** is its neighbour on the path towards the root. -/
theorem par_path {j : ℕ} (hj : j ≤ Q.m) (hji : j ≠ Q.i) :
    N.parN Q.sp Q.r (Q.s j) = Q.s (if j < Q.i then j + 1 else j - 1) := by
  have hne : Q.s j ≠ Q.r := fun e => hji (Q.inj j Q.i hj Q.hi e)
  have hk := N.parN_key hG (sp := Q.sp) hne
  obtain ⟨p, hp⟩ : ∃ p, N.parN Q.sp Q.r (Q.s j) = p := ⟨_, rfl⟩
  rw [hp] at hk ⊢
  rw [Q.key_path hG hj] at hk
  have hm := Q.m_lt
  have hi := Q.hi
  have hsp : Q.sp p (Q.s j) = true := by
    by_contra hf
    have := Q.wt_big hf
    omega
  rw [Q.wt_one hsp] at hk
  obtain ⟨e, he, h1 | h1⟩ := (Q.sp_iff _ _).1 hsp
  · have hje := Q.inj j (e + 1) hj (by omega) h1.2
    rw [h1.1, Q.key_path hG (by omega)] at hk
    rw [h1.1]
    congr 1
    split_ifs <;> omega
  · have hje := Q.inj j e hj (by omega) h1.1
    rw [h1.2, Q.key_path hG (by omega)] at hk
    rw [h1.2]
    congr 1
    split_ifs <;> omega

variable (d₀ : N.G.Dart)

theorem anc_low : ∀ d j', j' + d ≤ Q.i → (N.treeN hG Q.sp Q.r d₀).Anc (Q.s (j' + d)) (Q.s j') := by
  intro d
  induction d with
  | zero => intro j' _; exact .refl
  | succ d ih =>
    intro j' h
    have hm := Q.hi
    have hne : Q.s j' ≠ Q.r := fun e => by
      have := Q.inj j' Q.i (by omega) Q.hi e
      omega
    refine .step hne ?_
    rw [treeN_par hG hne, Q.par_path hG (by omega) (by omega), if_pos (by omega),
      show j' + (d + 1) = j' + 1 + d by omega]
    exact ih (j' + 1) (by omega)

theorem anc_high (j' : ℕ) (hj' : Q.i ≤ j') : ∀ d, j' + d ≤ Q.m →
    (N.treeN hG Q.sp Q.r d₀).Anc (Q.s j') (Q.s (j' + d)) := by
  intro d
  induction d with
  | zero => intro _; exact .refl
  | succ d ih =>
    intro h
    have hne : Q.s (j' + (d + 1)) ≠ Q.r := fun e => by
      have := Q.inj _ Q.i (by omega) Q.hi e
      omega
    refine .step hne ?_
    rw [treeN_par hG hne, Q.par_path hG (by omega) (by omega), if_neg (by omega),
      show j' + (d + 1) - 1 = j' + d by omega]
    exact ih (by omega)

/-- **Every vertex of the path is an ancestor of one of its two ends.** -/
theorem anc_path {j : ℕ} (hj : j ≤ Q.m) :
    (N.treeN hG Q.sp Q.r d₀).Anc (Q.s j) (Q.s 0) ∨ (N.treeN hG Q.sp Q.r d₀).Anc (Q.s j) (Q.s Q.m) := by
  rcases Nat.lt_or_ge Q.i j with h | h
  · have := Q.anc_high hG d₀ j h.le (Q.m - j) (by omega)
    rw [show j + (Q.m - j) = Q.m by omega] at this
    exact Or.inr this
  · have := Q.anc_low hG d₀ j 0 (by omega)
    rw [zero_add] at this
    exact Or.inl this

theorem key_mod_le : ∀ k (v : Fin n), N.keyN Q.sp Q.r v = k → N.keyN Q.sp Q.r v % (n + 1) ≤ Q.m := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro v hk
  by_cases hv : v = Q.r
  · rw [hv, show N.keyN Q.sp Q.r Q.r = 0 from N.keyN_root Q.sp]
    simp
  obtain ⟨u, -, hu⟩ := N.keyN_par Q.sp hG hv
  have hi := Q.hi
  by_cases hsp : Q.sp u v = true
  · obtain ⟨e, he, h1 | h1⟩ := (Q.sp_iff u v).1 hsp
    · rw [h1.2, Q.key_path hG (by omega)]
      exact (Nat.mod_le _ _).trans (by omega)
    · rw [h1.1, Q.key_path hG (by omega)]
      exact (Nat.mod_le _ _).trans (by omega)
  · rw [← hu, Q.wt_big hsp, Nat.add_mod_right]
    exact ih _ (by have := wtS_pos Q.sp u v; omega) u rfl

/-- **The height of the tree.** The depth of a node is at most its distance from the root plus `m`. -/
theorem depN_path_le (v : Fin n) : N.depN Q.sp Q.r v ≤ N.G.dist Q.r v + Q.m := by
  have h1 := Q.key_mod_le hG _ v rfl
  have h2 : N.keyN Q.sp Q.r v / (n + 1) ≤ N.G.dist Q.r v := Nat.div_le_of_le_mul (N.keyN_le_dist Q.sp hG v)
  unfold Net.depN
  omega

end SPath

section Mono

variable {D V : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] {R : RotSystem D}

theorem LevelData.OK.Γs_mono {L : LevelData V R} (h : L.OK) {d d' : ℕ} (hd : d ≤ d') : L.Γs d ⊆ L.Γs d' := by
  induction d', hd using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ d' _ ih =>
    refine ih.trans ?_
    rw [h.decomp.succ]
    exact L.t.subset_next _ _

end Mono

/-- The local input of a node: its local input in the network, the name of the root, the flags of its marked arcs,
and the flags of its corners in a prescribed first cut. -/
abbrev FlagIn (n : ℕ) := LocalIn (Fin n) × Fin n × (Fin n → Bool) × Option (Fin n × Bool → Bool × Bool)

/-- **The program of a node** that reads the root, its marked arcs and its corners in a prescribed first cut from its
local input. -/
noncomputable def progF (P : ValP) (W : ℕ) (k : ℕ) (v : Fin n) (i : FlagIn n) (m : Mem) :
    AggIn (Fin n) ⊕ RelaxIn (Fin n) ⊕ List (Fin n) :=
  progG P W i.2.1 k v i.1 i.2.2.1 i.2.2.2 m

/-- The local inputs of the nodes. -/
def flagIn (N : Net (Fin n)) (ℓ : Fin n → Fin n → ℕ) (r : Fin n) (sp : Fin n → Fin n → Bool)
    (C₀ : Option ((N.G.Dart × Bool) × (N.G.Dart × Bool))) (v : Fin n) : FlagIn n :=
  (N.localIn ℓ v, r, sp v, N.flN C₀ v)

theorem progF_ok (P : ValP) (W : ℕ) (r : Fin n) (N : Net (Fin n)) (ℓ : Fin n → Fin n → ℕ)
    (sp : Fin n → Fin n → Bool) (C₀ : Option ((N.G.Dart × Bool) × (N.G.Dart × Bool))) :
    ProgOK P W r N ℓ (progF P W) (flagIn N ℓ r sp C₀) sp C₀ := fun _ _ _ => rfl

section Values

variable {σa σf : Type} {Bm : ℕ} (Aa : Algorithm (Fin n) (AggIn (Fin n)) σa Bm)
  (Af : Algorithm (Fin n) (List (Fin n)) σf Bm) (outa : Fin n → σa → ℕ → ℕ → Option ℕ)
  (outf : Fin n → σf → Fin n → ℕ) (Ta Tf T : ℕ) (P : ValP) (W : ℕ) (N : Net (Fin n)) (ℓ : Fin n → Fin n → ℕ)
  {sA kA b : ℕ}

/-- **Every node holds the values between the vertices of the path.** With the arcs of a path marked, its root at
`s i`, and the first cut prescribed at a corner of `s m` and a corner of `s 0`, the memory of every node after all
phases gives, for any two vertices of the path, a value between the distance in the whole graph and its multiple by
the factors of the estimates. -/
theorem path_values {h Tr₀ Wt C Cl cl B₀ f k₀ hh ss ww : ℕ} (Q : SPath N) {x y : N.G.Dart × Bool}
    (hx : x.1.fst = Q.s Q.m) (hy : y.1.fst = Q.s 0) (hx2 : x.2 = true) (hy2 : y.2 = true)
    (hNum : NumOK n P W h sA kA b Bm Tr₀ Wt hh ss ww) (hRB : RealizationBox C)
    (hq : LabelQuery Cl cl P.U P.query) (hU : 1 ≤ P.U) (hs1 : 1 ≤ P.s) (hB : 1 ≤ B₀)
    (hks : C * (2 + P.H * (2 + 4 * h) + 1) ^ 6 ≤ P.s) (hBig : 2 * (P.U * (2 * n * n) * Wt) ≤ B₀)
    (hcn : cU P.U ^ (2 * P.H + 1) ≤ 2) (hLb : P.Lb = bagLen Cl cl P.U P.s B₀) (hWb : P.Wb = bagWord cl P.s B₀)
    (hH3 : 1 + 3 * k₀ ≤ P.H) (hk₀ : 2 * n < 2 ^ k₀)
    (hTr : Tr₀ + 1 ≤ T) (hTa : Ta ≤ T) (hTf : Tf ≤ T) (hAa : AggSpec N Aa outa Ta sA kA b)
    (hfaces : ∀ d d' : N.G.Dart, idL Af outf Tf N d = idL Af outf Tf N d' ↔
      N.toRot.faceOf d = N.toRot.faceOf d')
    (hidb : ∀ d, idL Af outf Tf N d < 2 ^ f) (hf : 2 * f ≤ b)
    (hG : N.G.Connected) (hne : ∀ v, ∃ u, N.G.Adj v u) (hR : N.toRot.Planar) (hc : N.toRot.Connected)
    (hdist : ∀ v, N.G.dist Q.r v + Q.m ≤ h) (hℓ : N.LensIn ℓ Wt) (v : Fin n) {j j' : ℕ} (hj : j ≤ Q.m)
    (hj' : j' ≤ Q.m) :
    (P.U : ℝ≥0∞) * dist N.G.Adj (lenOf ℓ) Set.univ (Q.s j) (Q.s j') ≤
        valL P W (N.rotList v) v (memG Aa Af outa outf Ta (Tr₀ + 1) Tf T N (progF P W)
          (flagIn N ℓ Q.r Q.sp (some (x, y))) (phVal P.H P.H + 1) v) 0 (Q.s j) (Q.s j') ∧
      valL P W (N.rotList v) v (memG Aa Af outa outf Ta (Tr₀ + 1) Tf T N (progF P W)
          (flagIn N ℓ Q.r Q.sp (some (x, y))) (phVal P.H P.H + 1) v) 0 (Q.s j) (Q.s j') ≤
        (cU P.U ^ (2 * P.H + 1) * (P.U : ℝ≥0∞)) * dist N.G.Adj (lenOf ℓ) Set.univ (Q.s j) (Q.s j') := by
  classical
  have hd₀ : (N.dart0 hne Q.r).1.fst = Q.r := rfl
  have hWz : ∀ z, N.codeN z < W := fun z => (N.codeN_lt z).trans_le (by have := hNum.hWn; omega)
  have hOK : (levelD N hG Q.sp Q.r (N.dart0 hne Q.r).1 W (idL Af outf Tf N) (some (x, y))).OK :=
    { h₀ := hd₀
      h₁ := rfl
      hR := hR
      hc := hc
      hinj := N.codeN_inj
      hcW := hWz
      hW := N.card_le.trans (show 2 * n * n ≤ W by have := hNum.hWn; omega)
      hfid := N.fid_iff hfaces
      hC₀ := fun p hp => by
        obtain rfl := Option.some.inj hp
        exact ⟨hx2, hy2⟩ }
  have hdep : ∀ v, (N.treeN hG Q.sp Q.r (N.dart0 hne Q.r).1).dep v ≤ h := fun v =>
    (Q.depN_path_le hG v).trans (hdist v)
  have hVk : LevelData.VOK (levelD N hG Q.sp Q.r (N.dart0 hne Q.r).1 W (idL Af outf Tf N) (some (x, y))) P
      (gOf N ℓ) C Cl cl B₀ Wt h :=
    { hC := hRB
      hq := hq
      hU := hU
      hg := fun z => (hℓ _ _ z.1.adj).1
      hWt := fun z => (hℓ _ _ z.1.adj).2
      hs := hs1
      hB := hB
      hks := hks
      hBig := le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right Wt (Nat.mul_le_mul_left P.U N.card_le))) hBig
      hcn := hcn
      hLb := hLb
      hWb := hWb
      hdep := hdep }
  have hH : ∀ v, ¬ (N.treeN hG Q.sp Q.r (N.dart0 hne Q.r).1).NP
      ((levelD N hG Q.sp Q.r (N.dart0 hne Q.r).1 W (idL Af outf Tf N) (some (x, y))).Γs P.H) v := fun v hv =>
    hOK.decomp.final (hOK.bal_forced rfl) (by rw [Fintype.card_fin]; exact hk₀) v
      (NP.mono (hOK.Γs_mono hH3) hv)
  have hM := memOK_memG Aa Af outa outf Ta Tf T P W Q.r N ℓ (progF_ok P W Q.r N ℓ Q.sp (some (x, y))) hNum hTr hTa
    hTf hAa hidb hf hG hne hR hc hOK hVk hH
  have hanc : ∀ {j}, j ≤ Q.m → ∃ c, (c = x ∨ c = y) ∧
      (N.treeN hG Q.sp Q.r (N.dart0 hne Q.r).1).Anc (Q.s j) ((N.treeN hG Q.sp Q.r (N.dart0 hne Q.r).1).vertM c) :=
    fun {j} hj => by
      rcases Q.anc_path hG (N.dart0 hne Q.r).1 hj with h1 | h1
      · refine ⟨y, Or.inr rfl, ?_⟩
        show (N.treeN hG Q.sp Q.r (N.dart0 hne Q.r).1).Anc (Q.s j) y.1.fst
        rw [hy]
        exact h1
      · refine ⟨x, Or.inl rfl, ?_⟩
        show (N.treeN hG Q.sp Q.r (N.dart0 hne Q.r).1).Anc (Q.s j) x.1.fst
        rw [hx]
        exact h1
  exact forced_root_values hG rfl hOK hVk hM hne hH v (hanc hj) (hanc hj')

end Values

section Final

variable {σa σf : Type} {Bm B' : ℕ} (Aa : Algorithm (Fin n) (AggIn (Fin n)) σa Bm)
  (Af : Algorithm (Fin n) (List (Fin n)) σf Bm) (outa : Fin n → σa → ℕ → ℕ → Option ℕ)
  (outf : Fin n → σf → Fin n → ℕ) (Ta Tr Tf T KP : ℕ) (P : ValP) (W : ℕ)

/-- **The algorithm of the nodes with a prescribed first cut.** It is fixed before the network: the root, the marked
arcs and the corners of the cut are local input. -/
noncomputable def forcedAlg (hB : Bm ≤ B') :=
  (((mach Aa Af Ta Tr Tf T (progF P W) (resAL outa) (resFL outf)).stopAt (KP * T)).premap
    fun _ (i : FlagIn n) => ((i, 0, fun _ _ => 0) : FlagIn n × ℕ × Mem)).widen hB

theorem run_forcedAlg (hB : Bm ≤ B') (hT : 0 < T) (N : Net (Fin n)) (inp : Fin n → FlagIn n) {t : ℕ}
    (ht : KP * T ≤ t) (v : Fin n) :
    let st := (forcedAlg Aa Af outa outf Ta Tr Tf T KP P W hB).run N.G inp t v
    st.2.1.1 = inp v ∧ st.2.1.2.2 = memG Aa Af outa outf Ta Tr Tf T N (progF P W) inp KP v := by
  intro st
  have h1 : st = (KP * T, (mach Aa Af Ta Tr Tf T (progF P W) (resAL outa) (resFL outf)).run N.G
      (fun v => (inp v, 0, fun _ _ => 0)) (KP * T) v) := by
    show (forcedAlg Aa Af outa outf Ta Tr Tf T KP P W hB).run N.G inp t v = _
    unfold forcedAlg
    rw [run_widen, run_premap, run_stopAt, min_eq_right ht]
  have h := run_iter (bodyAlg Aa Af Ta Tr Tf) (T := T)
    (fun v (j : FlagIn n × ℕ × Mem) => progF P W j.2.1 v j.1 j.2.2)
    (fun v j s => (j.1, j.2.1 + 1, Function.update j.2.2 j.2.1 (resOf (resAL outa) (resFL outf) v s)))
    N.G (fun v => (inp v, 0, fun _ _ => 0)) hT KP 0 hT
  rw [Nat.add_zero] at h
  have h2 : st.2.1 = machData Aa Af Ta Tr Tf T (progF P W) (resAL outa) (resFL outf) N.G inp KP v := by
    rw [h1]
    show ((mach Aa Af Ta Tr Tf T (progF P W) (resAL outa) (resFL outf)).run N.G
      (fun v => (inp v, 0, fun _ _ => 0)) (KP * T) v).1 = _
    unfold mach machData
    rw [h]
  rw [h2]
  exact ⟨data_fst Aa Af Ta Tr Tf T _ _ _ N.G _ KP v, rfl⟩

end Final

section Big

/-- **The values between the vertices of a path in `Õ(D)` rounds.** From the realization of metrics, distance labels,
the names of the faces and the aggregation primitive: one algorithm, fixed before the network, with messages of
`C (log n + 1)^c` bits, such that on every planar network of diameter at most `D`, for every path of at most `D` edges
with the root on it, its arcs marked and the first cut prescribed at corners of its two ends, every node holds after
`C (log n + 1)^c D e` rounds, for any two vertices `u, w` of the path, a value between `U dist(u, w)` and
`(1 + 1/e) U dist(u, w)`. -/
theorem pathValues_of_boxes {Cr Cl cl : ℕ} (hC : RealizationBox Cr) (hL : DistanceLabelBox Cl cl)
    (hF : FaceIdBox) (hA : AggBox) (K : ℕ) :
    ∃ C c : ℕ, ∀ n e D : ℕ, 1 ≤ e → e ≤ (n + 2) ^ K → 1 ≤ D →
      ∃ (σ : Type) (A : Algorithm (Fin n) (FlagIn n) σ (C * (logN n + 1) ^ c)) (U : ℕ)
        (out : Fin n → σ → Fin n → Fin n → ℝ≥0∞), 1 ≤ U ∧
        ∀ (N : Net (Fin n)) (ℓ : Fin n → Fin n → ℕ) (Q : SPath N) (x y : N.G.Dart × Bool),
          N.toRot.Planar → N.DiamLE D → N.LensIn ℓ ((n + 2) ^ K) → Q.m ≤ D →
          x.1.fst = Q.s Q.m → y.1.fst = Q.s 0 → x.2 = true → y.2 = true →
          ∀ (v : Fin n) (j j' : ℕ), j ≤ Q.m → j' ≤ Q.m →
            (U : ℝ≥0∞) * dist N.G.Adj (lenOf ℓ) Set.univ (Q.s j) (Q.s j') ≤
                out v (A.run N.G (flagIn N ℓ Q.r Q.sp (some (x, y))) (C * (logN n + 1) ^ c * D * e) v)
                  (Q.s j) (Q.s j') ∧
              out v (A.run N.G (flagIn N ℓ Q.r Q.sp (some (x, y))) (C * (logN n + 1) ^ c * D * e) v)
                  (Q.s j) (Q.s j') ≤
                ((1 + (e : ℝ≥0∞)⁻¹) * U) * dist N.G.Adj (lenOf ℓ) Set.univ (Q.s j) (Q.s j') := by
  classical
  obtain ⟨Cf, cf, hF⟩ := hF
  obtain ⟨Ca, hA⟩ := hA
  obtain ⟨E, hE⟩ : ∃ E, E = expE Cr Cl cl K := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = 59 * (2 * Ca * (1268 + 725 * (120 * (Cl * (2 * Cr + 238 + 2 * K) ^ cl) + 6)) + 2171 + Cf + 1) :=
    ⟨_, rfl⟩
  obtain ⟨CC, hCC⟩ : ∃ CC, CC = 2 * R + (Ca * (2 * Cf + 2 * E + 1) + 3 * Cf + 2 * E) + 1078 + 2 * E + 1 :=
    ⟨_, rfl⟩
  obtain ⟨cc, hcc⟩ : ∃ cc, cc = cl + 4 + cf := ⟨_, rfl⟩
  refine ⟨CC, cc, fun n e D he1 heK hD => ?_⟩
  obtain ⟨L, hLd⟩ : ∃ L, L = logN n + 1 := ⟨_, rfl⟩
  rw [← hLd]
  have hL1 : 1 ≤ L := by omega
  have hlog0 : logN n ≤ n + 2 := by
    have : Nat.log 2 (n + 2) < n + 2 := Nat.log_lt_self 2 (by omega)
    unfold logN
    omega
  have hnX0 : n + 2 < 2 ^ logN n := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2L : 2 * (n + 2) < 2 ^ L := by
    rw [hLd, pow_succ]
    omega
  obtain ⟨H, hH⟩ : ∃ H, H = 3 * (L + 1) := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = min (2 * D) (2 * n) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = 8 * (2 * H + 3) * e := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = Cr * (2 + H * (2 + 4 * h) + 1) ^ 6 + 1 := ⟨_, rfl⟩
  obtain ⟨Wt, hWt⟩ : ∃ Wt, Wt = (n + 2) ^ K := ⟨_, rfl⟩
  obtain ⟨B₀, hB⟩ : ∃ B₀, B₀ = 2 * (U * (2 * n * n) * Wt) + 1 := ⟨_, rfl⟩
  obtain ⟨Lb, hLb⟩ : ∃ Lb, Lb = bagLen Cl cl U s B₀ := ⟨_, rfl⟩
  obtain ⟨Wb, hWb⟩ : ∃ Wb, Wb = bagWord cl s B₀ := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = 2 * n * n + 3 * n + 14 := ⟨_, rfl⟩
  obtain ⟨sA, hsA⟩ : ∃ sA, sA = (2 * H + 2) * (2 * (h + (1 + H * (2 + 4 * h))) + 1) := ⟨_, rfl⟩
  obtain ⟨kA, hkA⟩ : ∃ kA, kA = (5 * (1 + H * (2 + 4 * h)) + 4) +
      (16 * (1 + (H + 1) * (2 + 4 * h)) + (1 + H * (2 + 4 * h))) * (5 + (Lb + 1)) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = Cf * L ^ cf := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 2 * f + 2 * (L * E) := ⟨_, rfl⟩
  obtain ⟨Bm, hBm⟩ : ∃ Bm, Bm = Ca * (b + L) + f + b := ⟨_, rfl⟩
  obtain ⟨Tr₀, hTr⟩ : ∃ Tr₀, Tr₀ = (2 * H + 2) * (2 * (2 * h + 1 + 2 * (1 + H * (2 + 4 * h))) + 1) := ⟨_, rfl⟩
  obtain ⟨Ta, hTa⟩ : ∃ Ta, Ta = Ca * 2 * (sA + kA + 1) := ⟨_, rfl⟩
  obtain ⟨Tf, hTf⟩ : ∃ Tf, Tf = Cf * logN n ^ cf * D := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = Ta + (Tr₀ + 1) + Tf + 1 := ⟨_, rfl⟩
  have hU1 : 1 ≤ U := by
    rw [hU]
    exact Nat.mul_pos (by omega) he1
  have hhD : h ≤ 2 * D := hh ▸ min_le_left _ _
  have hhL : h ≤ 2 ^ L := hh ▸ (min_le_right _ _).trans (by omega)
  have hpow : logN n ^ cf ≤ L ^ cf := Nat.pow_le_pow_left (by omega) cf
  obtain ⟨q, hq⟩ := hL U hU1
  obtain ⟨P, hP⟩ : ∃ P : ValP, P = ⟨H, U, s, Lb, Wb, q⟩ := ⟨_, rfl⟩
  have hNum : NumOK n P W h sA kA b Bm Tr₀ Wt (CC * L) (CC * L ^ cc * (2 * D)) (CC * L ^ cc) := by
    rw [hP]
    exact numOK_gen q heK (by omega) hL1 (by omega) (by omega) hhD hhL hH hU hs hWt hB hLb hWb hW hsA hkA hb hBm
      hTr hE (by omega) (by omega)
  have hBB : Bm ≤ CC * L ^ cc :=
    band_big hL1 hf hb hBm (by omega) (by omega) (by omega)
  have hround : (phVal H H + 1) * T ≤ CC * L ^ cc * D * e := by
    have hY : s + 2 * s * B₀ + 2 ≤ (2 ^ L) ^ (2 * Cr + 238 + 2 * K) := by
      exact (exp_bounds (X := 2 ^ L) (by omega) (by omega) Nat.lt_two_pow_self.le
        (heK.trans (Nat.pow_le_pow_left (by omega) K)) hhL
        (by rw [hWt]; exact Nat.pow_le_pow_left (by omega) K) hH hU hs hB).2.1
    have h1 := bagLen_le (Cl := Cl) (cl := cl) hL1 hH hU hY
    rw [← hLb] at h1
    have h2 := labelRounds_le (Ca := Ca) (Cf := Cf) (cf := cf) hL1 (show 1 ≤ 2 * D by omega) he1 hhD hH h1
    rw [← hsA, ← hkA, ← hTr, ← hTa] at h2
    have hTf' : Tf ≤ Cf * L ^ cf * (2 * D) := by
      rw [hTf]
      calc Cf * logN n ^ cf * D ≤ Cf * L ^ cf * D := Nat.mul_le_mul_right D (Nat.mul_le_mul_left Cf hpow)
        _ ≤ Cf * L ^ cf * (2 * D) := Nat.mul_le_mul_left _ (by omega)
    unfold phVal
    calc (10 + 6 * (H + 1) + H + 1) * T
        ≤ (10 + 6 * (H + 1) + H + 1) * (Ta + (Tr₀ + 1) + Cf * L ^ cf * (2 * D) + 1) :=
          Nat.mul_le_mul_left _ (by rw [hT]; omega)
      _ ≤ _ := h2
      _ = 2 * R * (L ^ cc * D * e) := by rw [hR, hcc]; ring
      _ ≤ CC * (L ^ cc * D * e) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have hT0 : 0 < T := by omega
  have hw1 : Ca * (b + logN n) ≤ Bm := by
    have : Ca * (b + logN n) ≤ Ca * (b + L) := Nat.mul_le_mul_left Ca (by omega)
    omega
  have hw2 : Cf * logN n ^ cf ≤ Bm := by
    have : Cf * logN n ^ cf ≤ f := by rw [hf]; exact Nat.mul_le_mul_left Cf hpow
    omega
  obtain ⟨σa, Aa, outa, hAa⟩ := hA n sA 2 kA b
  obtain ⟨σf, Af, outf, hFf⟩ := hF n D hD
  have hPH : P.H = H := by rw [hP]
  have hround' : (phVal P.H P.H + 1) * T ≤ CC * L ^ cc * D * e := by rw [hPH]; exact hround
  obtain ⟨hcn, hce⟩ := cU_acc (H := H) he1 hU
  refine ⟨_, forcedAlg (Aa.widen hw1) (Af.widen hw2) outa outf Ta (Tr₀ + 1) Tf T (phVal P.H P.H + 1) P W
    hBB, U, fun v st a w => valL P W st.2.1.1.1.nbrs v st.2.1.2.2 0 a w, hU1,
    fun N ℓ Q x y hR' hDm hℓ hmD hx hy hx2 hy2 v j j' hj hj' => ?_⟩
  have hne : ∀ v, ∃ u, N.G.Adj v u := noIso_of_diam hDm x.1.adj.ne
  have hc : N.toRot.Connected := connected_of_diam hDm x.1.adj.ne
  have hG : N.G.Connected := by
    have hn' : Nonempty (Fin n) := ⟨Q.r⟩
    exact { preconnected := fun u v => by
              obtain ⟨p, -⟩ := hDm u v
              exact ⟨p⟩ }
  have hdist : ∀ v, N.G.dist Q.r v + Q.m ≤ h := fun v => by
    rw [hh]
    obtain ⟨p, hp⟩ := hDm Q.r v
    have h1 := (SimpleGraph.dist_le p).trans hp
    have h2 := N.dist_lt_card hG Q.r v
    have h3 := Q.m_lt
    exact le_min (by omega) (by omega)
  have hAgg : AggSpec N (Aa.widen hw1) outa Ta sA kA b := fun inp hv v x hx κ => by
    rw [run_widen, hTa]
    exact hAa N inp hv v x hx κ
  have hid : ∀ d : N.G.Dart, idL (Af.widen hw2) outf Tf N d = outf d.fst (Af.run N.G N.rotList Tf d.fst) d.snd :=
    fun d => by
      unfold idL
      rw [run_widen]
  have hfaces : ∀ d d' : N.G.Dart, idL (Af.widen hw2) outf Tf N d = idL (Af.widen hw2) outf Tf N d' ↔
      N.toRot.faceOf d = N.toRot.faceOf d' := fun d d' => by
    rw [hid, hid, hTf]
    exact (hFf N hR' hDm d d').1
  have hidb : ∀ d, idL (Af.widen hw2) outf Tf N d < 2 ^ f := fun d => by
    rw [hid, hTf]
    have hff : Cf * logN n ^ cf ≤ f := by rw [hf]; exact Nat.mul_le_mul_left Cf hpow
    exact lt_of_lt_of_le (hFf N hR' hDm d d).2 (Nat.pow_le_pow_right (by norm_num) hff)
  have key := path_values (Aa.widen hw1) (Af.widen hw2) outa outf Ta Tf T P W N ℓ
    (C := Cr) (Cl := Cl) (cl := cl) (B₀ := B₀) (f := f) (k₀ := L) Q hx hy hx2 hy2 hNum hC
    (by rw [hP]; exact hq) (by rw [hP]; exact hU1) (by rw [hP]; show 1 ≤ s; omega) (by omega)
    (by rw [hP]; show Cr * (2 + H * (2 + 4 * h) + 1) ^ 6 ≤ s; omega)
    (by rw [hP]; show 2 * (U * (2 * n * n) * Wt) ≤ B₀; omega)
    (by rw [hP]; exact hcn) (by rw [hP]; exact hLb) (by rw [hP]; exact hWb)
    (by rw [hPH, hH]; omega) (by omega)
    (by omega) (by omega) (by omega) hAgg hfaces hidb (by omega) hG hne hR' hc hdist (by rw [hWt]; exact hℓ) v hj hj'
  obtain ⟨h1, h2⟩ := run_forcedAlg (Aa.widen hw1) (Af.widen hw2) outa outf Ta (Tr₀ + 1) Tf T (phVal P.H P.H + 1) P W
    hBB hT0 N (flagIn N ℓ Q.r Q.sp (some (x, y))) hround' v
  have hPU : (P.U : ℝ≥0∞) = U := by rw [hP]
  have hce' : cU P.U ^ (2 * P.H + 1) ≤ 1 + (e : ℝ≥0∞)⁻¹ := by rw [hP]; exact hce
  rw [hPU] at key
  beta_reduce
  rw [h1, h2]
  refine ⟨key.1, key.2.trans ?_⟩
  exact mul_le_mul_left (mul_le_mul_left hce' _) _

end Big

end SsspFlow.Congest
