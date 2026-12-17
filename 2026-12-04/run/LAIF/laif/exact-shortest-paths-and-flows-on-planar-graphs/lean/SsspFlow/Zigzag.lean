import SsspFlow.DualDist
import SsspFlow.RootPath

/-!
# The zigzag path through the portals

Let `R` be a simple path `v 0, …, v L` of a plane network `N`, with `L ≥ 1`, and let `a k` be the dart from
`v (k + 1)` back to `v k`. The two corners at `v (k + 1)` beside that edge are `corner (a k)` and
`corner (rot⁻¹ (a k))`; they lie in the two faces of the edge. The zigzag path is a simple path of the expansion
`N.xNet` that crosses every edge of `R` along its crown edge, and runs from one edge to the next along a ring edge,
on alternating sides.

* `Net.RPath`: the path `R`, given by its darts; `Net.RPath.ofAdj` builds it from the vertices.
* `Net.RPath.zig`: the zigzag list.
* `Net.RPath.zig_spec`: the list has no repeated node, consecutive nodes are adjacent in `N.xNet`, it has at most
  `8 L - 4` nodes, it starts at `corner (a 0)`, and it holds the two corners of every edge of `R`.
* `SPath.ofList`: a nonempty list without repeats whose consecutive nodes are adjacent is an `SPath` rooted at its
  first node.
* `Net.RPath.exists_spath`: the zigzag path as an `SPath` of the dual network, with at most `8 L - 5` edges.
* `triPath_zig`: on the triangle with the path `0, 1, 2` the hypotheses hold and the zigzag path holds two
  different corners.
-/

set_option autoImplicit false

namespace SsspFlow.Congest

open XNode Kind

/-! ### Lists that run along adjacent nodes -/

section LPath

variable {α : Type*}

/-- The list `l` runs from `x` to `y`, and consecutive entries are adjacent. -/
def LPath (G : SimpleGraph α) (l : List α) (x y : α) : Prop :=
  l.IsChain G.Adj ∧ l.head? = some x ∧ l.getLast? = some y

theorem LPath.append {G : SimpleGraph α} {l l' : List α} {x y x' y' : α} (h₁ : LPath G l x y)
    (h₂ : LPath G l' x' y') (h : G.Adj y x') : LPath G (l ++ l') x y' := by
  obtain ⟨c₁, hd₁, lt₁⟩ := h₁
  obtain ⟨c₂, hd₂, lt₂⟩ := h₂
  refine ⟨List.isChain_append.2 ⟨c₁, c₂, fun a ha b hb => ?_⟩, ?_, ?_⟩
  · rw [lt₁] at ha
    rw [hd₂] at hb
    cases ha
    cases hb
    exact h
  · cases l with
    | nil => simp at hd₁
    | cons a l => simpa using hd₁
  · rw [List.getLast?_append, lt₂]
    rfl

end LPath

namespace Net

variable {V : Type} [Fintype V] [DecidableEq V] (N : Net V)

/-- A simple path `v 0, …, v L` of the network, given by its darts: `a k` goes from `v (k + 1)` back to `v k`. -/
structure RPath where
  /-- The number of edges. -/
  L : ℕ
  /-- The vertices. -/
  v : ℕ → V
  /-- The darts, against the direction of the path. -/
  a : ℕ → N.G.Dart
  fst : ∀ k, k < L → (a k).fst = v (k + 1)
  snd : ∀ k, k < L → (a k).snd = v k
  inj : ∀ j k, j ≤ L → k ≤ L → v j = v k → j = k

/-- A simple path with at least one edge, from its vertices. -/
def RPath.ofAdj (v : ℕ → V) (L : ℕ) (hL : 1 ≤ L) (hadj : ∀ k, k < L → N.G.Adj (v k) (v (k + 1)))
    (inj : ∀ j k, j ≤ L → k ≤ L → v j = v k → j = k) : N.RPath where
  L := L
  v := v
  a k := if h : N.G.Adj (v (k + 1)) (v k) then ⟨(v (k + 1), v k), h⟩ else ⟨(v 1, v 0), (hadj 0 hL).symm⟩
  fst k hk := by simp [(hadj k hk).symm]
  snd k hk := by simp [(hadj k hk).symm]
  inj := inj

/-! ### Adjacency in the expansion -/

section Adj

variable {N}

theorem adj_c_m1 (x : N.G.Dart) : N.xNet.G.Adj (node corner x) (node m1 x) :=
  show _ ∈ N.xList _ by simp [xList]

theorem adj_m1_m2 (x : N.G.Dart) : N.xNet.G.Adj (node m1 x) (node m2 x) :=
  show _ ∈ N.xList _ by simp [xList]

theorem adj_m2_c (x : N.G.Dart) : N.xNet.G.Adj (node m2 x) (node corner (N.rotPerm.symm x)) :=
  show _ ∈ N.xList _ by simp [xList]

theorem adj_c_r1 (x : N.G.Dart) : N.xNet.G.Adj (node corner x) (node r1 x) :=
  show _ ∈ N.xList _ by simp [xList]

theorem adj_r1_r2 (x : N.G.Dart) : N.xNet.G.Adj (node r1 x) (node r2 x.symm) :=
  show _ ∈ N.xList _ by simp [xList]

theorem adj_r2_c (x : N.G.Dart) : N.xNet.G.Adj (node r2 x) (node corner (N.rotPerm.symm x)) :=
  show _ ∈ N.xList _ by simp [xList]

theorem adj_c_ctr (x : N.G.Dart) {u : V} (h : x.fst = u) : N.xNet.G.Adj (node corner x) (center u) := by
  subst h
  show _ ∈ N.xList _
  simp [xList]

end Adj

/-! ### The blocks -/

/-- The first node of the segment of the dart `A` on side `s`; the last node is the first node of the other side. -/
def zfirst (A : N.G.Dart) : Bool → XNode V N.G.Dart
  | false => node corner A
  | true => node corner (N.rotPerm.symm A)

/-- The last node of the connector to the dart `A'` on side `s`. -/
def clast (A' : N.G.Dart) : Bool → XNode V N.G.Dart
  | false => node r2 A'
  | true => node r1 A'

/-- The segment of the dart `A`: its crown edge between the two corners beside it, or the one corner if they
coincide. -/
def seg (A : N.G.Dart) : Bool → List (XNode V N.G.Dart)
  | false => if N.rotPerm.symm A = A then [node corner A]
      else [node corner A, node m1 A, node m2 A, node corner (N.rotPerm.symm A)]
  | true => if N.rotPerm.symm A = A then [node corner A]
      else [node corner (N.rotPerm.symm A), node m2 A, node m1 A, node corner A]

/-- The connector from the segment of `A` to the segment of the next dart `A'`: through the centre to the corner
of the reverse of `A'` on the same bank, unless the segment ends there, and along a ring edge. -/
def con (A A' : N.G.Dart) : Bool → List (XNode V N.G.Dart)
  | false => (if A'.symm = N.rotPerm.symm A then [] else [center A.fst, node corner A'.symm]) ++
      [node r1 A'.symm, node r2 A']
  | true => (if N.rotPerm.symm A'.symm = A then [] else [center A.fst, node corner (N.rotPerm.symm A'.symm)]) ++
      [node r2 A'.symm, node r1 A']

/-- The blocks `k, …, k + n` of the zigzag path, block `k` on side `s`, with alternating sides. -/
def zigFrom (a : ℕ → N.G.Dart) : ℕ → ℕ → Bool → List (XNode V N.G.Dart)
  | 0, k, s => N.seg (a k) s
  | n + 1, k, s => (N.seg (a k) s ++ N.con (a k) (a (k + 1)) s) ++ zigFrom a n (k + 1) (!s)

variable {N}

theorem seg_link (A : N.G.Dart) (s : Bool) : LPath N.xNet.G (N.seg A s) (N.zfirst A s) (N.zfirst A (!s)) := by
  cases s <;> simp only [seg, zfirst, Bool.not_false, Bool.not_true] <;> split_ifs with h
  · exact ⟨List.isChain_singleton _, rfl, by simp [h]⟩
  · exact ⟨.cons_cons (adj_c_m1 A) (.cons_cons (adj_m1_m2 A) (.cons_cons (adj_m2_c A) (.singleton _))), rfl, rfl⟩
  · exact ⟨List.isChain_singleton _, by simp [h], rfl⟩
  · exact ⟨.cons_cons (adj_m2_c A).symm (.cons_cons (adj_m1_m2 A).symm (.cons_cons (adj_c_m1 A).symm
      (.singleton _))), rfl, rfl⟩

theorem con_link {A A' : N.G.Dart} (hs : A'.snd = A.fst) (s : Bool) :
    ∃ c, LPath N.xNet.G (N.con A A' s) c (N.clast A' s) ∧ N.xNet.G.Adj (N.zfirst A (!s)) c := by
  have h12 : N.xNet.G.Adj (node r1 A'.symm) (node r2 A') := by
    simpa using adj_r1_r2 A'.symm
  have hf : A'.symm.fst = A.fst := hs
  have h21 : N.xNet.G.Adj (node r2 A'.symm) (node r1 A') := show _ ∈ N.xList _ by simp [xList]
  cases s <;> simp only [con, zfirst, clast, Bool.not_false, Bool.not_true] <;> split_ifs with h
  · refine ⟨_, ⟨.cons_cons h12 (.singleton _), rfl, rfl⟩, ?_⟩
    rw [← h]
    exact adj_c_r1 _
  · exact ⟨_, ⟨.cons_cons (adj_c_ctr _ hf).symm (.cons_cons (adj_c_r1 _) (.cons_cons h12 (.singleton _))),
      rfl, rfl⟩, adj_c_ctr _ rfl⟩
  · refine ⟨_, ⟨.cons_cons h21 (.singleton _), rfl, rfl⟩, ?_⟩
    have := (adj_r2_c A'.symm).symm
    rwa [h] at this
  · exact ⟨_, ⟨.cons_cons (adj_c_ctr (N.rotPerm.symm A'.symm) hf).symm (.cons_cons (adj_r2_c _).symm
      (.cons_cons h21 (.singleton _))), rfl, rfl⟩, adj_c_ctr _ rfl⟩

theorem clast_adj (A' : N.G.Dart) (s : Bool) : N.xNet.G.Adj (N.clast A' s) (N.zfirst A' (!s)) := by
  cases s
  · exact adj_r2_c A'
  · exact (adj_c_r1 A').symm

/-- **Lemma Z1.** The blocks form a list of adjacent nodes that starts at the first node of its first segment. -/
theorem zigFrom_link (a : ℕ → N.G.Dart) : ∀ (n k : ℕ) (s : Bool),
    (∀ j, k ≤ j → j < k + n → (a (j + 1)).snd = (a j).fst) →
    ∃ y, LPath N.xNet.G (N.zigFrom a n k s) (N.zfirst (a k) s) y
  | 0, k, s, _ => ⟨_, seg_link (a k) s⟩
  | n + 1, k, s, h => by
    obtain ⟨c, hc, hadj⟩ := con_link (h k le_rfl (by omega)) s
    obtain ⟨y, hy⟩ := zigFrom_link a n (k + 1) (!s) fun j hj hj' => h j (by omega) (by omega)
    exact ⟨y, (((seg_link (a k) s).append hc hadj).append hy (clast_adj _ s))⟩

theorem length_seg (A : N.G.Dart) (s : Bool) : (N.seg A s).length ≤ 4 := by
  cases s <;> simp only [seg] <;> split_ifs <;> simp

theorem length_con (A A' : N.G.Dart) (s : Bool) : (N.con A A' s).length ≤ 4 := by
  cases s <;> simp only [con] <;> split_ifs <;> simp

theorem length_zigFrom (a : ℕ → N.G.Dart) : ∀ (n k : ℕ) (s : Bool), (N.zigFrom a n k s).length ≤ 8 * n + 4
  | 0, k, s => by simpa [zigFrom] using length_seg (a k) s
  | n + 1, k, s => by
    have h1 := length_seg (a k) s
    have h2 := length_con (a k) (a (k + 1)) s
    have h3 := length_zigFrom a n (k + 1) (!s)
    simp only [zigFrom, List.length_append]
    omega

theorem mem_seg (A : N.G.Dart) (s : Bool) :
    node corner A ∈ N.seg A s ∧ node corner (N.rotPerm.symm A) ∈ N.seg A s := by
  cases s <;> simp only [seg] <;> split_ifs with h <;> simp [h]

theorem mem_zigFrom (a : ℕ → N.G.Dart) : ∀ (n k : ℕ) (s : Bool) (j : ℕ), k ≤ j → j ≤ k + n →
    node corner (a j) ∈ N.zigFrom a n k s ∧ node corner (N.rotPerm.symm (a j)) ∈ N.zigFrom a n k s
  | 0, k, s, j, h1, h2 => by
    obtain rfl : j = k := by omega
    exact mem_seg (a j) s
  | n + 1, k, s, j, h1, h2 => by
    simp only [zigFrom, List.mem_append]
    rcases eq_or_lt_of_le h1 with rfl | h
    · exact ⟨Or.inl (Or.inl (mem_seg _ s).1), Or.inl (Or.inl (mem_seg _ s).2)⟩
    · have := mem_zigFrom a n (k + 1) (!s) j (by omega) (by omega)
      exact ⟨Or.inr this.1, Or.inr this.2⟩

/-! ### No repeated node -/

/-- The nodes of block `i - 1` belong to the vertex `v i`: the centre, the crown nodes of the darts at `v i`, and
the ring nodes of the two darts between `v i` and `v (i + 1)`. -/
def RPath.Own (R : N.RPath) (i : ℕ) : XNode V N.G.Dart → Prop
  | center u => u = R.v i
  | node k x =>
    match k with
    | r1 | r2 => i + 1 ≤ R.L ∧
        ((x.fst = R.v i ∧ x.snd = R.v (i + 1)) ∨ (x.fst = R.v (i + 1) ∧ x.snd = R.v i))
    | _ => x.fst = R.v i

theorem RPath.own_unique (R : N.RPath) {i j : ℕ} (hi : i ≤ R.L) (hj : j ≤ R.L) {z : XNode V N.G.Dart}
    (h₁ : R.Own i z) (h₂ : R.Own j z) : i = j := by
  have ring : ∀ x : N.G.Dart, i + 1 ≤ R.L ∧
      ((x.fst = R.v i ∧ x.snd = R.v (i + 1)) ∨ (x.fst = R.v (i + 1) ∧ x.snd = R.v i)) →
      j + 1 ≤ R.L ∧ ((x.fst = R.v j ∧ x.snd = R.v (j + 1)) ∨ (x.fst = R.v (j + 1) ∧ x.snd = R.v j)) →
      i = j := by
    rintro x ⟨hi', h⟩ ⟨hj', h'⟩
    rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases h' with ⟨e3, e4⟩ | ⟨e3, e4⟩
    · exact R.inj i j hi hj (e1.symm.trans e3)
    · have := R.inj i (j + 1) hi hj' (e1.symm.trans e3)
      have := R.inj (i + 1) j hi' hj (e2.symm.trans e4)
      omega
    · have := R.inj (i + 1) j hi' hj (e1.symm.trans e3)
      have := R.inj i (j + 1) hi hj' (e2.symm.trans e4)
      omega
    · exact R.inj i j hi hj (e2.symm.trans e4)
  cases z with
  | center u => exact R.inj i j hi hj (h₁.symm.trans h₂)
  | node k x =>
    cases k
    · exact R.inj i j hi hj (Eq.symm h₁ |>.trans h₂)
    · exact R.inj i j hi hj (Eq.symm h₁ |>.trans h₂)
    · exact R.inj i j hi hj (Eq.symm h₁ |>.trans h₂)
    · exact ring x h₁ h₂
    · exact ring x h₁ h₂

theorem RPath.own_seg (R : N.RPath) {k : ℕ} (hk : k < R.L) (s : Bool) :
    ∀ z ∈ N.seg (R.a k) s, R.Own (k + 1) z := by
  have h1 : (R.a k).fst = R.v (k + 1) := R.fst k hk
  have h2 : (N.rotPerm.symm (R.a k)).fst = R.v (k + 1) := h1
  cases s <;> simp only [seg] <;> split_ifs <;> simp [RPath.Own, h1, h2]

theorem RPath.own_con (R : N.RPath) {k : ℕ} (hk : k + 1 < R.L) (s : Bool) :
    ∀ z ∈ N.con (R.a k) (R.a (k + 1)) s, R.Own (k + 1) z := by
  have h1 : (R.a k).fst = R.v (k + 1) := R.fst k (by omega)
  have h3 : (R.a (k + 1)).fst = R.v (k + 1 + 1) := R.fst (k + 1) hk
  have h4 : (R.a (k + 1)).snd = R.v (k + 1) := R.snd (k + 1) hk
  have h7 : (N.rotPerm.symm (R.a (k + 1)).symm).fst = R.v (k + 1) := h4
  have hL : k + 1 + 1 ≤ R.L := hk
  cases s <;> simp only [con] <;> split_ifs <;> simp [RPath.Own, h1, h3, h4, h7, hL]

theorem RPath.own_zigFrom (R : N.RPath) : ∀ (n k : ℕ) (s : Bool), k + n < R.L →
    ∀ z ∈ N.zigFrom R.a n k s, ∃ j, k ≤ j ∧ j ≤ k + n ∧ R.Own (j + 1) z
  | 0, k, s, h, z, hz => ⟨k, le_rfl, le_rfl, R.own_seg (by omega) s z hz⟩
  | n + 1, k, s, h, z, hz => by
    simp only [zigFrom, List.mem_append] at hz
    rcases hz with (hz | hz) | hz
    · exact ⟨k, le_rfl, by omega, R.own_seg (by omega) s z hz⟩
    · exact ⟨k, le_rfl, by omega, R.own_con (by omega) s z hz⟩
    · obtain ⟨j, h1, h2, h3⟩ := R.own_zigFrom n (k + 1) (!s) (by omega) z hz
      exact ⟨j, by omega, by omega, h3⟩

theorem nodup_seg (A : N.G.Dart) (s : Bool) : (N.seg A s).Nodup := by
  by_cases h : N.rotPerm.symm A = A
  · cases s <;> simp [seg, h]
  · have h1 : A ≠ N.rotPerm.symm A := fun e => h e.symm
    cases s <;> simp [seg, h, h1]

theorem nodup_block {A A' : N.G.Dart} (hne : A ≠ A'.symm) (s : Bool) : (N.seg A s ++ N.con A A' s).Nodup := by
  have hne' : A'.symm ≠ A := Ne.symm hne
  by_cases h : N.rotPerm.symm A = A
  · cases s
    · simp [seg, con, h, hne, hne']
    · by_cases h' : N.rotPerm.symm A'.symm = A
      · exact absurd (N.rotPerm.symm.injective (h'.trans h.symm)) hne'
      · have h2 : A ≠ N.rotPerm.symm A'.symm := fun e => h' e.symm
        simp [seg, con, h, h', h2, hne]
  · have h1 : A ≠ N.rotPerm.symm A := fun e => h e.symm
    cases s
    · by_cases h' : A'.symm = N.rotPerm.symm A
      · simp [seg, con, h, h', h1]
      · have h2 : N.rotPerm.symm A ≠ A'.symm := fun e => h' e.symm
        simp [seg, con, h, h', h1, h2, hne]
    · by_cases h' : N.rotPerm.symm A'.symm = A
      · simp [seg, con, h, h']
      · have h2 : A ≠ N.rotPerm.symm A'.symm := fun e => h' e.symm
        simp [seg, con, h, h', h2, hne]

/-- **Lemma Z2.** The blocks of a simple path have no repeated node. -/
theorem RPath.nodup_zigFrom (R : N.RPath) : ∀ (n k : ℕ) (s : Bool), k + n < R.L → (N.zigFrom R.a n k s).Nodup
  | 0, k, s, _ => nodup_seg _ s
  | n + 1, k, s, h => by
    have hne : R.a k ≠ (R.a (k + 1)).symm := fun e => by
      have h1 : R.v k = R.v (k + 1 + 1) := by
        rw [← R.snd k (by omega), e]
        exact R.fst (k + 1) (by omega)
      have := R.inj k (k + 1 + 1) (by omega) (by omega) h1
      omega
    refine List.nodup_append.2 ⟨nodup_block hne s, R.nodup_zigFrom n (k + 1) (!s) (by omega), ?_⟩
    intro z hz w hw e
    subst e
    have h1 : R.Own (k + 1) z := by
      rcases List.mem_append.1 hz with hz | hz
      · exact R.own_seg (by omega) s z hz
      · exact R.own_con (by omega) s z hz
    obtain ⟨j, hj1, hj2, hj3⟩ := R.own_zigFrom n (k + 1) (!s) (by omega) z hw
    have := R.own_unique (by omega) (by omega) h1 hj3
    omega

/-! ### The zigzag path -/

/-- The zigzag path of `R`. -/
def RPath.zig (R : N.RPath) : List (XNode V N.G.Dart) := N.zigFrom R.a (R.L - 1) 0 false

/-- **Lemmas Z1 to Z3.** The zigzag path of a simple path with `L ≥ 1` edges has no repeated node, its consecutive
nodes are adjacent in the expansion, it has at most `8 L - 4` nodes, it starts at the corner of the first dart, and
it holds the two corners beside every edge of the path. -/
theorem RPath.zig_spec (R : N.RPath) (hL : 1 ≤ R.L) :
    R.zig.Nodup ∧ R.zig.IsChain N.xNet.G.Adj ∧ R.zig.length + 4 ≤ 8 * R.L ∧
      R.zig.head? = some (node corner (R.a 0)) ∧
      ∀ k, k < R.L → node corner (R.a k) ∈ R.zig ∧ node corner (N.rotPerm.symm (R.a k)) ∈ R.zig := by
  obtain ⟨y, hy⟩ := zigFrom_link R.a (R.L - 1) 0 false fun j _ hj => by
    rw [R.snd (j + 1) (by omega), R.fst j (by omega)]
  have hlen := length_zigFrom R.a (R.L - 1) 0 false
  refine ⟨R.nodup_zigFrom _ _ _ (by omega), hy.1, ?_, hy.2.1, fun k hk => mem_zigFrom R.a _ _ _ k (by omega) (by omega)⟩
  show (N.zigFrom R.a (R.L - 1) 0 false).length + 4 ≤ 8 * R.L
  omega

end Net

/-! ### From a list to a path -/

section OfList

variable {n : ℕ} {N : Net (Fin n)}

theorem getD_of_lt {α : Type*} (l : List α) (d : α) {j : ℕ} (hj : j < l.length) : l.getD j d = l[j] := by
  simp [List.getD_eq_getElem?_getD, hj]

/-- A nonempty list without repeats whose consecutive nodes are adjacent is a path, rooted at its first node. -/
def SPath.ofList (l : List (Fin n)) (hne : l ≠ []) (hnd : l.Nodup) (hch : l.IsChain N.G.Adj) : SPath N where
  m := l.length - 1
  s j := l.getD j (l.head hne)
  i := 0
  hi := Nat.zero_le _
  inj j k hj hk h := by
    have hl : 0 < l.length := List.length_pos_iff.2 hne
    rw [getD_of_lt _ _ (by omega), getD_of_lt _ _ (by omega)] at h
    exact (hnd.getElem_inj_iff).1 h
  adj j hj := by
    rw [getD_of_lt _ _ (by omega), getD_of_lt _ _ (by omega)]
    exact hch.getElem j (by omega)

theorem SPath.ofList_mem (l : List (Fin n)) (hne : l ≠ []) (hnd : l.Nodup) (hch : l.IsChain N.G.Adj)
    {x : Fin n} (hx : x ∈ l) :
    ∃ j, j ≤ (SPath.ofList (N := N) l hne hnd hch).m ∧ (SPath.ofList (N := N) l hne hnd hch).s j = x := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  exact ⟨j, by show j ≤ l.length - 1; omega, getD_of_lt _ _ hj⟩

theorem SPath.ofList_zero (l : List (Fin n)) (hne : l ≠ []) (hnd : l.Nodup) (hch : l.IsChain N.G.Adj)
    {x : Fin n} (hx : l.head? = some x) : (SPath.ofList (N := N) l hne hnd hch).s 0 = x := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a l =>
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    rfl

end OfList

namespace Net

variable {V : Type} [Fintype V] [DecidableEq V] {N : Net V}

/-- **The zigzag path in the dual network.** For a simple path with `1 ≤ L` edges, the dual network has a path
with at most `8 L - 5` edges, rooted at its first node, the corner of the first dart, through the two corners
beside every edge of the path. -/
theorem RPath.exists_spath (R : N.RPath) (hL : 1 ≤ R.L) {n : ℕ} (e : V × V × Kind ≃ Fin n) :
    ∃ Q : SPath (dualNet N e), Q.i = 0 ∧ Q.m + 5 ≤ 8 * R.L ∧ Q.s 0 = idx N e corner (R.a 0) ∧
      ∀ k, k < R.L → (∃ j, j ≤ Q.m ∧ Q.s j = idx N e corner (R.a k)) ∧
        ∃ j, j ≤ Q.m ∧ Q.s j = idx N e corner (N.rotPerm.symm (R.a k)) := by
  obtain ⟨hnd, hch, hlen, hhd, hmem⟩ := R.zig_spec hL
  have hinj : Function.Injective (xPad N e).ι := Function.LeftInverse.injective (xPad N e).back_ι
  have hne : R.zig.map (xPad N e).ι ≠ [] := by
    intro h
    rw [List.map_eq_nil_iff] at h
    rw [h] at hhd
    simp at hhd
  have hnd' := hnd.map hinj
  have hch' : (R.zig.map (xPad N e).ι).IsChain (dualNet N e).G.Adj :=
    List.isChain_map_of_isChain _ (fun _ _ h => padNet_adj_ι (P := xPad N e) (N₀ := N.xNet) h) hch
  refine ⟨SPath.ofList _ hne hnd' hch', rfl, ?_, ?_, fun k hk => ⟨?_, ?_⟩⟩
  · show (R.zig.map (xPad N e).ι).length - 1 + 5 ≤ 8 * R.L
    rw [List.length_map]
    omega
  · exact SPath.ofList_zero _ hne hnd' hch' (by rw [List.head?_map, hhd]; rfl)
  · exact SPath.ofList_mem _ hne hnd' hch' (List.mem_map.2 ⟨_, (hmem k hk).1, rfl⟩)
  · exact SPath.ofList_mem _ hne hnd' hch' (List.mem_map.2 ⟨_, (hmem k hk).2, rfl⟩)

end Net

/-! ### An instance -/

/-- The path `0, 1, 2` of the triangle. -/
def triPath : triNet.RPath :=
  Net.RPath.ofAdj triNet (fun k => if k = 0 then 0 else if k = 1 then 1 else 2) 2 (by norm_num)
    (fun k hk => by interval_cases k <;> decide)
    (fun j k hj hk => by interval_cases j <;> interval_cases k <;> decide)

/-- **The hypotheses of `zig_spec` hold, and its conclusion has content.** On the triangle with the path
`0, 1, 2`, the zigzag path has no repeated node, its consecutive nodes are adjacent, and it holds the two corners
beside the first edge, which are different nodes. -/
theorem triPath_zig :
    1 ≤ triPath.L ∧ triPath.zig.Nodup ∧ triPath.zig.IsChain triNet.xNet.G.Adj ∧
      node corner (triPath.a 0) ∈ triPath.zig ∧
      node corner (triNet.rotPerm.symm (triPath.a 0)) ∈ triPath.zig ∧
      (node corner (triNet.rotPerm.symm (triPath.a 0)) : XNode (Fin 3) triNet.G.Dart) ≠ node corner (triPath.a 0) := by
  have hL : 1 ≤ triPath.L := by decide
  obtain ⟨h1, h2, -, -, h5⟩ := triPath.zig_spec hL
  have hfix : ∀ x : triNet.G.Dart, triNet.rotPerm.symm x ≠ x := by decide
  refine ⟨hL, h1, h2, (h5 0 (by decide)).1, (h5 0 (by decide)).2, fun h => ?_⟩
  injection h with _ h
  exact hfix _ h

end SsspFlow.Congest
