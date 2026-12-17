import Mathlib

/-!
# Combinatorial facts behind the quantum lower bounds for stable matching

Ranks are natural numbers, rank `0` being the first choice; a man `m` and a woman `w` block a
perfect matching `μ` if each ranks the other below its partner.

* `master_unique`: with a master list (all women rank the men in the same strict order), there is
  at most one stable matching.
* The family of Theorem 1 (`rkF`, `master`, `target`): `target_stable`, `family_unique` and
  `family_determines` show that the unique stable matching is `d_s ↦ t_s`, `m_i ↦ f_{σ(i)}`, so it
  determines `σ`. `rank_row`, `rank_col`, `list_row`, `list_col` and `list_rank` give the locality of
  the rank and list queries to the men `m_i`.
* `c0_bounds`, `schur_value`, `adv_ratio`, `final_bound`: the arithmetic of the adversary bound.
* `no_short_both`, `g_at_most_two`: the arithmetic of the verification lower bound (Theorem 4(b)).
* The instance `S_h` of Proposition 5 (`rkSM`, `rkSW`): `sh_stable_iff` shows that a matching is
  stable exactly when woman `w_j` holds `m_{j+1}` (indices mod `h`), so the stable matching is unique
  and `m_0 ↦ w_{h-1}`, `m_i ↦ w_{i-1}`.
* Non-vacuity: `family_example_not_stable`, `sh_exists`, `sh_refl_not_stable`.
-/

namespace StableMatchLB

open Function

section Stable

variable {M W : Type*}

/-- `μ` is stable for the men's ranks `rkM` and the women's ranks `rkW`: no man `m` and woman `w`
rank each other below their partners. -/
def Stable (rkM : M → W → ℕ) (rkW : W → M → ℕ) (μ : M ≃ W) : Prop :=
  ∀ m w, ¬ (rkM m w < rkM m (μ m) ∧ rkW w m < rkW w (μ.symm w))

/-- With strict lists for the men and a master list `mr` shared by all women, two stable matchings
are equal. The proof is the induction along the master list behind serial dictatorship. -/
theorem master_unique (rkM : M → W → ℕ) (mr : M → ℕ) (hinj : ∀ m, Injective (rkM m))
    (hmr : Injective mr) {μ ν : M ≃ W} (hμ : Stable rkM (fun _ => mr) μ)
    (hν : Stable rkM (fun _ => mr) ν) : μ = ν := by
  have key : ∀ n, ∀ m, mr m = n → μ m = ν m := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro m hm
      by_contra hne
      have hlt : rkM m (μ m) ≠ rkM m (ν m) := fun h => hne (hinj m h)
      rcases Nat.lt_or_gt_of_ne hlt with h | h
      · -- `m` prefers `μ m`; its partner in `ν` is `m''`
        have hm'' : ν (ν.symm (μ m)) = μ m := by simp
        have hne'' : ν.symm (μ m) ≠ m := by
          intro e; apply hne; rw [← e, hm'', e]
        rcases Nat.lt_or_gt_of_ne (fun e => hne'' (hmr e)) with h2 | h2
        · have := ih _ (hm ▸ h2) _ rfl
          apply hne''
          apply μ.injective
          rw [this, hm'']
        · exact hν m (μ m) ⟨h, h2⟩
      · have hm'' : μ (μ.symm (ν m)) = ν m := by simp
        have hne'' : μ.symm (ν m) ≠ m := by
          intro e; apply hne; rw [← hm'', e]
        rcases Nat.lt_or_gt_of_ne (fun e => hne'' (hmr e)) with h2 | h2
        · have := ih _ (hm ▸ h2) _ rfl
          apply hne''
          apply ν.injective
          rw [← this, hm'']
        · exact hμ m (ν m) ⟨h, h2⟩
  exact Equiv.ext fun m => key _ m rfl

end Stable

/-! ## The lower-bound family of Theorem 1

Men `m_i = inl i` and `d_s = inr s`, women `t_s = inl s` and `f_c = inr c`, for `i, s, c < K`.
Positions in a list are counted from `0`, so the base list `(t_1, ..., t_K, f_1, ..., f_K)` puts
`t_s` at position `s` and `f_c` at position `K + c`. -/

section Family

variable {K : ℕ}

/-- The position of a woman in the base list. -/
def pos (w : Fin K ⊕ Fin K) : ℕ := (finSumFinEquiv w : Fin (K + K)).val

@[simp] theorem pos_inl (s : Fin K) : pos (Sum.inl s : Fin K ⊕ Fin K) = s := by simp [pos]

@[simp] theorem pos_inr (c : Fin K) : pos (Sum.inr c : Fin K ⊕ Fin K) = K + c := by
  simp [pos, Nat.add_comm]

theorem pos_injective : Injective (pos (K := K)) :=
  fun _ _ h => finSumFinEquiv.injective (Fin.ext h)

/-- The exchange in the list of `m_i`: `f_{σ(i)}` moves to position `p_i` and `t_{p_i}` to
position `K + σ(i)`. -/
def swapI (σ : Equiv.Perm (Fin K)) (p : Fin K → Fin K) (i : Fin K) :
    Equiv.Perm (Fin K ⊕ Fin K) :=
  Equiv.swap (Sum.inl (p i)) (Sum.inr (σ i))

/-- The men's ranks of the instance `(σ, p)`. The list of `d_s` starts with `t_s` and continues
in base order. -/
def rkF (σ : Equiv.Perm (Fin K)) (p : Fin K → Fin K) : Fin K ⊕ Fin K → Fin K ⊕ Fin K → ℕ
  | Sum.inl i, w => pos (swapI σ p i w)
  | Sum.inr s, w => if w = Sum.inl s then 0 else pos w + 1

/-- The master list of the women: `d_1 > ... > d_K > m_1 > ... > m_K`. -/
def master : Fin K ⊕ Fin K → ℕ
  | Sum.inl i => K + i
  | Sum.inr s => s

/-- The matching `m_i ↦ f_{σ(i)}`, `d_s ↦ t_s`. -/
def target (σ : Equiv.Perm (Fin K)) : (Fin K ⊕ Fin K) ≃ (Fin K ⊕ Fin K) :=
  (Equiv.sumCongr σ (Equiv.refl _)).trans (Equiv.sumComm _ _)

@[simp] theorem target_inl (σ : Equiv.Perm (Fin K)) (i : Fin K) :
    target σ (Sum.inl i) = Sum.inr (σ i) := rfl

@[simp] theorem target_inr (σ : Equiv.Perm (Fin K)) (s : Fin K) :
    target σ (Sum.inr s) = Sum.inl s := rfl

@[simp] theorem target_symm_inl (σ : Equiv.Perm (Fin K)) (s : Fin K) :
    (target σ).symm (Sum.inl s) = Sum.inr s := by
  rw [Equiv.symm_apply_eq]; rfl

@[simp] theorem target_symm_inr (σ : Equiv.Perm (Fin K)) (c : Fin K) :
    (target σ).symm (Sum.inr c) = Sum.inl (σ.symm c) := by
  rw [Equiv.symm_apply_eq]; simp

theorem rkF_injective (σ : Equiv.Perm (Fin K)) (p : Fin K → Fin K) (m : Fin K ⊕ Fin K) :
    Injective (rkF σ p m) := by
  rcases m with i | s
  · exact pos_injective.comp (swapI σ p i).injective
  · intro w1 w2 h
    simp only [rkF] at h
    split_ifs at h with h1 h2 h2 <;>
      first
      | (rw [h1, h2])
      | omega
      | exact pos_injective (by omega)

theorem master_injective : Injective (master (K := K)) := by
  intro a b h
  rcases a with i | s <;> rcases b with j | t <;> simp only [master] at h
  · exact congrArg _ (Fin.ext (by omega))
  · omega
  · omega
  · exact congrArg _ (Fin.ext h)

/-- The matching `m_i ↦ f_{σ(i)}`, `d_s ↦ t_s` is stable. -/
theorem target_stable (σ : Equiv.Perm (Fin K)) (p : Fin K → Fin K) :
    Stable (rkF σ p) (fun _ => master) (target σ) := by
  rintro m w ⟨h1, h2⟩
  rcases m with i | s
  · rcases w with s | c
    · simp only [master, target_symm_inl] at h2
      omega
    · have e1 : swapI σ p i (Sum.inr (σ i)) = Sum.inl (p i) := Equiv.swap_apply_right _ _
      by_cases hc : c = σ i
      · subst hc
        exact lt_irrefl _ h1
      · have e2 : swapI σ p i (Sum.inr c) = Sum.inr c :=
          Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hc])
        simp only [rkF, target_inl, e1, e2, pos_inl, pos_inr] at h1
        omega
  · simp [rkF] at h1

/-- The stable matching of the instance `(σ, p)` is unique. -/
theorem family_unique (σ : Equiv.Perm (Fin K)) (p : Fin K → Fin K)
    {ν : (Fin K ⊕ Fin K) ≃ (Fin K ⊕ Fin K)} (hν : Stable (rkF σ p) (fun _ => master) ν) :
    ν = target σ :=
  (master_unique _ _ (rkF_injective σ p) master_injective (target_stable σ p) hν).symm

/-- A matching that is stable for two inputs `(σ, p)` and `(σ', p')` forces `σ = σ'`: every
algorithm that outputs a stable matching determines `σ`. -/
theorem family_determines {σ σ' : Equiv.Perm (Fin K)} {p p' : Fin K → Fin K}
    {ν : (Fin K ⊕ Fin K) ≃ (Fin K ⊕ Fin K)} (h : Stable (rkF σ p) (fun _ => master) ν)
    (h' : Stable (rkF σ' p') (fun _ => master) ν) : σ = σ' := by
  have e := (family_unique σ p h).symm.trans (family_unique σ' p' h')
  ext i
  have := congrArg (· (Sum.inl i)) e
  simp only [target_inl, Sum.inr.injEq] at this
  rw [this]

/-- Stability has content: in the instance with `K = 1`, matching `m_1` with `t_1` and `d_1` with
`f_1` is not stable. -/
theorem family_example_not_stable :
    ¬ Stable (rkF (1 : Equiv.Perm (Fin 1)) id) (fun _ => master)
      ((target 1).trans (Equiv.sumComm _ _)) := by
  intro h
  have := congrArg (· (Sum.inl (0 : Fin 1))) (family_unique _ _ h)
  simp at this

/-- Rank query `R(m_i, t_s)` (a row query for `s`): it depends only on whether `p_i = s`, and on
`σ(i)` when it does. -/
theorem rank_row (σ : Equiv.Perm (Fin K)) (p : Fin K → Fin K) (i s : Fin K) :
    rkF σ p (Sum.inl i) (Sum.inl s) = if p i = s then K + σ i else s := by
  simp only [rkF, swapI]
  split_ifs with h
  · subst h; simp
  · rw [Equiv.swap_apply_of_ne_of_ne (by simpa [eq_comm] using h) (by simp)]; simp

/-- Rank query `R(m_i, f_c)` (a column query for `c`): it depends only on whether `σ(i) = c`, and
on `p_i` when it does. -/
theorem rank_col (σ : Equiv.Perm (Fin K)) (p : Fin K → Fin K) (i c : Fin K) :
    rkF σ p (Sum.inl i) (Sum.inr c) = if σ i = c then ((p i : Fin K) : ℕ) else K + c := by
  simp only [rkF, swapI]
  split_ifs with h
  · subst h; simp
  · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa [eq_comm] using h)]; simp

/-- The list oracle of `m_i`: the woman at position `j`. -/
def listF (σ : Equiv.Perm (Fin K)) (p : Fin K → Fin K) (i : Fin K) (j : Fin (K + K)) :
    Fin K ⊕ Fin K :=
  swapI σ p i (finSumFinEquiv.symm j)

/-- The list and rank oracles agree: the woman at position `j` has rank `j`. -/
theorem list_rank (σ : Equiv.Perm (Fin K)) (p : Fin K → Fin K) (i : Fin K) (j : Fin (K + K)) :
    rkF σ p (Sum.inl i) (listF σ p i j) = j := by
  simp [rkF, listF, pos, swapI, Equiv.swap_apply_self]

/-- List query `L(m_i, s)` for a position `s < K` (a row query for `s`). -/
theorem list_row (σ : Equiv.Perm (Fin K)) (p : Fin K → Fin K) (i s : Fin K) :
    listF σ p i (Fin.castAdd K s) = if p i = s then Sum.inr (σ i) else Sum.inl s := by
  simp only [listF, swapI, finSumFinEquiv_symm_apply_castAdd]
  split_ifs with h
  · subst h; simp
  · exact Equiv.swap_apply_of_ne_of_ne (by simpa [eq_comm] using h) (by simp)

/-- List query `L(m_i, K + c)` (a column query for `c`). -/
theorem list_col (σ : Equiv.Perm (Fin K)) (p : Fin K → Fin K) (i c : Fin K) :
    listF σ p i (Fin.natAdd K c) = if σ i = c then Sum.inl (p i) else Sum.inr c := by
  simp only [listF, swapI, finSumFinEquiv_symm_apply_natAdd]
  split_ifs with h
  · subst h; simp
  · exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa [eq_comm] using h)

end Family

/-! ## Arithmetic of the adversary bound -/

section Adversary

/-- The constant `(1 - 2√(2/9))/2` of the spectral adversary bound at error `1/3`. -/
noncomputable def c0 : ℝ := (1 - 2 * Real.sqrt (2 / 9)) / 2

/-- `0.02855 < c0 < 0.0286`. -/
theorem c0_bounds : (0.02855 : ℝ) < c0 ∧ c0 < 0.0286 := by
  have h1 : (0.4714 : ℝ) < Real.sqrt (2 / 9) := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h2 : Real.sqrt (2 / 9) < (0.47145 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold c0
  constructor <;> linarith

/-- The Schur test with row sums `(K - 1)³` and `(K - 1)²` gives `(K - 1)^{5/2}`. -/
theorem schur_value (K : ℝ) (hK : 1 ≤ K) :
    Real.sqrt ((K - 1) ^ 3 * (K - 1) ^ 2) = (K - 1) ^ 2 * Real.sqrt (K - 1) := by
  have h0 : 0 ≤ K - 1 := by linarith
  rw [show (K - 1) ^ 3 * (K - 1) ^ 2 = ((K - 1) ^ 2) ^ 2 * (K - 1) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- `‖Γ‖ / max_q ‖Γ_q‖` with `‖Γ‖ = C(K, 2)(K - 1)²` and `‖Γ_q‖ ≤ (K - 1)^{5/2}` equals
`K (K - 1)^{1/2} / 2`. -/
theorem adv_ratio (K : ℝ) (hK : 2 ≤ K) :
    (K * (K - 1) / 2 * (K - 1) ^ 2) / ((K - 1) ^ 2 * Real.sqrt (K - 1)) =
      K * Real.sqrt (K - 1) / 2 := by
  have hs : 0 < Real.sqrt (K - 1) := Real.sqrt_pos.2 (by linarith)
  have hsq : Real.sqrt (K - 1) ^ 2 = K - 1 := Real.sq_sqrt (by linarith)
  rw [div_eq_iff (mul_pos (pow_pos (by linarith) 2) hs).ne',
    show K * Real.sqrt (K - 1) / 2 * ((K - 1) ^ 2 * Real.sqrt (K - 1)) =
      K * (K - 1) ^ 2 * Real.sqrt (K - 1) ^ 2 / 2 by ring, hsq]
  ring

/-- With `n = 2K`, the bound `c0 · K (K - 1)^{1/2} / 2` is at least `0.005 n^{3/2} - n/2`. -/
theorem final_bound (K : ℝ) (hK : 1 ≤ K) :
    0.005 * (2 * K) * Real.sqrt (2 * K) - K ≤ c0 * (K * Real.sqrt (K - 1)) / 2 := by
  obtain ⟨hc1, hc2⟩ := c0_bounds
  set a := Real.sqrt K
  set b := Real.sqrt (K - 1)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hab : a ≤ b + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    have hb2 : b ^ 2 = K - 1 := Real.sq_sqrt (by linarith)
    nlinarith
  have ht : Real.sqrt 2 < 1.4143 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hsplit : Real.sqrt (2 * K) = Real.sqrt 2 * a := Real.sqrt_mul (by norm_num) K
  rw [hsplit]
  have hKa : 0 ≤ K * a := by positivity
  have e1 : c0 * (K * (a - 1)) ≤ c0 * (K * b) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    linarith
  have e2 : 0.005 * (2 * K) * (Real.sqrt 2 * a) ≤ 0.014143 * (K * a) := by
    nlinarith [Real.sqrt_nonneg 2]
  nlinarith

end Adversary

/-! ## Arithmetic of the verification lower bound (Theorem 4(b)) -/

section Verify

/-- With `n = 4q`, the offsets `j - i` and `i - j` modulo `n` cannot both lie in `{1, ..., q}`; so in
the base instance no pair blocks. -/
theorem no_short_both (q : ℕ) (hq : 1 ≤ q) (i j : ZMod (4 * q)) :
    ¬ ((1 ≤ (j - i).val ∧ (j - i).val ≤ q) ∧ (1 ≤ (i - j).val ∧ (i - j).val ≤ q)) := by
  haveI : NeZero (4 * q) := ⟨by omega⟩
  rintro ⟨⟨h1, h2⟩, h3, h4⟩
  have hneg : i - j = -(j - i) := by ring
  rw [hneg, ZMod.neg_val] at h3 h4
  have hne : j - i ≠ 0 := by
    intro h0; rw [h0, ZMod.val_zero] at h1; omega
  rw [if_neg hne] at h3 h4
  have hlt := ZMod.val_lt (j - i)
  omega

/-- Each residue modulo `q` of the shifted candidate offsets `0, ..., 2q - 2` occurs at most
twice. -/
theorem g_at_most_two {q x y z : ℕ} (hq : 1 ≤ q) (hxy : x < y) (hyz : y < z) (hz : z ≤ 2 * q - 2)
    (h1 : x % q = y % q) (h2 : y % q = z % q) : False := by
  have d1 : q ≤ y - x :=
    Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h1.symm))
  have d2 : q ≤ z - y :=
    Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h2.symm))
  omega

end Verify

/-! ## The instance `S_h` of Proposition 5

`h = k + 1` men and women. Man `i` lists `w_{i mod k}, w_{i+1 mod k}, ...` through all of
`w_0, ..., w_{k-1}`, then `w_k`; woman `j` lists `m_{j+1}, m_{j+2}, ...` (indices mod `h`). -/

section Sh

variable {k : ℕ}

/-- The rank of woman `j` in the list of man `i`. -/
def rkSM (k : ℕ) (i j : Fin (k + 1)) : ℕ :=
  if j.val = k then k else (j.val + k - i.val % k) % k

/-- The rank of man `i` in the list of woman `j`. -/
def rkSW (k : ℕ) (j i : Fin (k + 1)) : ℕ := (i.val + k - j.val) % (k + 1)

theorem rkSW_injective (j : Fin (k + 1)) : Injective (rkSW k j) := by
  intro x y h
  have hj := Nat.lt_succ_iff.1 j.isLt
  simp only [rkSW] at h
  rw [show x.val + k - j.val = x.val + (k - j.val) by omega,
    show y.val + k - j.val = y.val + (k - j.val) by omega] at h
  have := Nat.ModEq.add_right_cancel' (k - j.val) h
  unfold Nat.ModEq at this
  rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at this
  exact Fin.ext this

theorem rkSM_injective (hk : 1 ≤ k) (i : Fin (k + 1)) : Injective (rkSM k i) := by
  intro x y h
  have hr := Nat.mod_lt i.val (by omega : 0 < k)
  have hx := Nat.lt_succ_iff.1 x.isLt
  have hy := Nat.lt_succ_iff.1 y.isLt
  simp only [rkSM] at h
  apply Fin.ext
  by_cases hxk : x.val = k <;> by_cases hyk : y.val = k
  · omega
  · rw [if_pos hxk, if_neg hyk] at h
    have := Nat.mod_lt (y.val + k - i.val % k) (by omega : 0 < k)
    omega
  · rw [if_neg hxk, if_pos hyk] at h
    have := Nat.mod_lt (x.val + k - i.val % k) (by omega : 0 < k)
    omega
  · rw [if_neg hxk, if_neg hyk,
      show x.val + k - i.val % k = x.val + (k - i.val % k) by omega,
      show y.val + k - i.val % k = y.val + (k - i.val % k) by omega] at h
    have := Nat.ModEq.add_right_cancel' (k - i.val % k) h
    unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt (by omega : x.val < k), Nat.mod_eq_of_lt (by omega : y.val < k)] at this

theorem rkSM_lt (hk : 1 ≤ k) (i j : Fin (k + 1)) (hj : j.val < k) : rkSM k i j < k := by
  simp only [rkSM, if_neg (Nat.ne_of_lt hj)]
  exact Nat.mod_lt _ (by omega)

theorem rkSM_last (i : Fin (k + 1)) : rkSM k i (Fin.last k) = k := by
  simp [rkSM]

/-- In a stable matching, `m_0` holds `w_k`. -/
theorem sh_partner_last (hk : 1 ≤ k) {ν : Fin (k + 1) ≃ Fin (k + 1)}
    (hν : Stable (rkSM k) (rkSW k) ν) : ν.symm (Fin.last k) = 0 := by
  set a := ν.symm (Fin.last k) with ha
  by_contra ha0
  have hapos : 0 < a.val := Nat.pos_of_ne_zero fun h => ha0 (Fin.ext h)
  have hak : a.val ≤ k := Nat.lt_succ_iff.1 a.isLt
  have hνa : ν a = Fin.last k := by simp [ha]
  let w : Fin (k + 1) := ⟨a.val - 1, by omega⟩
  apply hν a w
  constructor
  · rw [hνa, rkSM_last]
    exact rkSM_lt hk a w (by simp [w]; omega)
  · have h0 : rkSW k w a = 0 := by
      simp only [rkSW, w]
      rw [show a.val + k - (a.val - 1) = k + 1 by omega, Nat.mod_self]
    rw [h0]
    have hne : ν.symm w ≠ a := by
      intro e
      have : ν a = w := by rw [← e]; simp
      rw [hνa] at this
      have := congrArg Fin.val this
      simp [w] at this
      omega
    exact Nat.pos_of_ne_zero fun h => hne (rkSW_injective w (h.trans h0.symm))

/-- In a stable matching, `w_j` holds `m_{j+1}` for `j < k`. -/
theorem sh_partner_lt (hk : 1 ≤ k) {ν : Fin (k + 1) ≃ Fin (k + 1)}
    (hν : Stable (rkSM k) (rkSW k) ν) (j : Fin (k + 1)) (hj : j.val < k) :
    (ν.symm j).val = j.val + 1 := by
  have h0 := sh_partner_last hk hν
  have hν0 : ν 0 = Fin.last k := by rw [← h0]; simp
  suffices H : ∀ d, ∀ j : Fin (k + 1), j.val < k → k - j.val = d → (ν.symm j).val = j.val + 1 from
    H _ j hj rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro j hj hd
    set x := ν.symm j with hx
    have hνx : ν x = j := by simp [hx]
    have hx0 : x ≠ 0 := by
      intro e
      rw [e, hν0] at hνx
      have := congrArg Fin.val hνx
      simp at this
      omega
    have hrkM : rkSM k 0 j < rkSM k 0 (ν 0) := by
      rw [hν0, rkSM_last]
      exact rkSM_lt hk 0 j hj
    have hle : rkSW k j x ≤ rkSW k j 0 := by
      by_contra hlt
      push_neg at hlt
      exact hν 0 j ⟨hrkM, hlt⟩
    have hne : rkSW k j x ≠ rkSW k j 0 := fun e => hx0 (rkSW_injective j e)
    have hr0 : rkSW k j 0 = k - j.val := by
      simp only [rkSW, Fin.val_zero, zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    have hxk : x.val ≤ k := Nat.lt_succ_iff.1 x.isLt
    have hxj : j.val + 1 ≤ x.val := by
      by_contra hlt
      push_neg at hlt
      have : rkSW k j x = x.val + k - j.val := by
        simp only [rkSW]
        exact Nat.mod_eq_of_lt (by omega)
      omega
    by_contra hne'
    let j' : Fin (k + 1) := ⟨x.val - 1, by omega⟩
    have hj' := ih (k - j'.val) (by simp [j']; omega) j' (by simp [j']; omega) rfl
    have e : ν.symm j' = ν.symm j := Fin.ext (by rw [hj', ← hx]; simp [j']; omega)
    have := congrArg Fin.val (ν.symm.injective e)
    simp [j'] at this
    omega

/-- Proposition 5(a) for `S_h`: a matching is stable exactly when woman `w_j` holds `m_{j+1}`
(indices mod `h`), that is, `m_0 ↦ w_{h-1}` and `m_i ↦ w_{i-1}`. -/
theorem sh_stable_iff (hk : 1 ≤ k) (ν : Fin (k + 1) ≃ Fin (k + 1)) :
    Stable (rkSM k) (rkSW k) ν ↔ ν.symm = finRotate (k + 1) := by
  constructor
  · intro hν
    ext j
    rw [coe_finRotate]
    split_ifs with hj
    · subst hj
      rw [sh_partner_last hk hν]
      rfl
    · exact sh_partner_lt hk hν j (Fin.val_lt_last hj)
  · intro h m w hmw
    have h0 : rkSW k w (ν.symm w) = 0 := by
      rw [h]
      simp only [rkSW]
      rw [coe_finRotate]
      split_ifs with hw
      · subst hw; simp
      · have := Fin.val_lt_last hw
        rw [show w.val + 1 + k - w.val = k + 1 by omega, Nat.mod_self]
    omega

/-- The stable matching of `S_h` is unique. -/
theorem sh_unique (hk : 1 ≤ k) {μ ν : Fin (k + 1) ≃ Fin (k + 1)}
    (hμ : Stable (rkSM k) (rkSW k) μ) (hν : Stable (rkSM k) (rkSW k) ν) : μ = ν := by
  have e := ((sh_stable_iff hk μ).1 hμ).trans ((sh_stable_iff hk ν).1 hν).symm
  rw [← Equiv.symm_symm μ, e, Equiv.symm_symm]

/-- `S_h` has a stable matching. -/
theorem sh_exists (hk : 1 ≤ k) : Stable (rkSM k) (rkSW k) (finRotate (k + 1)).symm :=
  (sh_stable_iff hk _).2 (Equiv.symm_symm _)

/-- Stability in `S_h` has content: the identity matching is not stable. -/
theorem sh_refl_not_stable (hk : 1 ≤ k) : ¬ Stable (rkSM k) (rkSW k) (Equiv.refl (Fin (k + 1))) := by
  intro h
  have := congrArg (fun f => (f 0 : Fin (k + 1)).val) ((sh_stable_iff hk _).1 h)
  simp only [Equiv.refl_symm, Equiv.refl_apply, Fin.val_zero, coe_finRotate] at this
  have h0 : (0 : Fin (k + 1)) ≠ Fin.last k := by
    intro e
    have := congrArg Fin.val e
    simp only [Fin.val_zero, Fin.val_last] at this
    omega
  rw [if_neg h0] at this
  omega

end Sh

end StableMatchLB
