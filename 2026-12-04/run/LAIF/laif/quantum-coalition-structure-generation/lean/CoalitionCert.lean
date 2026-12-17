import Mathlib

/-!
# Coalition structure generation: exponents, the unit lemma and the monotone node term

* Theorem 2, lower value and constant: `½ H(2/5) + (3/10) log₂ 3 = (1/10) log₂(5⁵/4)`
  (`exponent_five_blocks`), which lies strictly between `log₂ 1.946` and `log₂ 1.95`
  (`five_blocks_lt`, `five_blocks_gt`).
* Lemma 1: `H(1/4) + 1/8 = (1/8) log₂(2¹⁷/3⁶) ≤ log₂ 1.9136 < log₂ 1.95`
  (`table_exponent_eq`, `table_exponent_le`, `table_exponent_lt`), the table size
  `H(1/4) = (1/4) log₂(256/27) ≤ log₂ 1.7548` (`table_size_eq`, `table_size_le`), and the
  dominance of the top term of `Σ_{k ≤ K} C(n,k) 2^(k/2)` for `2K ≤ n` (`top_term_dominates`).
* Lemma 2: every multiset of block sizes with sum `n` splits into big blocks (`> n/4`) and bins
  (`≤ n/4`) with `⌊b/2⌋ + g ≤ 3` and `b + g ≤ 7` (`at_most_seven_units`), from first fit with
  merging (`merge_bins`) and the pair count (`pairs_count`). The bound 7 is attained
  (`seven_attained`).
* Theorem 2, soundness of the box test: the node term `x log₂((x+r)/x)` is nondecreasing in `x`
  and in `r` on `[0, ∞)` (`nodeTerm_mono_x`, `nodeTerm_mono_r`), and the node cost
  `Σ_j s_j log₂(s/s_j)` is nondecreasing in every child size (`nodeSum_mono`).

At `x = 0` the term `0 · log₂(...)` evaluates to `0`, which is also its limit as `x → 0⁺`.
-/

namespace CoalitionCert

open Real Finset

/-- Binary entropy `H(x) = -x log₂ x - (1 - x) log₂ (1 - x)`. -/
noncomputable def binEnt (x : ℝ) : ℝ := -x * logb 2 x - (1 - x) * logb 2 (1 - x)

lemma log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-! ## Exponents -/

/-- Five equal blocks: `½ H(2/5) + (3/10) log₂ 3 = (1/10) log₂(5⁵/4)`, that is
`log₂(√5 / 2^(1/5))`. -/
theorem exponent_five_blocks :
    (1 / 2) * binEnt (2 / 5) + (3 / 10) * logb 2 3 = (1 / 10) * logb 2 (5 ^ 5 / 4) := by
  have h1 : Real.log (2 / 5) = Real.log 2 - Real.log 5 := Real.log_div (by norm_num) (by norm_num)
  have h2 : Real.log (1 - 2 / 5) = Real.log 3 - Real.log 5 := by
    rw [show (1 : ℝ) - 2 / 5 = 3 / 5 by norm_num]; exact Real.log_div (by norm_num) (by norm_num)
  have h3 : Real.log (5 ^ 5 / 4) = 5 * Real.log 5 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hl := log2_pos.ne'
  unfold binEnt Real.logb
  rw [h1, h2, h3]
  field_simp
  ring

/-- The five-block exponent is below `log₂ 1.95`, since `5⁵/4 < 1.95¹⁰`. -/
theorem five_blocks_lt : (1 / 2) * binEnt (2 / 5) + (3 / 10) * logb 2 3 < logb 2 1.95 := by
  rw [exponent_five_blocks]
  have h := Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 5 ^ 5 / 4)
    (by norm_num : (5 : ℝ) ^ 5 / 4 < 1.95 ^ 10)
  rw [Real.logb_pow] at h
  push_cast at h
  linarith

/-- The five-block exponent is above `log₂ 1.946`, since `1.946¹⁰ < 5⁵/4`. -/
theorem five_blocks_gt : logb 2 1.946 < (1 / 2) * binEnt (2 / 5) + (3 / 10) * logb 2 3 := by
  rw [exponent_five_blocks]
  have h := Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 1.946 ^ 10)
    (by norm_num : (1.946 : ℝ) ^ 10 < 5 ^ 5 / 4)
  rw [Real.logb_pow] at h
  push_cast at h
  linarith

/-- Lemma 1: `H(1/4) + 1/8 = (1/8) log₂(2¹⁷/3⁶)`. -/
theorem table_exponent_eq : binEnt (1 / 4) + 1 / 8 = (1 / 8) * logb 2 (2 ^ 17 / 3 ^ 6) := by
  have h1 : Real.log (1 / 4) = -(2 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have h2 : Real.log (1 - 1 / 4) = Real.log 3 - 2 * Real.log 2 := by
    rw [show (1 : ℝ) - 1 / 4 = 3 / 2 ^ 2 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_pow]; push_cast; ring
  have h3 : Real.log (2 ^ 17 / 3 ^ 6) = 17 * Real.log 2 - 6 * Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; push_cast; ring
  have hl := log2_pos.ne'
  unfold binEnt Real.logb
  rw [h1, h2, h3]
  field_simp
  ring

/-- Lemma 1: the precomputation exponent `H(1/4) + 1/8` is at most `log₂ 1.9136`. -/
theorem table_exponent_le : binEnt (1 / 4) + 1 / 8 ≤ logb 2 1.9136 := by
  rw [table_exponent_eq]
  have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 2 ^ 17 / 3 ^ 6)
    (by norm_num : (2 : ℝ) ^ 17 / 3 ^ 6 ≤ 1.9136 ^ 8)
  rw [Real.logb_pow] at h
  push_cast at h
  linarith

/-- Lemma 1: the precomputation exponent is below `log₂ 1.95`. -/
theorem table_exponent_lt : binEnt (1 / 4) + 1 / 8 < logb 2 1.95 := by
  have := Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 1.9136)
    (by norm_num : (1.9136 : ℝ) < 1.95)
  linarith [table_exponent_le]

/-- The table size exponent: `H(1/4) = (1/4) log₂(256/27)`. -/
theorem table_size_eq : binEnt (1 / 4) = (1 / 4) * logb 2 (256 / 27) := by
  have h := table_exponent_eq
  have h3 : Real.log (2 ^ 17 / 3 ^ 6) = 17 * Real.log 2 - 6 * Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; push_cast; ring
  have h4 : Real.log (256 / 27) = 8 * Real.log 2 - 3 * Real.log 3 := by
    rw [show (256 : ℝ) / 27 = 2 ^ 8 / 3 ^ 3 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]; push_cast; ring
  have hl := log2_pos.ne'
  unfold Real.logb at h ⊢
  rw [h3] at h
  rw [h4]
  have : binEnt (1 / 4) = (17 * Real.log 2 - 6 * Real.log 3) / Real.log 2 / 8 - 1 / 8 := by
    linarith
  rw [this]
  field_simp
  ring

/-- The table has at most `2^(H(1/4) n) ≤ 1.7548^n` entries: `H(1/4) ≤ log₂ 1.7548`. -/
theorem table_size_le : binEnt (1 / 4) ≤ logb 2 1.7548 := by
  rw [table_size_eq]
  have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 256 / 27)
    (by norm_num : (256 : ℝ) / 27 ≤ 1.7548 ^ 4)
  rw [Real.logb_pow] at h
  push_cast at h
  linarith

/-- `C(n, k)` is nondecreasing in `k` up to `n/2`. -/
theorem choose_mono_left {n k : ℕ} : ∀ {K : ℕ}, k ≤ K → 2 * K ≤ n → n.choose k ≤ n.choose K
  | 0, hk, _ => by rw [Nat.le_zero.mp hk]
  | K + 1, hk, hn => by
    rcases Nat.eq_or_lt_of_le hk with h | h
    · rw [h]
    · exact (choose_mono_left (Nat.lt_succ_iff.mp h) (by omega)).trans
        (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- Lemma 1: for `2K ≤ n` the sum `Σ_{k ≤ K} C(n,k) √2^k` is at most `(K+1)` times its last
term, so the term `k = ⌊n/4⌋` dominates the cost of the table. -/
theorem top_term_dominates (n K : ℕ) (hK : 2 * K ≤ n) :
    ∑ k ∈ range (K + 1), (n.choose k : ℝ) * Real.sqrt 2 ^ k ≤
      (K + 1) * ((n.choose K : ℝ) * Real.sqrt 2 ^ K) := by
  have hs : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  calc ∑ k ∈ range (K + 1), (n.choose k : ℝ) * Real.sqrt 2 ^ k
      ≤ ∑ _k ∈ range (K + 1), (n.choose K : ℝ) * Real.sqrt 2 ^ K := by
        apply sum_le_sum; intro k hk
        have hkK : k ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hk)
        apply mul_le_mul _ (pow_le_pow_right₀ hs hkK) (by positivity) (by positivity)
        exact_mod_cast choose_mono_left hkK hK
    _ = (K + 1) * ((n.choose K : ℝ) * Real.sqrt 2 ^ K) := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-! ## Lemma 2 -/

/-- Pair count: if any two distinct members of `w` have weights with total above `n/4`, then
`⌊|w|/2⌋ (n+1) ≤ 4 Σ_w wt`. -/
theorem pairs_count {β : Type*} (n : ℕ) (wt : β → ℕ) (w : Multiset β)
    (hw : ∀ a b, a ::ₘ b ::ₘ 0 ≤ w → n < 4 * (wt a + wt b)) :
    (Multiset.card w / 2) * (n + 1) ≤ 4 * (w.map wt).sum := by
  obtain ⟨c, hc⟩ : ∃ c, Multiset.card w = c := ⟨_, rfl⟩
  induction c using Nat.strong_induction_on generalizing w with
  | _ c ih =>
    by_cases h2 : c < 2
    · rw [hc, Nat.div_eq_of_lt h2]; simp
    · push Not at h2
      obtain ⟨a, ha⟩ : ∃ a, a ∈ w := Multiset.card_pos_iff_exists_mem.mp (by omega)
      obtain ⟨w1, rfl⟩ := Multiset.exists_cons_of_mem ha
      obtain ⟨b, hb⟩ : ∃ b, b ∈ w1 := Multiset.card_pos_iff_exists_mem.mp (by simp at hc; omega)
      obtain ⟨w2, rfl⟩ := Multiset.exists_cons_of_mem hb
      have hc2 : Multiset.card w2 + 2 = c := by simp at hc; omega
      have hab := hw a b (Multiset.cons_le_cons a (Multiset.cons_le_cons b (Multiset.zero_le w2)))
      have hw2 : ∀ a' b', a' ::ₘ b' ::ₘ 0 ≤ w2 → n < 4 * (wt a' + wt b') := fun a' b' h =>
        hw a' b' (h.trans ((Multiset.le_cons_self w2 b).trans (Multiset.le_cons_self _ a)))
      have ih2 := ih (Multiset.card w2) (by omega) w2 hw2 rfl
      rw [hc, show c / 2 = Multiset.card w2 / 2 + 1 by omega, add_mul, one_mul,
        Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
      omega

/-- First fit with merging: bins of total at most `n/4` can be merged until any two bins have
total above `n/4`, keeping the multiset of blocks. -/
theorem merge_bins (n : ℕ) (bins : Multiset (Multiset ℕ)) (hok : ∀ B ∈ bins, 4 * B.sum ≤ n) :
    ∃ bins' : Multiset (Multiset ℕ), Multiset.join bins' = Multiset.join bins ∧
      (∀ B ∈ bins', 4 * B.sum ≤ n) ∧
      (∀ B₁ B₂, B₁ ::ₘ B₂ ::ₘ 0 ≤ bins' → n < 4 * (B₁.sum + B₂.sum)) := by
  obtain ⟨c, hc⟩ : ∃ c, Multiset.card bins = c := ⟨_, rfl⟩
  induction c using Nat.strong_induction_on generalizing bins with
  | _ c ih =>
    by_cases hm : ∃ B₁ B₂, B₁ ::ₘ B₂ ::ₘ 0 ≤ bins ∧ 4 * (B₁.sum + B₂.sum) ≤ n
    · obtain ⟨B₁, B₂, hle, hsm⟩ := hm
      obtain ⟨rest, hrest⟩ := Multiset.le_iff_exists_add.mp hle
      subst hrest
      have hcard : Multiset.card ((B₁ + B₂) ::ₘ rest) < c := by simp at hc ⊢; omega
      have hok' : ∀ B ∈ (B₁ + B₂) ::ₘ rest, 4 * B.sum ≤ n := by
        intro B hB
        rcases Multiset.mem_cons.mp hB with h | h
        · rw [h, Multiset.sum_add]; exact hsm
        · exact hok B (by simp [h])
      obtain ⟨bins', hj, hb1, hb2⟩ := ih _ hcard _ hok' rfl
      refine ⟨bins', ?_, hb1, hb2⟩
      rw [hj]; simp [Multiset.join_cons, add_assoc]
    · push Not at hm
      exact ⟨bins, rfl, hok, fun B₁ B₂ h => hm B₁ B₂ h⟩

lemma sum_join (S : Multiset (Multiset ℕ)) : (Multiset.join S).sum = (S.map Multiset.sum).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih => simp [Multiset.join_cons, Multiset.sum_add, ih]

lemma card_mul_le_sum (s : Multiset ℕ) (a : ℕ) (h : ∀ x ∈ s, a ≤ x) :
    Multiset.card s * a ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.card_cons, Multiset.sum_cons, add_mul, one_mul]
    have h1 := h x (Multiset.mem_cons_self x s)
    have h2 := ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))
    omega

lemma sum_map_four (s : Multiset ℕ) : (s.map (fun x => 4 * x)).sum = 4 * s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih => simp [ih, mul_add]

lemma sum_le_card_mul (s : Multiset ℕ) (a : ℕ) (h : ∀ x ∈ s, x ≤ a) :
    s.sum ≤ Multiset.card s * a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.card_cons, Multiset.sum_cons, add_mul, one_mul]
    have h1 := h x (Multiset.mem_cons_self x s)
    have h2 := ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))
    omega

/-- Lemma 2. For block sizes with total `n`, there are big blocks (each `> n/4`) and bins (each
a multiset of the remaining blocks of total `≤ n/4`), together exactly the given blocks, with
`⌊b/2⌋ + g ≤ 3` and at most seven units `b + g ≤ 7`. -/
theorem at_most_seven_units (n : ℕ) (blocks : Multiset ℕ) (hsum : blocks.sum = n) :
    ∃ (big : Multiset ℕ) (bins : Multiset (Multiset ℕ)),
      big + Multiset.join bins = blocks ∧ (∀ x ∈ big, n < 4 * x) ∧
      (∀ B ∈ bins, 4 * B.sum ≤ n) ∧
      Multiset.card bins / 2 + Multiset.card big ≤ 3 ∧
      Multiset.card bins + Multiset.card big ≤ 7 := by
  set big := blocks.filter (fun x => n < 4 * x) with hbig
  set small := blocks.filter (fun x => ¬ n < 4 * x) with hsmall
  have hinit : ∀ B ∈ small.map (fun x => x ::ₘ 0), 4 * B.sum ≤ n := by
    intro B hB
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hB
    have := (Multiset.mem_filter.mp hx).2
    simp; omega
  obtain ⟨bins, hj, hok, hpair⟩ := merge_bins n _ hinit
  have hjs : Multiset.join bins = small := by
    rw [hj]
    have := Multiset.bind_singleton (s := small) (f := id)
    simpa [Multiset.bind] using this
  have hblocks : big + Multiset.join bins = blocks := by
    rw [hjs]; exact Multiset.filter_add_not _ blocks
  have hbigx : ∀ x ∈ big, n < 4 * x := fun x hx => (Multiset.mem_filter.mp hx).2
  -- counting
  have hP := pairs_count n Multiset.sum bins hpair
  have hG : Multiset.card big * (n + 1) ≤ 4 * big.sum := by
    have := card_mul_le_sum (big.map (fun x => 4 * x)) (n + 1)
      (fun y hy => by obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy; exact hbigx x hx)
    rwa [sum_map_four, Multiset.card_map] at this
  have htot : big.sum + (bins.map Multiset.sum).sum = n := by
    rw [← sum_join, ← Multiset.sum_add, hblocks, hsum]
  have h3 : Multiset.card bins / 2 + Multiset.card big ≤ 3 := by
    by_contra hcon
    push Not at hcon
    have : (Multiset.card bins / 2 + Multiset.card big) * (n + 1) ≤ 4 * n := by
      rw [add_mul]; omega
    nlinarith
  exact ⟨big, bins, hblocks, hbigx, hok, h3, by omega⟩

/-- The bound of Lemma 2 is attained: for seven blocks of size 1 (`n = 7`), every split as in
`at_most_seven_units` has at least seven units. -/
theorem seven_attained (big : Multiset ℕ) (bins : Multiset (Multiset ℕ))
    (h : big + Multiset.join bins = Multiset.replicate 7 1)
    (hok : ∀ B ∈ bins, 4 * B.sum ≤ 7) :
    7 ≤ Multiset.card bins + Multiset.card big := by
  have hs : big.sum + (Multiset.join bins).sum = 7 := by
    rw [← Multiset.sum_add, h]; simp
  have hb : big.sum ≤ Multiset.card big * 1 := by
    apply sum_le_card_mul
    intro x hx
    have : x ∈ Multiset.replicate 7 1 := h ▸ Multiset.mem_add.mpr (Or.inl hx)
    rw [Multiset.eq_of_mem_replicate this]
  have hj : (Multiset.join bins).sum ≤ Multiset.card bins * 1 := by
    rw [sum_join]
    have := sum_le_card_mul (bins.map Multiset.sum) 1 (fun y hy => by
      obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.mp hy; have := hok B hB; omega)
    simpa using this
  omega

/-! ## Monotonicity of the node cost -/

/-- The node term `x log₂((x + r)/x)`. -/
noncomputable def nodeTerm (x r : ℝ) : ℝ := x * logb 2 ((x + r) / x)

theorem nodeTerm_nonneg {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) : 0 ≤ nodeTerm x r := by
  rcases hx.eq_or_lt with h | h
  · simp [nodeTerm, ← h]
  · apply mul_nonneg hx
    apply Real.logb_nonneg (by norm_num)
    rw [le_div_iff₀ h]; linarith

/-- The node term is nondecreasing in `r` for `x ≥ 0`. -/
theorem nodeTerm_mono_r {x r r' : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (hrr : r ≤ r') :
    nodeTerm x r ≤ nodeTerm x r' := by
  rcases hx.eq_or_lt with h | h
  · simp [nodeTerm, ← h]
  · apply mul_le_mul_of_nonneg_left _ hx
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    exact div_le_div_of_nonneg_right (by linarith) hx

/-- For `x > 0`, `x log((x+r)/x) = x (log(x+r) - log x)`, whose derivative
`log((x+r)/x) - r/(x+r)` is nonnegative because `log y ≥ 1 - 1/y`. -/
theorem natTerm_mono {r : ℝ} (hr : 0 ≤ r) :
    MonotoneOn (fun x => x * (Real.log (x + r) - Real.log x)) (Set.Ioi 0) := by
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun x => x * (Real.log (x + r) - Real.log x))
      (1 * (Real.log (x + r) - Real.log x) + x * (1 / (x + r) - 1 / x)) x := by
    intro x hx
    have hx0 : (x : ℝ) ≠ 0 := ne_of_gt hx
    have hxr : x + r ≠ 0 := by have : (0:ℝ) < x := hx; linarith
    have h1 : HasDerivAt (fun y : ℝ => Real.log (y + r)) (1 / (x + r)) x := by
      have := ((hasDerivAt_id x).add_const r).log hxr
      simpa using this
    have h2 : HasDerivAt (fun y : ℝ => Real.log y) (1 / x) x := by
      simpa using Real.hasDerivAt_log hx0
    exact (hasDerivAt_id x).mul (h1.sub h2)
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
    (f' := fun x => 1 * (Real.log (x + r) - Real.log x) + x * (1 / (x + r) - 1 / x))
  · intro x hx; exact (hderiv x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact (hderiv x hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx' : (0 : ℝ) < x := hx
    have hxr : 0 < x + r := by linarith
    have hl : Real.log (x + r) - Real.log x = Real.log ((x + r) / x) :=
      (Real.log_div hxr.ne' hx'.ne').symm
    have hb := Real.one_sub_inv_le_log_of_pos (div_pos hxr hx')
    rw [inv_div] at hb
    have e : x * (1 / (x + r) - 1 / x) = -(1 - x / (x + r)) := by field_simp; ring
    simp only [one_mul]
    rw [hl, e]
    linarith

/-- The node term is nondecreasing in `x` on `[0, ∞)` for `r ≥ 0`. -/
theorem nodeTerm_mono_x {r : ℝ} (hr : 0 ≤ r) : MonotoneOn (fun x => nodeTerm x r) (Set.Ici 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  rcases hx.eq_or_lt with h | h
  · simp only [← h]
    have : nodeTerm 0 r = 0 := by simp [nodeTerm]
    rw [this]; exact nodeTerm_nonneg hy hr
  · have hy' : 0 < y := lt_of_lt_of_le h hxy
    have key := natTerm_mono hr (Set.mem_Ioi.mpr h) (Set.mem_Ioi.mpr hy') hxy
    simp only at key
    have hxr : 0 < x + r := by linarith
    have hyr : 0 < y + r := by linarith
    simp only [nodeTerm, Real.logb]
    rw [Real.log_div hxr.ne' h.ne', Real.log_div hyr.ne' hy'.ne', ← mul_div_assoc,
      ← mul_div_assoc]
    exact div_le_div_of_nonneg_right key log2_pos.le

/-- The node cost `Σ_j s_j log₂(s/s_j)`, `s = Σ_j s_j`, is nondecreasing in every child size. -/
theorem nodeSum_mono {m : ℕ} (s s' : Fin m → ℝ) (h0 : ∀ j, 0 ≤ s j) (hle : ∀ j, s j ≤ s' j) :
    ∑ j, s j * logb 2 ((∑ i, s i) / s j) ≤ ∑ j, s' j * logb 2 ((∑ i, s' i) / s' j) := by
  apply sum_le_sum
  intro j _
  have h0' : ∀ i, 0 ≤ s' i := fun i => (h0 i).trans (hle i)
  have e1 : s j * logb 2 ((∑ i, s i) / s j) = nodeTerm (s j) (∑ i, s i - s j) := by
    simp only [nodeTerm, add_sub_cancel]
  have e2 : s' j * logb 2 ((∑ i, s' i) / s' j) = nodeTerm (s' j) (∑ i, s' i - s' j) := by
    simp only [nodeTerm, add_sub_cancel]
  have hr : 0 ≤ ∑ i, s i - s j := by
    have := Finset.single_le_sum (fun i _ => h0 i) (mem_univ j); linarith
  have hrr : ∑ i, s i - s j ≤ ∑ i, s' i - s' j := by
    rw [← Finset.add_sum_erase _ _ (mem_univ j), ← Finset.add_sum_erase _ s' (mem_univ j)]
    have := Finset.sum_le_sum (s := univ.erase j) (fun i _ => hle i)
    linarith
  rw [e1, e2]
  calc nodeTerm (s j) (∑ i, s i - s j) ≤ nodeTerm (s' j) (∑ i, s i - s j) :=
        nodeTerm_mono_x hr (Set.mem_Ici.mpr (h0 j)) (Set.mem_Ici.mpr (h0' j)) (hle j)
    _ ≤ nodeTerm (s' j) (∑ i, s' i - s' j) := nodeTerm_mono_r (h0' j) hr hrr

/-- The node term is strictly positive on a concrete instance, `nodeTerm 1 1 = 1`, so the
monotonicity statements compare nonzero quantities. -/
theorem nodeTerm_instance : nodeTerm 1 1 = 1 := by
  simp [nodeTerm]; norm_num

end CoalitionCert
