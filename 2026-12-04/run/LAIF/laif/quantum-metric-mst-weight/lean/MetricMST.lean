import Mathlib

/-!
# Metric MST weight: separated sets, level integrals, hard instances and corollary factors

* Lemma 3 (separated sets): for a walk `p 0, ..., p N` that visits every point of a
  `δ`-separated set `S`, `(|S| - 1) δ` is at most the walk length (`sep_walk`,
  `separated_card_le`); with a walk of length at most `2 mst` (the doubled minimum spanning
  tree), `|S| ≤ 1 + 2 mst/δ` (`separated_card_le_div`).
* (4a): every finite set has a maximal `r`-separated subset that covers it within `r`
  (`exists_maximal_separated`); the points assigned to one centre contribute at most 1 to
  `Σ_p 1/(deg_t(p) + 1)` when `2r ≤ t` (`sum_inv_nbhd_le`); with `r = εt/2` this gives
  `Σ_p 1/(deg_t(p) + 1) ≤ 1 + 4 mst/(εt)` (`inv_degree_sum`).
* Lemma 1 on one level: for a nonincreasing component count `c` on `[a, b]`,
  `(b-a)(c(b)-1) ≤ ∫_a^b (c - 1) ≤ (b-a)(c(a)-1)` (`level_integral_bounds`).
* Normalization: `(n-1) t₀ ≤ ε mst` for `t₀ = εW̃/n` (`below_t0`) and
  `t₀ (1+ε)^I ≥ Δ` for `I = ⌈ln(2n/ε)/ln(1+ε)⌉` (`levels_reach`).
* Theorem 2: the instances `d(i,j) ∈ {1, D}` are metrics (`hardDist_triangle`,
  `hardDist_symm`), and the weight gaps for factor `B` (`gap_factorB`, and
  `gap_factorB_two_sided` with `D = 2B²n`) and factor `1 + ε` (`gap_eps`, `floor_k`).
* Corollaries 3 and 4: the factors `2 + 5ε` for metric TSP and Steiner tree (`tsp_factor`,
  `steiner_factor`) and `1.75 + 3ε` for (1,2)-TSP (`tsp12_factor`).
* Non-vacuity: `separated_instance`, `hardDist_instance`, `gap_eps_instance`,
  `factor_instance`, `tsp12_instance`.
-/

namespace MetricMST

open Finset

section Separated

variable {X : Type*} [PseudoMetricSpace X]

/-- A set `I` of walk indices whose points are pairwise `δ`-apart: `(|I| - 1) δ` is at most the
length of the walk between the least and the largest index of `I`. -/
theorem sep_walk (p : ℕ → X) (δ : ℝ) :
    ∀ I : Finset ℕ, (∀ i ∈ I, ∀ j ∈ I, i ≠ j → δ ≤ dist (p i) (p j)) → ∀ hne : I.Nonempty,
      ((I.card : ℝ) - 1) * δ ≤ ∑ i ∈ Ico (I.min' hne) (I.max' hne), dist (p i) (p (i + 1)) := by
  intro I
  induction I using Finset.induction_on_max with
  | empty => intro _ hne; exact (Finset.not_nonempty_empty hne).elim
  | insert a s has ih =>
    intro hsep hne
    rcases s.eq_empty_or_nonempty with hs | hs
    · subst hs
      have h1 : ((insert a (∅ : Finset ℕ)).card : ℝ) = 1 := by simp
      rw [h1, sub_self, zero_mul]
      exact sum_nonneg (fun _ _ => dist_nonneg)
    · have hsep' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ dist (p i) (p j) := fun i hi j hj hij =>
        hsep i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij
      have ih' := ih hsep' hs
      have hb : s.max' hs < a := has _ (s.max'_mem hs)
      have hmax : (insert a s).max' hne = a := by
        apply le_antisymm
        · apply Finset.max'_le; intro y hy
          rcases mem_insert.mp hy with h | h
          · exact h.le
          · exact (has y h).le
        · exact Finset.le_max' _ a (mem_insert_self a s)
      have hmin : (insert a s).min' hne = s.min' hs := by
        apply le_antisymm
        · exact Finset.min'_le _ _ (mem_insert_of_mem (s.min'_mem hs))
        · apply Finset.le_min'; intro y hy
          rcases mem_insert.mp hy with h | h
          · rw [h]; exact (has _ (s.min'_mem hs)).le
          · exact s.min'_le y h
      have hanot : a ∉ s := fun h => lt_irrefl a (has a h)
      have hcard : ((insert a s).card : ℝ) = s.card + 1 := by
        rw [card_insert_of_notMem hanot]; push_cast; ring
      have hd : δ ≤ dist (p (s.max' hs)) (p a) :=
        hsep _ (mem_insert_of_mem (s.max'_mem hs)) a (mem_insert_self a s) (ne_of_lt hb)
      have hd2 : dist (p (s.max' hs)) (p a) ≤ ∑ i ∈ Ico (s.max' hs) a, dist (p i) (p (i + 1)) :=
        dist_le_Ico_sum_dist p hb.le
      have hsplit : ∑ i ∈ Ico (s.min' hs) (s.max' hs), dist (p i) (p (i + 1)) +
          ∑ i ∈ Ico (s.max' hs) a, dist (p i) (p (i + 1)) =
          ∑ i ∈ Ico (s.min' hs) a, dist (p i) (p (i + 1)) :=
        Finset.sum_Ico_consecutive _ (s.min'_le _ (s.max'_mem hs)) hb.le
      rw [hmax, hmin, hcard]
      linarith

/-- Lemma 3, walk form: if a walk `p 0, ..., p N` visits every point of a `δ`-separated set `S`,
then `(|S| - 1) δ` is at most the length of the walk. -/
theorem separated_card_le (p : ℕ → X) (N : ℕ) (S : Finset X) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsep : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → δ ≤ dist s s')
    (hvisit : ∀ s ∈ S, ∃ i ≤ N, p i = s) :
    ((S.card : ℝ) - 1) * δ ≤ ∑ i ∈ range N, dist (p i) (p (i + 1)) := by
  classical
  have hW : 0 ≤ ∑ i ∈ range N, dist (p i) (p (i + 1)) := sum_nonneg (fun _ _ => dist_nonneg)
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst hS; simp only [card_empty, Nat.cast_zero]; linarith
  choose! idx hidxN hidxp using hvisit
  have hinj : Set.InjOn idx S := by
    intro s hs s' hs' h
    rw [← hidxp s hs, ← hidxp s' hs', h]
  set I := S.image idx with hI
  have hcardI : I.card = S.card := card_image_of_injOn hinj
  have hIne : I.Nonempty := hS.image idx
  have hsepI : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → δ ≤ dist (p i) (p j) := by
    intro i hi j hj hij
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hi
    obtain ⟨s', hs', rfl⟩ := mem_image.mp hj
    rw [hidxp s hs, hidxp s' hs']
    exact hsep s hs s' hs' (fun h => hij (by rw [h]))
  have key := sep_walk p δ I hsepI hIne
  rw [hcardI] at key
  have hmaxN : I.max' hIne ≤ N := by
    obtain ⟨s, hs, hseq⟩ := mem_image.mp (I.max'_mem hIne)
    rw [← hseq]; exact hidxN s hs
  have hsub : Ico (I.min' hIne) (I.max' hIne) ⊆ range N := by
    intro i hi
    rw [mem_Ico] at hi; rw [mem_range]; omega
  exact key.trans (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => dist_nonneg))

/-- Lemma 3: if a walk of length at most `2 mst` visits every point of a `δ`-separated set `S`,
`δ > 0`, then `|S| ≤ 1 + 2 mst/δ`. -/
theorem separated_card_le_div (p : ℕ → X) (N : ℕ) (S : Finset X) {δ mst : ℝ} (hδ : 0 < δ)
    (hsep : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → δ ≤ dist s s')
    (hvisit : ∀ s ∈ S, ∃ i ≤ N, p i = s)
    (hwalk : ∑ i ∈ range N, dist (p i) (p (i + 1)) ≤ 2 * mst) :
    (S.card : ℝ) ≤ 1 + 2 * mst / δ := by
  have h := (separated_card_le p N S hδ.le hsep hvisit).trans hwalk
  have : ((S.card : ℝ) - 1) ≤ 2 * mst / δ := by rw [le_div_iff₀ hδ]; exact h
  linarith

/-- On the real line, the walk `0, 1` visits the `1`-separated set `{0, 1}` and the bound of
Lemma 3 holds with equality. -/
theorem separated_instance :
    (∀ s ∈ ({0, 1} : Finset ℝ), ∀ s' ∈ ({0, 1} : Finset ℝ), s ≠ s' → (1 : ℝ) ≤ dist s s') ∧
    (∀ s ∈ ({0, 1} : Finset ℝ), ∃ i ≤ 1, ((i : ℕ) : ℝ) = s) ∧
    ((({0, 1} : Finset ℝ).card : ℝ) - 1) * 1 =
      ∑ i ∈ range 1, dist ((i : ℕ) : ℝ) (((i + 1 : ℕ)) : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs s' hs' hne
    simp only [mem_insert, mem_singleton] at hs hs'
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> simp_all [Real.dist_eq]
  · intro s hs
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact ⟨0, by norm_num, by simp⟩
    · exact ⟨1, le_refl _, by simp⟩
  · norm_num

/-- Every finite set `P` has an `r`-separated subset `S` such that each point of `P` is within
distance `r` of `S`, for `r > 0`. -/
theorem exists_maximal_separated [DecidableEq X] (P : Finset X) {r : ℝ} (hr : 0 < r) :
    ∃ S ⊆ P, (∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → r ≤ dist s s') ∧ ∀ q ∈ P, ∃ s ∈ S, dist q s < r := by
  classical
  set F := P.powerset.filter (fun S => ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → r ≤ dist s s') with hF
  have hFne : F.Nonempty := ⟨∅, by simp [hF]⟩
  obtain ⟨S, hSF, hmax⟩ := exists_max_image F card hFne
  rw [hF, mem_filter, mem_powerset] at hSF
  refine ⟨S, hSF.1, hSF.2, ?_⟩
  intro q hq
  by_contra hcon
  push Not at hcon
  have hqS : q ∉ S := by
    intro h; have := hcon q h; simp at this; linarith
  have hins : insert q S ∈ F := by
    rw [hF, mem_filter, mem_powerset]
    refine ⟨insert_subset hq hSF.1, ?_⟩
    intro s hs s' hs' hne
    rcases mem_insert.mp hs with h1 | h1 <;> rcases mem_insert.mp hs' with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1]; exact hcon s' h2
    · rw [h2, dist_comm]; exact hcon s h1
    · exact hSF.2 s h1 s' h2 hne
  have := hmax _ hins
  rw [card_insert_of_notMem hqS] at this
  omega

/-- (4a), one centre at a time: if every point of `P` lies within `r` of a centre in `S` and
`2r ≤ t`, then `Σ_{p ∈ P} 1/|{q ∈ P : d(p,q) ≤ t}| ≤ |S|`. -/
theorem sum_inv_nbhd_le [DecidableEq X] (P S : Finset X) {r t : ℝ} (ht : 2 * r ≤ t)
    (hcov : ∀ q ∈ P, ∃ s ∈ S, dist q s < r) :
    ∑ q ∈ P, 1 / ((P.filter (fun q' => dist q q' ≤ t)).card : ℝ) ≤ S.card := by
  classical
  choose! σ hσS hσd using hcov
  rw [← sum_fiberwise_of_maps_to (g := σ) (t := S) (fun q hq => hσS q hq)]
  calc ∑ s ∈ S, ∑ q ∈ P with σ q = s, 1 / ((P.filter (fun q' => dist q q' ≤ t)).card : ℝ)
      ≤ ∑ _s ∈ S, (1 : ℝ) := by
        apply sum_le_sum
        intro s _
        set A := P.filter (fun q => σ q = s) with hA
        rcases A.eq_empty_or_nonempty with hAe | hAne
        · rw [hAe]; simp
        have hApos : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr hAne
        have hle : ∀ q ∈ A, (A.card : ℝ) ≤ (P.filter (fun q' => dist q q' ≤ t)).card := by
          intro q hq
          rw [hA, mem_filter] at hq
          apply Nat.cast_le.mpr
          apply card_le_card
          intro q' hq'
          rw [hA, mem_filter] at hq'
          rw [mem_filter]
          refine ⟨hq'.1, ?_⟩
          have h1 := hσd q hq.1
          have h2 := hσd q' hq'.1
          rw [hq.2] at h1; rw [hq'.2] at h2
          calc dist q q' ≤ dist q s + dist s q' := dist_triangle _ _ _
            _ = dist q s + dist q' s := by rw [dist_comm s q']
            _ ≤ t := by linarith
        calc ∑ q ∈ A, 1 / ((P.filter (fun q' => dist q q' ≤ t)).card : ℝ)
            ≤ ∑ _q ∈ A, 1 / (A.card : ℝ) :=
              sum_le_sum (fun q hq => one_div_le_one_div_of_le hApos (hle q hq))
          _ = 1 := by rw [sum_const, nsmul_eq_mul]; field_simp
    _ = S.card := by simp

/-- (4a): if a walk of length at most `2 mst` visits every point of `P`, then for `ε t > 0`,
`Σ_p 1/(deg_t(p) + 1) ≤ 1 + 4 mst/(εt)`, where `deg_t(p) + 1` is the number of points of `P`
within distance `t` of `p`, `p` included, and `ε ≤ 1`. -/
theorem inv_degree_sum [DecidableEq X] (P : Finset X) (p : ℕ → X) (N : ℕ) {ε t mst : ℝ}
    (hεt : 0 < ε * t) (hε1 : ε ≤ 1) (ht : 0 < t)
    (hvisit : ∀ q ∈ P, ∃ i ≤ N, p i = q)
    (hwalk : ∑ i ∈ range N, dist (p i) (p (i + 1)) ≤ 2 * mst) :
    ∑ q ∈ P, 1 / ((P.filter (fun q' => dist q q' ≤ t)).card : ℝ) ≤ 1 + 4 * mst / (ε * t) := by
  have hr : 0 < ε * t / 2 := by linarith
  obtain ⟨S, hSP, hsep, hcov⟩ := exists_maximal_separated P hr
  have h1 := sum_inv_nbhd_le P S (r := ε * t / 2) (t := t) (by nlinarith) hcov
  have h2 := separated_card_le_div p N S hr hsep (fun s hs => hvisit s (hSP hs)) hwalk
  have e : 2 * mst / (ε * t / 2) = 4 * mst / (ε * t) := by field_simp; ring
  linarith

end Separated

/-! ## Lemma 1 on one level -/

/-- For a component count `c` that is nonincreasing on `[a, b]`,
`(b - a)(c(b) - 1) ≤ ∫_a^b (c(t) - 1) dt ≤ (b - a)(c(a) - 1)`. With `a = t_i` and
`b = (1+ε) t_i` the length is `ε t_i`. -/
theorem level_integral_bounds {c : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : AntitoneOn c (Set.Icc a b)) :
    (b - a) * (c b - 1) ≤ ∫ t in a..b, (c t - 1) ∧ ∫ t in a..b, (c t - 1) ≤ (b - a) * (c a - 1) := by
  have hanti : AntitoneOn (fun t => c t - 1) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro x hx y hy hxy; simp only; linarith [hc hx hy hxy]
  have hint : IntervalIntegrable (fun t => c t - 1) MeasureTheory.volume a b :=
    hanti.intervalIntegrable
  have hb : b ∈ Set.Icc a b := ⟨hab, le_refl b⟩
  have ha : a ∈ Set.Icc a b := ⟨le_refl a, hab⟩
  constructor
  · have := intervalIntegral.integral_mono_on hab intervalIntegrable_const hint
      (fun t ht => by linarith [hc ht hb ht.2] : ∀ t ∈ Set.Icc a b, c b - 1 ≤ c t - 1)
    rwa [intervalIntegral.integral_const, smul_eq_mul] at this
  · have := intervalIntegral.integral_mono_on hab hint intervalIntegrable_const
      (fun t ht => by linarith [hc ha ht ht.1] : ∀ t ∈ Set.Icc a b, c t - 1 ≤ c a - 1)
    rwa [intervalIntegral.integral_const, smul_eq_mul] at this

/-! ## Normalization -/

/-- Below the first level: `(n - 1) t₀ ≤ ε mst` for `t₀ = εW̃/n` and `W̃ ≤ mst`. -/
theorem below_t0 {n : ℕ} (hn : 1 ≤ n) {ε W mst : ℝ} (hε : 0 ≤ ε) (hW : 0 ≤ W) (hWm : W ≤ mst) :
    ((n : ℝ) - 1) * (ε * W / n) ≤ ε * mst := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : ((n : ℝ) - 1) * (ε * W / n) ≤ ε * W := by
    rw [mul_div_assoc', div_le_iff₀ hn']
    nlinarith [mul_nonneg hε hW]
  nlinarith

/-- Above the last level: with `I = ⌈ln(2n/ε)/ln(1+ε)⌉` and `Δ/2 ≤ W̃`,
`t₀ (1+ε)^I ≥ Δ` for `t₀ = εW̃/n`. -/
theorem levels_reach {n : ℕ} (hn : 1 ≤ n) {ε W Δ : ℝ} (hε : 0 < ε) (hW : Δ / 2 ≤ W)
    (hΔ : 0 ≤ Δ) :
    Δ ≤ ε * W / n * (1 + ε) ^ ⌈Real.log (2 * n / ε) / Real.log (1 + ε)⌉₊ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  set I := ⌈Real.log (2 * n / ε) / Real.log (1 + ε)⌉₊
  have hI : Real.log (2 * n / ε) ≤ I * Real.log (1 + ε) := by
    rw [← div_le_iff₀ hL]; exact Nat.le_ceil _
  have hpow : 2 * n / ε ≤ (1 + ε) ^ I := by
    have h1 : (1 + ε) ^ I = Real.exp (I * Real.log (1 + ε)) := by
      rw [← Real.log_pow, Real.exp_log (by positivity)]
    rw [h1, ← Real.exp_log (by positivity : (0 : ℝ) < 2 * n / ε)]
    exact Real.exp_le_exp.mpr hI
  have hW0 : 0 ≤ W := by linarith
  calc Δ ≤ 2 * W := by linarith
    _ = ε * W / n * (2 * n / ε) := by field_simp
    _ ≤ ε * W / n * (1 + ε) ^ I := mul_le_mul_of_nonneg_left hpow (by positivity)

/-! ## Theorem 2: hard instances -/

/-- The instance of Theorem 2: `d(i,j) = 1` if `x_i = x_j = 0`, `D` otherwise, and `0` on the
diagonal. -/
def hardDist {n : ℕ} (x : Fin n → Bool) (D : ℝ) (i j : Fin n) : ℝ :=
  if i = j then 0 else if x i = false ∧ x j = false then 1 else D

theorem hardDist_symm {n : ℕ} (x : Fin n → Bool) (D : ℝ) (i j : Fin n) :
    hardDist x D i j = hardDist x D j i := by
  unfold hardDist
  by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]
    cases x i <;> cases x j <;> simp

/-- For `D ≥ 1` the instance satisfies the triangle inequality: a triangle with an edge of length
`D` has at least two such edges. -/
theorem hardDist_triangle {n : ℕ} (x : Fin n → Bool) {D : ℝ} (hD : 1 ≤ D) (i j k : Fin n) :
    hardDist x D i k ≤ hardDist x D i j + hardDist x D j k := by
  have h0 : ∀ a b, 0 ≤ hardDist x D a b := by
    intro a b; unfold hardDist; split_ifs <;> linarith
  rcases eq_or_ne i j with rfl | hij
  · have : hardDist x D i i = 0 := by simp [hardDist]
    rw [this, zero_add]
  rcases eq_or_ne j k with rfl | hjk
  · have : hardDist x D j j = 0 := by simp [hardDist]
    rw [this, add_zero]
  rcases eq_or_ne i k with rfl | hik
  · have : hardDist x D i i = 0 := by simp [hardDist]
    rw [this]; linarith [h0 i j, h0 j i]
  simp only [hardDist, if_neg hij, if_neg hjk, if_neg hik]
  cases x i <;> cases x j <;> cases x k <;> simp <;> linarith

/-- The instance is a genuine non-uniform metric: on two points with `x = (0, 1)` and `D = 2`
the distance is `2`, and on two zeros it is `1`. -/
theorem hardDist_instance :
    hardDist ![false, true] 2 0 1 = 2 ∧ hardDist ![false, false] 2 0 1 = 1 := by
  simp [hardDist]

/-- Factor `B`: with `D = 2Bn`, the weights `n - 1` (`|x| = 0`) and `n - 2 + D` (`|x| = 1`)
satisfy `B (n - 1) < n - 2 + D`. -/
theorem gap_factorB {n B : ℝ} (hn : 2 ≤ n) (hB : 1 ≤ B) : B * (n - 1) < n - 2 + 2 * B * n := by
  nlinarith

/-- Factor `B` on both sides (estimates in `[mst/B, B mst]`): `D = 2B²n` separates the two weights,
`B² (n - 1) < n - 2 + D`. -/
theorem gap_factorB_two_sided {n B : ℝ} (hn : 2 ≤ n) (hB : 1 ≤ B) :
    B ^ 2 * (n - 1) < n - 2 + 2 * B ^ 2 * n := by
  nlinarith [sq_nonneg B]

/-- Factor `1 + ε`: with `D = n²`, `5εk ≤ 1` and `ε ≤ 1/10`, the weights
`mst_k = n - k - 1 + k n²` and `mst_{k+1} = n - k - 2 + (k+1) n²` satisfy
`(1 + ε) mst_k < (1 - ε) mst_{k+1}`. -/
theorem gap_eps {n ε k : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε : ε ≤ 1 / 10) (hk0 : 0 ≤ k)
    (hk : 5 * ε * k ≤ 1) :
    (1 + ε) * (n - k - 1 + k * n ^ 2) < (1 - ε) * (n - k - 2 + (k + 1) * n ^ 2) := by
  have h1 : 1 / 2 ≤ 1 - ε - 2 * ε * k := by nlinarith
  have h2 : n ^ 2 / 2 ≤ n ^ 2 * (1 - ε - 2 * ε * k) := by nlinarith [sq_nonneg n]
  have h3 : 2 * ε * n ≤ n / 5 := by nlinarith
  have h4 : 0 ≤ ε * k := mul_nonneg hε0.le hk0
  have h5 : 0 < n ^ 2 / 2 - n / 5 - 1 := by nlinarith
  have key : (1 - ε) * (n - k - 2 + (k + 1) * n ^ 2) - (1 + ε) * (n - k - 1 + k * n ^ 2) =
      n ^ 2 * (1 - ε - 2 * ε * k) - 2 * ε * n + 2 * (ε * k) - 1 + 3 * ε := by ring
  linarith

/-- `k = ⌊1/(5ε)⌋` satisfies `5εk ≤ 1`. -/
theorem floor_k {ε : ℝ} (hε : 0 < ε) : 5 * ε * (⌊1 / (5 * ε)⌋₊ : ℝ) ≤ 1 := by
  have h := Nat.floor_le (by positivity : (0 : ℝ) ≤ 1 / (5 * ε))
  rw [le_div_iff₀ (by positivity)] at h
  linarith

/-- `n = 2`, `ε = 1/10`, `k = 2` satisfy the hypotheses of `gap_eps`. -/
theorem gap_eps_instance :
    (2 : ℝ) ≤ 2 ∧ (0 : ℝ) < 1 / 10 ∧ (1 / 10 : ℝ) ≤ 1 / 10 ∧ (0 : ℝ) ≤ 2 ∧
    5 * (1 / 10 : ℝ) * 2 ≤ 1 := by norm_num

/-! ## Corollaries 3 and 4 -/

/-- Corollary 3, TSP: from `|M - mst| ≤ ε mst` and `mst ≤ TSP ≤ 2 mst`, the value
`Y = M/(1+ε)` satisfies `Y ≤ TSP ≤ (2 + 5ε) Y` for `0 ≤ ε ≤ 1/10`. -/
theorem tsp_factor {mst T M ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 10) (hm : 0 ≤ mst)
    (hT1 : mst ≤ T) (hT2 : T ≤ 2 * mst) (hM : |M - mst| ≤ ε * mst) :
    M / (1 + ε) ≤ T ∧ T ≤ (2 + 5 * ε) * (M / (1 + ε)) := by
  have hM1 := (abs_le.mp hM).1
  have hM2 := (abs_le.mp hM).2
  have hpos : 0 < 1 + ε := by linarith
  constructor
  · rw [div_le_iff₀ hpos]; nlinarith
  · rw [mul_div_assoc', le_div_iff₀ hpos]
    nlinarith [mul_nonneg hε0 hm, mul_nonneg (mul_nonneg hε0 hε0) hm]

/-- Corollary 3, Steiner tree: from `|M - mst(S)| ≤ ε mst(S)` and `mst(S)/2 ≤ ST ≤ mst(S)`,
`Y = M/(2(1+ε))` satisfies `Y ≤ ST ≤ (2 + 5ε) Y` for `0 ≤ ε ≤ 1/10`. -/
theorem steiner_factor {mst T M ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 10) (hm : 0 ≤ mst)
    (hT1 : mst / 2 ≤ T) (hT2 : T ≤ mst) (hM : |M - mst| ≤ ε * mst) :
    M / (2 * (1 + ε)) ≤ T ∧ T ≤ (2 + 5 * ε) * (M / (2 * (1 + ε))) := by
  have hM1 := (abs_le.mp hM).1
  have hM2 := (abs_le.mp hM).2
  have hpos : 0 < 2 * (1 + ε) := by linarith
  constructor
  · rw [div_le_iff₀ hpos]; nlinarith
  · rw [mul_div_assoc', le_div_iff₀ hpos]
    nlinarith [mul_nonneg hε0 hm, mul_nonneg (mul_nonneg hε0 hε0) hm]

/-- Corollary 4: with `max(n, 2n - 2μ - 1) ≤ TSP ≤ 2n - μ`, `μ/2 - εn ≤ μ̂ ≤ μ` and `εn ≥ 1`,
the output `Y = 2n - μ̂` satisfies `TSP ≤ Y ≤ (1.75 + 3ε) TSP`. -/
theorem tsp12_factor {n μ μh T ε : ℝ} (hn : 1 ≤ n) (hεn : 1 ≤ ε * n)
    (hT1 : n ≤ T) (hT2 : 2 * n - 2 * μ - 1 ≤ T) (hT3 : T ≤ 2 * n - μ)
    (hlo : μ / 2 - ε * n ≤ μh) (hhi : μh ≤ μ) :
    T ≤ 2 * n - μh ∧ 2 * n - μh ≤ (1.75 + 3 * ε) * T := by
  have hε : 0 < ε := by
    by_contra h; push Not at h; nlinarith
  have hεT : ε * n ≤ ε * T := mul_le_mul_of_nonneg_left hT1 hε.le
  constructor
  · linarith
  · have hY : 2 * n - μ / 2 ≤ 1.75 * T + 1.75 := by
      rcases le_or_gt (n / 2) μ with h | h
      · linarith
      · linarith
    nlinarith

/-- The hypotheses of the corollaries hold together: `mst = TSP = M = 1`, `ε = 0` for
Corollary 3, and `n = 2`, `μ = μ̂ = 1`, `TSP = 2`, `ε = 1/2` for Corollary 4. -/
theorem factor_instance :
    (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 / 10 ∧ (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 2 * 1 ∧ |(1 : ℝ) - 1| ≤ 0 * 1 := by
  norm_num

theorem tsp12_instance :
    (1 : ℝ) ≤ 2 ∧ (1 : ℝ) ≤ 1 / 2 * 2 ∧ (2 : ℝ) ≤ 2 ∧ 2 * 2 - 2 * 1 - 1 ≤ (2 : ℝ) ∧
    (2 : ℝ) ≤ 2 * 2 - 1 ∧ (1 : ℝ) / 2 - 1 / 2 * 2 ≤ 1 ∧ (1 : ℝ) ≤ 1 := by norm_num

end MetricMST
