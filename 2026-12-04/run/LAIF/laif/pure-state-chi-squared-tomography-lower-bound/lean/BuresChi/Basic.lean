import Mathlib

/-!
# Deterministic core of the lower bound for pure-state tomography in Bures chi-squared divergence

For a pure state with weights `p i = |⟨i|ψ⟩|²` in the eigenbasis of an estimate `σ = diag s`, the Bures
chi-squared divergence is `loss p s = 2 ∑ᵢⱼ pᵢ pⱼ/(sᵢ + sⱼ) - 1`. Let `k` index the largest eigenvalue,
`B` the other indices, `δ = 1 - s k`, `t = ∑_{i ∈ B} pᵢ` and `PB = ∑_{i,j ∈ B} pᵢ pⱼ/(sᵢ + sⱼ)`.

* `pair_bound`: `∑_{i,j ∈ S} uᵢ uⱼ/(sᵢ + sⱼ) ≥ (∑ u)³/(2 ∑ uᵢ sᵢ)`.
* `loss_ge_top`: `loss ≥ 1/s k - 1`.
* `loss_ge_split`: `loss ≥ 2t - 3t² + δ(1 - t)² + 2 PB`.
* `PB_ge`: `2 PB ≥ t²/δ`.
* `small_loss_PB`: if `loss ≤ ε ≤ 1/4` then `δ < ε` and `2 PB ≤ ε`.
* `PB_ge_coupling`: if `pᵢ ≥ eᵢ/T` on `B`, then `2 PB ≥ (∑_B e)³/(T² ∑_B eᵢ sᵢ)`.
* `core`: if `loss ≤ ε ≤ 1/4`, `pᵢ ≥ eᵢ/T` on `B` and `(m ε)² ≤ a³ |B|³/(b² c)`, then
  `∑_B e < a |B|` or `T > b m` or `∑_B eᵢ sᵢ > c δ`.

Non-vacuity: `core_hyps_sat` gives an instance with `loss ≤ 1/4` that satisfies every hypothesis of
`core`, so the hypotheses are consistent, and `loss_gt_instance` an instance with loss above `1/4`, so
the hypothesis `loss ≤ ε` is a real restriction.
-/

open Finset

namespace BuresChi

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Bures chi-squared divergence of a pure state with weights `p` from `diag s`. -/
noncomputable def loss (p s : ι → ℝ) : ℝ := 2 * ∑ i, ∑ j, p i * p j / (s i + s j) - 1

/-- The part of the double sum on the indices other than `k`. -/
noncomputable def PB (k : ι) (p s : ι → ℝ) : ℝ :=
  ∑ i ∈ univ.erase k, ∑ j ∈ univ.erase k, p i * p j / (s i + s j)

/-- Sedrakyan's form of Cauchy-Schwarz with weights. -/
lemma titu {α : Type*} (t : Finset α) (w x : α → ℝ) (hw : ∀ i ∈ t, 0 < w i)
    (hx : ∀ i ∈ t, 0 < x i) :
    (∑ i ∈ t, w i) ^ 2 / ∑ i ∈ t, w i * x i ≤ ∑ i ∈ t, w i / x i := by
  have h := sq_sum_div_le_sum_sq_div t w (g := fun i => w i * x i)
    (fun i hi => mul_pos (hw i hi) (hx i hi))
  refine h.trans_eq (sum_congr rfl fun i hi => ?_)
  have h1 := (hw i hi).ne'
  have h2 := (hx i hi).ne'
  field_simp

lemma pair_bound {α : Type*} (S : Finset α) (u s : α → ℝ) (hS : S.Nonempty)
    (hu : ∀ i ∈ S, 0 < u i) (hs : ∀ i ∈ S, 0 < s i) :
    (∑ i ∈ S, u i) ^ 3 / (2 * ∑ i ∈ S, u i * s i) ≤
      ∑ i ∈ S, ∑ j ∈ S, u i * u j / (s i + s j) := by
  have hU : 0 < ∑ i ∈ S, u i := sum_pos hu hS
  have hUS : 0 < ∑ i ∈ S, u i * s i := sum_pos (fun i hi => mul_pos (hu i hi) (hs i hi)) hS
  have h := titu (S ×ˢ S) (fun q => u q.1 * u q.2) (fun q => s q.1 + s q.2)
    (fun q hq => by
      rw [mem_product] at hq
      exact mul_pos (hu _ hq.1) (hu _ hq.2))
    (fun q hq => by
      rw [mem_product] at hq
      exact add_pos (hs _ hq.1) (hs _ hq.2))
  rw [sum_product, sum_product, sum_product] at h
  have e1 : ∑ i ∈ S, ∑ j ∈ S, u i * u j = (∑ i ∈ S, u i) ^ 2 := by
    rw [sq, sum_mul_sum]
  have e2 : ∑ i ∈ S, ∑ j ∈ S, u i * u j * (s i + s j) =
      2 * (∑ i ∈ S, u i) * ∑ i ∈ S, u i * s i := by
    have : ∀ i ∈ S, ∑ j ∈ S, u i * u j * (s i + s j) =
        (u i * s i) * ∑ j ∈ S, u j + u i * ∑ j ∈ S, u j * s j := by
      intro i _
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [sum_congr rfl this, sum_add_distrib, ← sum_mul, ← sum_mul]
    ring
  simp only at h
  rw [e1, e2] at h
  refine le_trans (le_of_eq ?_) h
  field_simp

variable {p s : ι → ℝ} {k : ι}

omit [DecidableEq ι] in
/-- Jensen: the loss is at least `1/s k - 1` when `s k` is the largest eigenvalue. -/
theorem loss_ge_top (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) (hs : ∀ i, 0 < s i)
    (hk : ∀ i, s i ≤ s k) : 1 / s k - 1 ≤ loss p s := by
  have : Nonempty ι := ⟨k⟩
  have hb := pair_bound univ p s univ_nonempty (fun i _ => hp i) (fun i _ => hs i)
  rw [hp1] at hb
  have hps : ∑ i, p i * s i ≤ s k := by
    calc ∑ i, p i * s i ≤ ∑ i, p i * s k :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hk i) (hp i).le
      _ = s k := by rw [← sum_mul, hp1, one_mul]
  have hpos : 0 < ∑ i, p i * s i := sum_pos (fun i _ => mul_pos (hp i) (hs i)) univ_nonempty
  have : 1 / s k ≤ 1 / ∑ i, p i * s i := one_div_le_one_div_of_le hpos hps
  unfold loss
  have h2 : 1 / ∑ i, p i * s i = 2 * (1 ^ 3 / (2 * ∑ i, p i * s i)) := by
    field_simp
  linarith

/-- Splitting off the index `k`. -/
theorem loss_ge_split (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) (hs : ∀ i, 0 < s i)
    (hs1 : ∑ i, s i = 1) :
    2 * (∑ i ∈ univ.erase k, p i) - 3 * (∑ i ∈ univ.erase k, p i) ^ 2 +
        (1 - s k) * (1 - ∑ i ∈ univ.erase k, p i) ^ 2 + 2 * PB k p s ≤ loss p s := by
  set t := ∑ i ∈ univ.erase k, p i with ht
  have hpk : p k = 1 - t := by
    have := add_sum_erase univ p (mem_univ k); rw [hp1] at this; linarith
  have hsk1 : s k < 1 ∨ s k = 1 := by
    rcases lt_or_eq_of_le (show s k ≤ 1 by
      have := add_sum_erase univ s (mem_univ k)
      have : 0 ≤ ∑ i ∈ univ.erase k, s i := sum_nonneg fun i _ => (hs i).le
      linarith) with h | h
    · exact Or.inl h
    · exact Or.inr h
  -- the pair sum splits into (k,k), (k,B), (B,k), (B,B)
  have hsplit : ∑ i, ∑ j, p i * p j / (s i + s j) =
      p k * p k / (s k + s k) + ∑ j ∈ univ.erase k, p k * p j / (s k + s j) +
        ∑ i ∈ univ.erase k, p i * p k / (s i + s k) + PB k p s := by
    unfold PB
    rw [← add_sum_erase univ _ (mem_univ k), ← add_sum_erase univ _ (mem_univ k)]
    have : ∀ i ∈ univ.erase k, ∑ j, p i * p j / (s i + s j) =
        p i * p k / (s i + s k) + ∑ j ∈ univ.erase k, p i * p j / (s i + s j) := fun i _ =>
      (add_sum_erase univ _ (mem_univ k)).symm
    rw [sum_congr rfl this, sum_add_distrib]
    ring
  have hle : ∀ j, s k + s j ≤ 1 ∨ j = k := by
    intro j
    by_cases hj : j = k
    · exact Or.inr hj
    · left
      have h1 := add_sum_erase univ s (mem_univ k)
      have h2 := add_sum_erase (univ.erase k) s (mem_erase.2 ⟨hj, mem_univ j⟩)
      have : 0 ≤ ∑ i ∈ (univ.erase k).erase j, s i := sum_nonneg fun i _ => (hs i).le
      linarith
  have hcross1 : p k * t ≤ ∑ j ∈ univ.erase k, p k * p j / (s k + s j) := by
    rw [ht, mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hj' := (mem_erase.1 hj).1
    rcases hle j with h | h
    · rw [le_div_iff₀ (add_pos (hs k) (hs j))]
      nlinarith [mul_pos (hp k) (hp j)]
    · exact absurd h hj'
  have hcross2 : p k * t ≤ ∑ i ∈ univ.erase k, p i * p k / (s i + s k) := by
    rw [ht, mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hj' := (mem_erase.1 hj).1
    rcases hle j with h | h
    · rw [le_div_iff₀ (add_pos (hs j) (hs k))]
      nlinarith [mul_pos (hp k) (hp j)]
    · exact absurd h hj'
  have hkk : p k * p k * (1 + (1 - s k)) ≤ 2 * (p k * p k / (s k + s k)) := by
    have hsk := hs k
    rw [show 2 * (p k * p k / (s k + s k)) = p k * p k / s k by field_simp; ring,
      le_div_iff₀ hsk]
    have : 0 ≤ p k * p k := mul_self_nonneg _
    nlinarith [sq_nonneg (1 - s k)]
  unfold loss
  rw [hsplit, hpk]
  rw [hpk] at hcross1 hcross2 hkk
  nlinarith

lemma sum_erase_le_delta (_hs : ∀ i, 0 < s i) (hs1 : ∑ i, s i = 1) :
    ∑ i ∈ univ.erase k, s i = 1 - s k := by
  have := add_sum_erase univ s (mem_univ k); linarith

/-- The `B × B` block: `2 PB ≥ t²/δ`, using `sᵢ ≤ δ` on `B`. -/
theorem PB_ge (hp : ∀ i, 0 < p i) (hs : ∀ i, 0 < s i) (hs1 : ∑ i, s i = 1)
    (hB : (univ.erase k).Nonempty) :
    (∑ i ∈ univ.erase k, p i) ^ 2 / (1 - s k) ≤ 2 * PB k p s := by
  have hb := pair_bound (univ.erase k) p s hB (fun i _ => hp i) (fun i _ => hs i)
  have hδ := sum_erase_le_delta (k := k) hs hs1
  have hsi : ∀ i ∈ univ.erase k, s i ≤ 1 - s k := by
    intro i hi
    rw [← hδ]
    exact single_le_sum (fun j _ => (hs j).le) hi
  have ht : 0 < ∑ i ∈ univ.erase k, p i := sum_pos (fun i _ => hp i) hB
  have hdpos : 0 < 1 - s k := by
    rw [← hδ]; exact sum_pos (fun i _ => hs i) hB
  have hps : ∑ i ∈ univ.erase k, p i * s i ≤ (∑ i ∈ univ.erase k, p i) * (1 - s k) := by
    rw [sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hsi i hi) (hp i).le
  have hpspos : 0 < ∑ i ∈ univ.erase k, p i * s i :=
    sum_pos (fun i _ => mul_pos (hp i) (hs i)) hB
  unfold PB
  calc (∑ i ∈ univ.erase k, p i) ^ 2 / (1 - s k)
      = (∑ i ∈ univ.erase k, p i) ^ 3 / ((∑ i ∈ univ.erase k, p i) * (1 - s k)) := by
        field_simp
    _ ≤ (∑ i ∈ univ.erase k, p i) ^ 3 / (∑ i ∈ univ.erase k, p i * s i) :=
        div_le_div_of_nonneg_left (by positivity) hpspos hps
    _ = 2 * ((∑ i ∈ univ.erase k, p i) ^ 3 / (2 * ∑ i ∈ univ.erase k, p i * s i)) := by
        field_simp
    _ ≤ _ := by linarith

/-- A small loss forces `δ < ε` and `2 PB ≤ ε`. -/
theorem small_loss_PB (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) (hs : ∀ i, 0 < s i)
    (hs1 : ∑ i, s i = 1) (hk : ∀ i, s i ≤ s k) (hB : (univ.erase k).Nonempty) {ε : ℝ}
    (hε : ε ≤ 1 / 4) (hL : loss p s ≤ ε) : 1 - s k < ε ∧ 2 * PB k p s ≤ ε := by
  have hδ := sum_erase_le_delta (k := k) hs hs1
  have hdpos : 0 < 1 - s k := by rw [← hδ]; exact sum_pos (fun i _ => hs i) hB
  have hskpos := hs k
  have htop := loss_ge_top hp hp1 hs hk
  have hdε : 1 - s k < ε := by
    -- 1/s k - 1 = δ/(1-δ) > δ
    have : 1 - s k < 1 / s k - 1 := by
      rw [lt_sub_iff_add_lt, lt_div_iff₀ hskpos]
      nlinarith
    linarith
  refine ⟨hdε, ?_⟩
  have hsplit := loss_ge_split (k := k) hp hp1 hs hs1
  have hPB := PB_ge (k := k) hp hs hs1 hB
  set t := ∑ i ∈ univ.erase k, p i
  have ht0 : 0 ≤ t := sum_nonneg fun i _ => (hp i).le
  by_cases h23 : t ≤ 2 / 3
  · nlinarith [sq_nonneg (1 - t), mul_nonneg hdpos.le (sq_nonneg (1 - t))]
  · exfalso
    simp only [not_le] at h23
    -- 2 PB ≥ t²/δ > 4 t², so loss > 2t + t² > 4/3
    have h4 : 4 * t ^ 2 < t ^ 2 / (1 - s k) := by
      rw [lt_div_iff₀ hdpos]; nlinarith
    nlinarith [mul_nonneg hdpos.le (sq_nonneg (1 - t))]

/-- Coupling step: lower weights `eᵢ/T` on `B` give `2 PB ≥ (∑_B e)³/(T² ∑_B eᵢ sᵢ)`. -/
theorem PB_ge_coupling (hs : ∀ i, 0 < s i) (hB : (univ.erase k).Nonempty) {e : ι → ℝ} {T : ℝ}
    (he : ∀ i, 0 < e i) (hT : 0 < T) (hpe : ∀ i ∈ univ.erase k, e i / T ≤ p i) :
    (∑ i ∈ univ.erase k, e i) ^ 3 / (T ^ 2 * ∑ i ∈ univ.erase k, e i * s i) ≤ 2 * PB k p s := by
  have hb := pair_bound (univ.erase k) e s hB (fun i _ => he i) (fun i _ => hs i)
  have hmono : ∑ i ∈ univ.erase k, ∑ j ∈ univ.erase k, e i * e j / (s i + s j) ≤
      T ^ 2 * PB k p s := by
    unfold PB
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hi' := hpe i hi
    have hj' := hpe j hj
    rw [div_le_iff₀ hT] at hi' hj'
    have hsij := add_pos (hs i) (hs j)
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hsij]
    nlinarith [he i, he j, mul_le_mul hi' hj' (he j).le (by nlinarith [he i])]
  have hES : 0 < ∑ i ∈ univ.erase k, e i * s i := sum_pos (fun i _ => mul_pos (he i) (hs i)) hB
  have : (∑ i ∈ univ.erase k, e i) ^ 3 / (T ^ 2 * ∑ i ∈ univ.erase k, e i * s i) =
      2 * ((∑ i ∈ univ.erase k, e i) ^ 3 / (2 * ∑ i ∈ univ.erase k, e i * s i)) / T ^ 2 := by
    field_simp
  rw [this, div_le_iff₀ (by positivity)]
  nlinarith

/-- The deterministic core of Theorem 1: a loss at most `ε` forces one of the three events to fail. -/
theorem core (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) (hs : ∀ i, 0 < s i) (hs1 : ∑ i, s i = 1)
    (hk : ∀ i, s i ≤ s k) (hB : (univ.erase k).Nonempty) {e : ι → ℝ} {T : ℝ}
    (he : ∀ i, 0 < e i) (hT : 0 < T) (hpe : ∀ i ∈ univ.erase k, e i / T ≤ p i)
    {a b c m ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hm : 0 < m) (hε : ε ≤ 1 / 4)
    (hmε : (m * ε) ^ 2 ≤ a ^ 3 * ((univ.erase k).card : ℝ) ^ 3 / (b ^ 2 * c))
    (hL : loss p s ≤ ε) :
    ∑ i ∈ univ.erase k, e i < a * (univ.erase k).card ∨ b * m < T ∨
      c * (1 - s k) < ∑ i ∈ univ.erase k, e i * s i := by
  obtain ⟨hdε, hPB⟩ := small_loss_PB hp hp1 hs hs1 hk hB hε hL
  have hcoup := PB_ge_coupling hs hB he hT hpe
  by_contra hcon
  simp only [not_or, not_lt] at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  set A := ∑ i ∈ univ.erase k, e i
  set K : ℝ := ((univ.erase k).card : ℝ)
  set Q := ∑ i ∈ univ.erase k, e i * s i
  have hK : 0 < K := by simp only [K]; exact_mod_cast hB.card_pos
  have hQ : 0 < Q := sum_pos (fun i _ => mul_pos (he i) (hs i)) hB
  have hδ := sum_erase_le_delta (k := k) hs hs1
  have hdpos : 0 < 1 - s k := by rw [← hδ]; exact sum_pos (fun i _ => hs i) hB
  have hεpos : 0 < ε := lt_trans hdpos hdε
  -- A³/(T² Q) > a³K³/(b² m² c ε) ≥ ε
  have hA3 : (a * K) ^ 3 ≤ A ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
  have hT2 : T ^ 2 ≤ (b * m) ^ 2 := pow_le_pow_left₀ hT.le h2 2
  have hQε : Q < c * ε := lt_of_le_of_lt h3 (mul_lt_mul_of_pos_left hdε hc)
  have hden : T ^ 2 * Q < (b * m) ^ 2 * (c * ε) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hT2 hQ.le)
      (mul_lt_mul_of_pos_left hQε (by positivity))
  have hkey : (b * m) ^ 2 * (c * ε) * ε ≤ (a * K) ^ 3 := by
    rw [le_div_iff₀ (by positivity)] at hmε
    nlinarith
  have : ε < A ^ 3 / (T ^ 2 * Q) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left hden hεpos]
  linarith

/-! ## Non-vacuity -/

/-- An instance with loss at most `1/4` that satisfies every hypothesis of `core`. -/
theorem core_hyps_sat :
    let p : Fin 2 → ℝ := ![99 / 100, 1 / 100]
    let s : Fin 2 → ℝ := ![98 / 100, 2 / 100]
    loss p s ≤ 1 / 4 ∧ (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧ (∀ i, 0 < s i) ∧ ∑ i, s i = 1 ∧
      (∀ i, s i ≤ s 0) ∧ (univ.erase (0 : Fin 2)).Nonempty ∧
      (∀ i ∈ univ.erase (0 : Fin 2), (![1, 1] : Fin 2 → ℝ) i / 100 ≤ p i) ∧
      ((1 / 4 : ℝ) * (1 / 4)) ^ 2 ≤
        (1 / 2 : ℝ) ^ 3 * ((univ.erase (0 : Fin 2)).card : ℝ) ^ 3 / ((2 : ℝ) ^ 2 * 8) := by
  intro p s
  have hB : univ.erase (0 : Fin 2) = {1} := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [loss, p, s, Fin.sum_univ_two]; norm_num
  · intro i; fin_cases i <;> simp [p]
  · simp [p, Fin.sum_univ_two]; norm_num
  · intro i; fin_cases i <;> simp [s]
  · simp [s, Fin.sum_univ_two]; norm_num
  · intro i; fin_cases i <;> norm_num [s]
  · rw [hB]; exact singleton_nonempty 1
  · rw [hB]; intro i hi; rw [mem_singleton] at hi; subst hi; simp [p]
  · rw [hB]; norm_num

/-- An instance with loss above `1/4`. -/
theorem loss_gt_instance :
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let s : Fin 2 → ℝ := ![9 / 10, 1 / 10]
    1 / 4 < loss p s := by
  intro p s
  simp [loss, p, s, Fin.sum_univ_two]; norm_num

end BuresChi
