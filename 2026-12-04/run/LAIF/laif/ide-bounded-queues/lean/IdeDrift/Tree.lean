import Mathlib

/-!
# Core inequalities for trees of segments (Theorems 6b to 6d)

The proofs of Theorems 6b, 6c and 6d (PROOFS.md, Sections 13 to 15) combine facts about the fluid flow at a few
time points (activity of a fed segment, Lipschitz bounds of labels, the Vickrey timing of a simple segment, queue
dynamics) by inequality reasoning. This file checks that reasoning. The facts about the flow enter as hypotheses on
real numbers, one hypothesis per fact; their derivation from the model is the written part of the proofs.

* `exists_ratio_ge`: some term of a finite family has ratio at least the ratio of the sums.
* `node_step`: the node step of Lemma R* (a node inherits the potential bound of its fed children).
* `queue_out_ge`, `segment_step`, `delay_step`: the segment step of Lemma R*.
* `absorption`: Lemma Ab; `ab_pin`: Lemma Ab'.
* `travel_time`, `travel_gap`: Lemma TT; `travel_time_star`: Lemma TT*; `tt2_solve`: Lemma TT2.
* `olb_drain`: the last step of Lemma OLB.

Each main statement has a companion `..._nonvacuous` that instantiates all hypotheses at concrete values and
attains the bound with equality.
-/

open Finset

namespace IdeDrift.Tree

/-- Some term of a nonempty finite family with positive weights has ratio at least the ratio of the sums. -/
theorem exists_ratio_ge {ι : Type*} (J : Finset ι) (hJ : J.Nonempty) (x β : ι → ℝ)
    (hβ : ∀ k ∈ J, 0 < β k) :
    ∃ k ∈ J, (∑ j ∈ J, x j) / (∑ j ∈ J, β j) ≤ x k / β k := by
  by_contra h
  push Not at h
  have hS : 0 < ∑ j ∈ J, β j := Finset.sum_pos hβ hJ
  have hlt' : ∀ k ∈ J, x k < (∑ j ∈ J, x j) / (∑ j ∈ J, β j) * β k := by
    intro k hk
    have := h k hk
    rwa [div_lt_iff₀ (hβ k hk)] at this
  have hlt : ∑ j ∈ J, x j < ∑ j ∈ J, (∑ i ∈ J, x i) / (∑ i ∈ J, β i) * β j :=
    Finset.sum_lt_sum_of_nonempty hJ hlt'
  rw [← Finset.mul_sum, div_mul_cancel₀ _ hS.ne'] at hlt
  exact lt_irrefl _ hlt

/-- Node step of Lemma R*. For the children `k ∈ J` fed in `[θ₁, θ₂]`, `Rk1 k`, `Rkt k` are `R_k + θ` at `θ₁` and at
the last feed time `t_k`, `Lwt k` is `ℓ_w + θ` at `t_k`, and `Lw1`, `Lw2` are `ℓ_w + θ` at `θ₁`, `θ₂`. Hypotheses:
`ℓ_w ≤ R_k` at `θ₁`, activity at `t_k`, the bound of Lemma R* for each child, `ℓ_w + θ` falls by at most `ε` on
`[t_k, θ₂]`, and every arrival at `w` enters a fed child. -/
theorem node_step {ι : Type*} (J : Finset ι) (hJ : J.Nonempty) (β ΔX e : ι → ℝ)
    (Lw1 Lw2 ε b ΔA : ℝ) (Rk1 Rkt Lwt : ι → ℝ)
    (hβ : ∀ k ∈ J, 0 < β k) (hb : ∑ k ∈ J, β k ≤ b)
    (hA : ∑ k ∈ J, ΔX k = ΔA) (hA0 : 0 ≤ ΔA)
    (hle : ∀ k ∈ J, Lw1 ≤ Rk1 k)
    (hact : ∀ k ∈ J, Rkt k = Lwt k)
    (hR : ∀ k ∈ J, ΔX k / β k - e k ≤ Rkt k - Rk1 k)
    (he : ∀ k ∈ J, e k ≤ ε)
    (hfall : ∀ k ∈ J, Lwt k - ε ≤ Lw2) :
    ΔA / b - 2 * ε ≤ Lw2 - Lw1 := by
  obtain ⟨k, hk, hkr⟩ := exists_ratio_ge J hJ ΔX β hβ
  have hS : 0 < ∑ j ∈ J, β j := Finset.sum_pos hβ hJ
  have h1 : ΔA / b ≤ ΔA / ∑ j ∈ J, β j := div_le_div_of_nonneg_left hA0 hS hb
  have h2 : ΔA / ∑ j ∈ J, β j ≤ ΔX k / β k := by rw [← hA]; exact hkr
  have h3 := hle k hk
  have h4 := hact k hk
  have h5 := hR k hk
  have h6 := he k hk
  have h7 := hfall k hk
  linarith

/-- The queue of a segment gains at least the fraction `γ = c/ā` of its inflow: on a first part the queue empties
(outflow at least inflow), on the rest it is nonempty and drains at `c` while the inflow is at most `ā`. -/
theorem queue_out_ge (ΔX₁ ΔX₂ ΔO₁ ΔO₂ c abar d γ : ℝ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hγ : γ * abar = c)
    (hX1 : 0 ≤ ΔX₁) (hO1 : ΔX₁ ≤ ΔO₁) (hO2 : ΔO₂ = c * d) (hX2 : ΔX₂ ≤ abar * d) :
    γ * (ΔX₁ + ΔX₂) ≤ ΔO₁ + ΔO₂ := by
  have h1 : γ * ΔX₁ ≤ ΔX₁ := by nlinarith
  have h2 : γ * ΔX₂ ≤ γ * (abar * d) := mul_le_mul_of_nonneg_left hX2 hγ0
  have h3 : γ * (abar * d) = c * d := by rw [← mul_assoc, hγ]
  rw [mul_add]
  linarith

/-- Segment step of Lemma R* for a queue-capable segment: `ΔW = (ΔX − ΔO)/c` (waiting time from inflow and queue
outflow), the node bound at the end node `ΔA/b − E ≤ ΔL`, arrivals lag the queue outflow by the transit time
(`ΔO − c T ≤ ΔA`), and `γ ΔX ≤ ΔO`. With `b ≤ c` the route potential satisfies the bound with
`1/β = (1 − γ)/c + γ/b` and `e = c T/b + E`. -/
theorem segment_step (ΔX ΔO ΔW ΔL ΔA c b γ T E : ℝ)
    (hc : 0 < c) (hb : 0 < b) (hbc : b ≤ c)
    (hW : ΔW = (ΔX - ΔO) / c)
    (hL : ΔA / b - E ≤ ΔL)
    (hA : ΔO - c * T ≤ ΔA)
    (hO : γ * ΔX ≤ ΔO) :
    ΔX * ((1 - γ) / c + γ / b) - (c * T / b + E) ≤ ΔW + ΔL := by
  have k : 0 ≤ 1 / b - 1 / c := by
    have := one_div_le_one_div_of_le hb hbc
    linarith
  have hAb : (ΔO - c * T) / b ≤ ΔA / b := div_le_div_of_nonneg_right hA hb.le
  have hk : γ * ΔX * (1 / b - 1 / c) ≤ ΔO * (1 / b - 1 / c) := mul_le_mul_of_nonneg_right hO k
  have eq1 : (ΔX - ΔO) / c + (ΔO - c * T) / b = ΔX / c + ΔO * (1 / b - 1 / c) - c * T / b := by
    field_simp
    ring
  have eq2 : ΔX * ((1 - γ) / c + γ / b) = ΔX / c + γ * ΔX * (1 / b - 1 / c) := by
    field_simp
    ring
  rw [hW, eq2]
  linarith

/-- Segment step of Lemma R* for a delay line: no queue, so `ΔW = 0`, and arrivals lag the inflow by at most
`ā T`. -/
theorem delay_step (ΔX ΔL ΔA b abar T E : ℝ) (hb : 0 < b)
    (hL : ΔA / b - E ≤ ΔL) (hA : ΔX - abar * T ≤ ΔA) :
    ΔX / b - (abar * T / b + E) ≤ ΔL := by
  have : (ΔX - abar * T) / b ≤ ΔA / b := div_le_div_of_nonneg_right hA hb.le
  have eq : (ΔX - abar * T) / b = ΔX / b - abar * T / b := by ring
  linarith

/-- Lemma Ab (absorption at the source). Root segments `σ ∈ Rt`; a fed one has its last feed time `θσ σ`, where
it is active (`Rth σ = ℓth σ`) and the pin holds; at `y` the source label is at most every route label; the bound
of Lemma R* holds between `y` and `θσ σ`; unfed segments receive nothing; and the source sends `κ (b − y)`. -/
theorem absorption {ι : Type*} (Rt : Finset ι) (fed : ι → Prop) [DecidablePred fed]
    (β e ΔX Rth Ry θσ ℓth : ι → ℝ) (κ y b A ℓy : ℝ)
    (hβ : ∀ σ ∈ Rt, 0 < β σ) (he : ∀ σ ∈ Rt, 0 ≤ e σ)
    (hpin_y : ℓy ≤ A + b - y)
    (hunfed : ∀ σ ∈ Rt, ¬ fed σ → ΔX σ = 0)
    (hact : ∀ σ ∈ Rt, fed σ → Rth σ = ℓth σ)
    (hpin : ∀ σ ∈ Rt, fed σ → ℓth σ ≤ A + b - θσ σ)
    (hmin : ∀ σ ∈ Rt, ℓy ≤ Ry σ)
    (hR : ∀ σ ∈ Rt, fed σ → ΔX σ / β σ - e σ ≤ (Rth σ + θσ σ) - (Ry σ + y))
    (hsum : ∑ σ ∈ Rt, ΔX σ = κ * (b - y)) :
    κ * (b - y) ≤ (∑ σ ∈ Rt, β σ) * (A + b - y - ℓy) + ∑ σ ∈ Rt, β σ * e σ := by
  rw [← hsum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro σ hσ
  have hb := hβ σ hσ
  have hG : 0 ≤ A + b - y - ℓy := by linarith
  by_cases hf : fed σ
  · have h1 := hR σ hσ hf
    have h2 := hact σ hσ hf
    have h3 := hpin σ hσ hf
    have h4 := hmin σ hσ
    have h5 : ΔX σ / β σ ≤ (A + b - y - ℓy) + e σ := by linarith
    have h6 := (div_le_iff₀ hb).mp h5
    nlinarith
  · rw [hunfed σ hσ hf]
    nlinarith [mul_nonneg hb.le hG, mul_nonneg hb.le (he σ hσ)]

/-- Lemma Ab' (absorption as a pin of slope `1 − κ/S`). -/
theorem ab_pin (κ S A C b y ℓy : ℝ) (hS : 0 < S)
    (h : κ * (b - y) ≤ S * (A + b - y - ℓy) + C) :
    ℓy ≤ A + C / S + (1 - κ / S) * (b - y) := by
  have eq : A + C / S + (1 - κ / S) * (b - y) = (S * A + C + (S - κ) * (b - y)) / S := by
    field_simp
  rw [eq, le_div_iff₀ hS]
  nlinarith

/-- Lemma TT, first part. Nodes `v_0 = s, v_1, …, v_n` of a route, entry times `t i`; `bL i = ℓ_{v_i}(t_i)` and
`a (i+1) = ℓ_{v_{i+1}}(t_i)`. Activity: `ℓ_{v_i}(t_i) = (t_{i+1} − t_i) + ℓ_{v_{i+1}}(t_i)`; Lipschitz:
`ℓ_{v_{i+1}}` rises by at most `ρ` per unit time. -/
theorem travel_time (n : ℕ) (t a bL : ℕ → ℝ) (ρ : ℝ)
    (hact : ∀ i < n, bL i = (t (i + 1) - t i) + a (i + 1))
    (hlip : ∀ i < n, bL (i + 1) ≤ a (i + 1) + ρ * (t (i + 1) - t i)) :
    bL n ≤ bL 0 + (ρ - 1) * (t n - t 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih (fun i hi => hact i (by omega)) (fun i hi => hlip i (by omega))
    have h2 := hact n (by omega)
    have h3 := hlip n (by omega)
    nlinarith

/-- Lemma TT, second part: the realized travel time to `w_q` exceeds the label at `s` by at most `ρ` times the
time spent before entering `q` (`bL n ≥ τ − t n`, since `q` is active at `t n`). -/
theorem travel_gap (n : ℕ) (t a bL : ℕ → ℝ) (ρ τ : ℝ)
    (hact : ∀ i < n, bL i = (t (i + 1) - t i) + a (i + 1))
    (hlip : ∀ i < n, bL (i + 1) ≤ a (i + 1) + ρ * (t (i + 1) - t i))
    (hq : τ - t n ≤ bL n) :
    (τ - t 0) - bL 0 ≤ ρ * (t n - t 0) := by
  have := travel_time n t a bL ρ hact hlip
  nlinarith

/-- Lemma TT*. `ρ (i+1)` is the Lipschitz constant at `v_{i+1}`; a queue-capable segment `qc (i+1)` takes at most
the label at its start; `P` multiplies `1 + ρ` over the queue-capable segments and `H` adds the transit times of the
delay lines. Then `(t_n − t_0) + ℓ_{v_n}(t_n) ≤ P_n (ℓ_s(t_0) + ρ̄ H_n)`. -/
theorem travel_time_star (n : ℕ) (t a bL ρ P H : ℕ → ℝ) (qc : ℕ → Prop) [DecidablePred qc] (ρbar : ℝ)
    (hact : ∀ i < n, bL i = (t (i + 1) - t i) + a (i + 1))
    (hlip : ∀ i < n, bL (i + 1) ≤ a (i + 1) + ρ (i + 1) * (t (i + 1) - t i))
    (hρ0 : ∀ i, 0 ≤ ρ i) (hρ : ∀ i, ρ i ≤ ρbar)
    (hqc : ∀ i < n, qc (i + 1) → t (i + 1) - t i ≤ bL i)
    (hmono : ∀ i < n, t i ≤ t (i + 1)) (hb0 : ∀ i, 0 ≤ bL i)
    (hP0 : P 0 = 1) (hP : ∀ i, P (i + 1) = (if qc (i + 1) then 1 + ρ (i + 1) else 1) * P i)
    (hH0 : H 0 = 0) (hH : ∀ i, H (i + 1) = H i + (if qc (i + 1) then 0 else t (i + 1) - t i)) :
    (t n - t 0) + bL n ≤ P n * (bL 0 + ρbar * H n) ∧ 1 ≤ P n ∧ t 0 ≤ t n ∧ 0 ≤ H n := by
  induction n with
  | zero => simp [hP0, hH0]
  | succ n ih =>
    obtain ⟨h1, hP1, ht, hH1⟩ := ih (fun i hi => hact i (by omega)) (fun i hi => hlip i (by omega))
      (fun i hi => hqc i (by omega)) (fun i hi => hmono i (by omega))
    have ha := hact n (by omega)
    have hl := hlip n (by omega)
    have hm := hmono n (by omega)
    have hρn := hρ0 (n + 1)
    have hρb := hρ (n + 1)
    have hbn := hb0 n
    have hρbar0 : 0 ≤ ρbar := le_trans hρn hρb
    rw [hP n, hH n]
    by_cases hq : qc (n + 1)
    · simp only [hq, ↓reduceIte, add_zero]
      have hd := hqc n (by omega) hq
      have hΔ : t (n + 1) - t n ≤ (t n - t 0) + bL n := by linarith
      have hρΔ : ρ (n + 1) * (t (n + 1) - t n) ≤ ρ (n + 1) * ((t n - t 0) + bL n) :=
        mul_le_mul_of_nonneg_left hΔ hρn
      have key : (t (n + 1) - t 0) + bL (n + 1) ≤ (1 + ρ (n + 1)) * ((t n - t 0) + bL n) := by
        nlinarith
      refine ⟨?_, ?_, by linarith, hH1⟩
      · calc (t (n + 1) - t 0) + bL (n + 1) ≤ (1 + ρ (n + 1)) * ((t n - t 0) + bL n) := key
          _ ≤ (1 + ρ (n + 1)) * (P n * (bL 0 + ρbar * H n)) :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
          _ = (1 + ρ (n + 1)) * P n * (bL 0 + ρbar * H n) := by ring
      · nlinarith
    · simp only [hq, ↓reduceIte, one_mul]
      have hΔ0 : 0 ≤ t (n + 1) - t n := by linarith
      have hρΔ : ρ (n + 1) * (t (n + 1) - t n) ≤ ρbar * (t (n + 1) - t n) :=
        mul_le_mul_of_nonneg_right hρb hΔ0
      have key : (t (n + 1) - t 0) + bL (n + 1) ≤ ((t n - t 0) + bL n) + ρbar * (t (n + 1) - t n) := by
        nlinarith
      have h0 : 0 ≤ ρbar * (t (n + 1) - t n) := mul_nonneg hρbar0 hΔ0
      have hPd : ρbar * (t (n + 1) - t n) ≤ P n * (ρbar * (t (n + 1) - t n)) := by nlinarith
      refine ⟨?_, hP1, by linarith, by linarith⟩
      calc (t (n + 1) - t 0) + bL (n + 1) ≤ ((t n - t 0) + bL n) + ρbar * (t (n + 1) - t n) := key
        _ ≤ P n * (bL 0 + ρbar * H n) + P n * (ρbar * (t (n + 1) - t n)) := by linarith
        _ = P n * (bL 0 + ρbar * (H n + (t (n + 1) - t n))) := by ring

/-- Lemma TT2: solving `L ≤ K + λπ (L + ρH)` for `L` when `λπ < 1`. -/
theorem tt2_solve (L K lam pi ρH : ℝ) (hlp : lam * pi < 1)
    (h : L ≤ K + lam * pi * (L + ρH)) :
    L ≤ (K + lam * pi * ρH) / (1 - lam * pi) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- Last step of Lemma OLB: from `c (h − T) ≤ b (A + (h − T)) + C` with `b < c`. -/
theorem olb_drain (c bw h T Aw Cw : ℝ) (hbc : bw < c)
    (hd : c * (h - T) ≤ bw * (Aw + (h - T)) + Cw) :
    h ≤ T + (bw * Aw + Cw) / (c - bw) := by
  have : h - T ≤ (bw * Aw + Cw) / (c - bw) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  linarith

/-! ## Non-vacuity: all hypotheses hold at concrete values, and the bounds are attained. -/

theorem node_step_nonvacuous : (2 : ℝ) / 2 - 2 * 0 = 1 - 0 ∧ (2 : ℝ) / 2 - 2 * 0 ≤ 1 - 0 :=
  ⟨by norm_num, node_step ({0, 1} : Finset ℕ) (by simp) (fun _ => 1) (fun _ => 1) (fun _ => 0)
    0 1 0 2 2 (fun _ => 0) (fun _ => 1) (fun _ => 1)
    (by simp) (by norm_num) (by norm_num) (by norm_num) (by simp) (by simp) (by simp) (by simp) (by simp)⟩

theorem segment_step_nonvacuous :
    (2 : ℝ) * ((1 - 1 / 2) / 2 + (1 / 2) / 1) - (2 * 0 / 1 + 0) = 3 / 2 ∧
    (2 : ℝ) * ((1 - 1 / 2) / 2 + (1 / 2) / 1) - (2 * 0 / 1 + 0) ≤ 1 / 2 + 1 :=
  ⟨by norm_num, segment_step 2 1 (1 / 2) 1 1 2 1 (1 / 2) 0 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

theorem absorption_nonvacuous :
    (2 : ℝ) * (1 - 0) ≤ (∑ _σ ∈ ({0, 1} : Finset ℕ), (1 : ℝ)) * (0 + 1 - 0 - 0) +
      ∑ _σ ∈ ({0, 1} : Finset ℕ), (1 : ℝ) * 0 :=
  absorption ({0, 1} : Finset ℕ) (fun _ => True) (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 0)
    (fun _ => 0) (fun _ => 1) (fun _ => 0) 2 0 1 0 0
    (by simp) (by simp) (by norm_num) (by simp) (by simp) (by simp) (by simp) (by simp) (by norm_num)

theorem travel_time_star_nonvacuous :
    ((1 : ℝ) - 0) + 1 ≤ 2 * (1 + 0 * 0) ∧ (1 : ℝ) ≤ 2 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 0 := by
  have := travel_time_star 1 (fun i => (i : ℝ)) (fun _ => 0) (fun _ => 1) (fun _ => 1)
    (fun i => (2 : ℝ) ^ i) (fun _ => 0) (fun _ => True) 1
    (by intro i hi; interval_cases i; norm_num) (by intro i hi; interval_cases i; norm_num)
    (by intro i; norm_num) (by intro i; norm_num) (by intro i hi _; interval_cases i; norm_num)
    (by intro i hi; interval_cases i; norm_num) (by intro i; norm_num) (by simp)
    (by intro i; show (2 : ℝ) ^ (i + 1) = (1 + 1) * 2 ^ i; ring) (by simp) (by intro i; simp)
  simpa using this

end IdeDrift.Tree
