import BdspSpace.Params

/-!
# The parameter choice of Theorems 5 and 6 (one bit per matrix entry)

With `X = min (√n / 2) (n / (32 (S + 1)))`, `2 ^ h` the largest power of two at most `X` (so `ℓ + 1 = 2 ^ h`),
`p = ⌊n / (4 · 2 ^ h)⌋`, `N = 4 (S + 1) 2 ^ h` and `B = b ⌈log₂ n⌉`, the instance has at most `n` nodes
(`1 + N + p + |P|` with `|P| = p 2 ^ h + 2 ^ (h + 1) - 1`), the advice is at most half of the private information
(`2 (S + 1) |P| ≤ N p`), and inequality (★) with one bit per entry, or `T ≥ ℓ + 1`, gives the bound of
Theorems 5 and 6. For the weighted instance of Theorem 6, `K ≥ 2 (ℓ + 2) / ε` separates the two distances
`K + ℓ + 2` and `3 K + ℓ + 2` by more than the factor `3 - ε`, and for `ε ≥ 8 / √n` the largest weight
`H = 3 K + ℓ + 3` is at most `n`.

* `param_choice_bit`: the statements above.
* `param_choice_bit_nonvacuous`: all hypotheses hold for `n = 2 ^ 40`, `S = 0`, `b = 1`, and the bound exceeds 2.
-/

namespace BdspSpace

open Real

set_option maxHeartbeats 800000 in
theorem param_choice_bit (n b S h p : ℕ) (hn : 256 ≤ n) (hb : 1 ≤ b) (hS : 64 * (S + 1) ≤ n)
    (hh1 : (2 : ℝ) ^ h ≤ min (√(n : ℝ) / 2) ((n : ℝ) / (32 * (S + 1))))
    (hh2 : min (√(n : ℝ) / 2) ((n : ℝ) / (32 * (S + 1))) < 2 ^ (h + 1))
    (hp : p = n / (4 * 2 ^ h)) :
    1 + 4 * (S + 1) * 2 ^ h + p + (p * 2 ^ h + (2 ^ (h + 1) - 1)) ≤ n ∧
    2 * ((S + 1) * (p * 2 ^ h + (2 ^ (h + 1) - 1))) ≤ 4 * (S + 1) * 2 ^ h * p ∧
    (∀ (ε : ℝ) (K : ℕ), 0 < ε → 2 * ((2 : ℝ) ^ h + 1) / ε ≤ K →
      (3 - ε) * ((K : ℝ) + (2 ^ h + 1)) < 3 * K + (2 ^ h + 1)) ∧
    (∀ (ε : ℝ) (K : ℕ), 8 / √(n : ℝ) ≤ ε → (K : ℝ) < 2 * ((2 : ℝ) ^ h + 1) / ε + 1 →
      3 * K + 2 ^ h + 2 ≤ n) ∧
    ∀ T : ℕ, (2 ^ h ≤ T ∨ 4 * (S + 1) * 2 ^ h * p ≤
        (S + 1) * (p * 2 ^ h + (2 ^ (h + 1) - 1)) + 4 * (S + 1) * 2 ^ h * T * h * (b * Nat.clog 2 n + 2)) →
      min (√(n : ℝ) / (5 / 2 * logb 2 n * (b * logb 2 n + b + 2))) ((n : ℝ) / (64 * (S + 1))) ≤ T := by
  obtain ⟨hl8, hl1, hl2, hcl⟩ := log_facts n hn
  set ln := logb 2 n with hln
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsq : (16 : ℝ) ≤ √(n : ℝ) := by
    rw [show (16 : ℝ) = √256 by rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hsqsq : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn0.le
  have hS1 : (0 : ℝ) < S + 1 := by positivity
  have hln8 : (8 : ℝ) ≤ ln := le_trans (by exact_mod_cast hl8) hl1
  have h2a : (2 : ℝ) ^ h ≤ √(n : ℝ) / 2 := le_trans hh1 (min_le_left _ _)
  have h2b : (2 : ℝ) ^ h ≤ (n : ℝ) / (32 * (S + 1)) := le_trans hh1 (min_le_right _ _)
  have hX2 : (2 : ℝ) ≤ min (√(n : ℝ) / 2) ((n : ℝ) / (32 * (S + 1))) := by
    apply le_min (by linarith)
    rw [le_div_iff₀ (by positivity)]
    have : ((64 * (S + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hS
    push_cast at this; linarith
  have hh : 1 ≤ h := by
    by_contra h0; push Not at h0
    have : h = 0 := by omega
    have e : (2 : ℝ) ^ (h + 1) = 2 := by rw [this]; norm_num
    linarith [hh2, hX2]
  have h2h : 2 * (h : ℝ) + 2 ≤ ln := by
    have e : (2 : ℝ) ^ (2 * h + 2) ≤ n := by
      have : (2 : ℝ) ^ (h + 1) ≤ √(n : ℝ) := by rw [pow_succ]; linarith
      calc (2 : ℝ) ^ (2 * h + 2) = 2 ^ (h + 1) * 2 ^ (h + 1) := by ring
        _ ≤ √(n : ℝ) * √(n : ℝ) := mul_le_mul this this (by positivity) (by positivity)
        _ = n := hsqsq
    rw [hln, Real.le_logb_iff_rpow_le (by norm_num) hn0]
    rw [show 2 * (h : ℝ) + 2 = ((2 * h + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]; exact e
  have hpdiv : 4 * 2 ^ h * p ≤ n ∧ n < 4 * 2 ^ h * (p + 1) := by
    rw [hp]; exact ⟨Nat.mul_div_le n _, Nat.lt_mul_div_succ n (by positivity)⟩
  have hp_lo : √(n : ℝ) / 2 - 1 ≤ p := by
    have h1 : (n : ℝ) < 4 * 2 ^ h * (p + 1) := by exact_mod_cast hpdiv.2
    have h3 : √(n : ℝ) * √(n : ℝ) < √(n : ℝ) * (2 * (p + 1)) := by
      rw [hsqsq]; nlinarith
    have := lt_of_mul_lt_mul_left h3 (Real.sqrt_nonneg _)
    linarith
  have hp_hi : (4 : ℝ) * 2 ^ h * p ≤ n := by exact_mod_cast hpdiv.1
  have hp7 : 7 ≤ p := by
    have : (7 : ℝ) ≤ p := by linarith
    exact_mod_cast this
  have hP : p * 2 ^ h + (2 ^ (h + 1) - 1) ≤ 2 * (p * 2 ^ h) := by
    have e1 : 2 ^ (h + 1) - 1 ≤ 2 ^ (h + 1) := Nat.sub_le _ _
    have e2 : 2 ^ (h + 1) ≤ p * 2 ^ h :=
      calc 2 ^ (h + 1) = 2 * 2 ^ h := by ring
        _ ≤ p * 2 ^ h := Nat.mul_le_mul_right _ (by omega)
    linarith
  have hnr : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqn : √(n : ℝ) ≤ n / 16 := by nlinarith
  have hq2 : (2 : ℝ) ≤ 2 ^ h :=
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ h := pow_le_pow_right₀ (by norm_num) hh
  have hq : 4 * ((S : ℝ) + 1) * 2 ^ h ≤ n / 8 := by
    have := mul_le_mul_of_nonneg_left h2b (by positivity : (0 : ℝ) ≤ 4 * (S + 1))
    calc 4 * ((S : ℝ) + 1) * 2 ^ h ≤ 4 * (S + 1) * ((n : ℝ) / (32 * (S + 1))) := this
      _ = n / 8 := by field_simp; ring
  have hp8 : (p : ℝ) ≤ n / 8 := by
    have := mul_le_mul_of_nonneg_right hq2 (by positivity : (0 : ℝ) ≤ p)
    linarith
  have hadv : 2 * ((S + 1) * (p * 2 ^ h + (2 ^ (h + 1) - 1))) ≤ 4 * (S + 1) * 2 ^ h * p :=
    calc 2 * ((S + 1) * (p * 2 ^ h + (2 ^ (h + 1) - 1))) ≤ 2 * ((S + 1) * (2 * (p * 2 ^ h))) := by
          have := Nat.mul_le_mul_left (S + 1) hP; omega
      _ = 4 * (S + 1) * 2 ^ h * p := by ring
  refine ⟨?_, hadv, ?_, ?_, ?_⟩
  · -- node count
    have hR : (1 : ℝ) + 4 * (S + 1) * 2 ^ h + p + 2 * (p * 2 ^ h) < n := by linarith
    have hR' : 1 + 4 * (S + 1) * 2 ^ h + p + 2 * (p * 2 ^ h) < n := by exact_mod_cast hR
    linarith
  · -- separation of the two distances by more than 3 - ε
    intro ε K hε hK
    have hK' : 2 * ((2 : ℝ) ^ h + 1) ≤ ε * K := by
      rw [div_le_iff₀ hε] at hK; linarith
    nlinarith
  · -- weights of the approximate instance
    intro ε K hε hK
    have hsq0 : (0 : ℝ) < √(n : ℝ) := by linarith
    have hεpos : (0 : ℝ) < ε := lt_of_lt_of_le (by positivity) hε
    have hinv : 1 / ε ≤ √(n : ℝ) / 8 := by
      rw [div_le_div_iff₀ hεpos (by norm_num)]
      rw [div_le_iff₀ hsq0] at hε; linarith
    have hK2 : (K : ℝ) < 2 * (√(n : ℝ) / 2 + 1) * (√(n : ℝ) / 8) + 1 := by
      have e : 2 * ((2 : ℝ) ^ h + 1) / ε = 2 * (2 ^ h + 1) * (1 / ε) := by ring
      have : 2 * ((2 : ℝ) ^ h + 1) * (1 / ε) ≤ 2 * (√(n : ℝ) / 2 + 1) * (√(n : ℝ) / 8) :=
        mul_le_mul (by linarith) hinv (by positivity) (by positivity)
      linarith
    have : ((3 * K + 2 ^ h + 2 : ℕ) : ℝ) ≤ n := by push_cast; nlinarith
    exact_mod_cast this
  · intro T hT
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have hbl : (0 : ℝ) ≤ b * ln := mul_nonneg (by positivity) (by linarith)
    have hQ : (0 : ℝ) < b * ln + b + 2 := by linarith
    rcases hT with hT | hT
    · -- T ≥ ℓ + 1 = 2 ^ h > X / 2
      have hT' : (2 : ℝ) ^ h ≤ T := by exact_mod_cast hT
      have e : (2 : ℝ) ^ (h + 1) = 2 * 2 ^ h := by ring
      have hhalf : min (√(n : ℝ) / 2) ((n : ℝ) / (32 * (S + 1))) / 2 < 2 ^ h := by linarith
      rw [← min_div_div_right (by norm_num : (0 : ℝ) ≤ 2)] at hhalf
      refine le_trans (le_of_lt (lt_of_le_of_lt ?_ hhalf)) hT'
      apply min_le_min
      · have hd : (4 : ℝ) ≤ 5 / 2 * ln * (b * ln + b + 2) := by nlinarith
        calc √(n : ℝ) / (5 / 2 * ln * (b * ln + b + 2)) ≤ √(n : ℝ) / 4 :=
            div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by norm_num) hd
          _ = √(n : ℝ) / 2 / 2 := by ring
      · apply le_of_eq; field_simp; ring
    · -- counting branch: N p ≤ (S + 1) |P| + N T h (B + 2) and 2 (S + 1) |P| ≤ N p give p ≤ 2 T h (B + 2)
      have hN0 : 0 < 4 * (S + 1) * 2 ^ h := by positivity
      have key : p ≤ 2 * T * h * (b * Nat.clog 2 n + 2) := by
        have : 4 * (S + 1) * 2 ^ h * p ≤ 4 * (S + 1) * 2 ^ h * (2 * T * h * (b * Nat.clog 2 n + 2)) := by
          have e2 : 4 * (S + 1) * 2 ^ h * (2 * T * h * (b * Nat.clog 2 n + 2)) =
              2 * (4 * (S + 1) * 2 ^ h * T * h * (b * Nat.clog 2 n + 2)) := by ring
          rw [e2]; omega
        exact Nat.le_of_mul_le_mul_left this hN0
      have keyr : (p : ℝ) ≤ 2 * T * h * (b * Nat.clog 2 n + 2) := by exact_mod_cast key
      have hBr : (b : ℝ) * Nat.clog 2 n + 2 ≤ b * ln + b + 2 := by nlinarith
      have hT0 : (0 : ℝ) ≤ T := by positivity
      have hp25 : √(n : ℝ) * 2 / 5 ≤ p := by linarith
      have s2 : 2 * (T : ℝ) * h * (b * Nat.clog 2 n + 2) ≤ T * ln * (b * ln + b + 2) := by
        have : 2 * (h : ℝ) ≤ ln := by linarith
        have hc : (0 : ℝ) ≤ b * Nat.clog 2 n + 2 := by positivity
        calc 2 * (T : ℝ) * h * (b * Nat.clog 2 n + 2) = T * (2 * h) * (b * Nat.clog 2 n + 2) := by ring
          _ ≤ T * ln * (b * ln + b + 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left this hT0) hBr hc (mul_nonneg hT0 (by linarith))
      have s4 : √(n : ℝ) * 2 / 5 ≤ T * (ln * (b * ln + b + 2)) := by
        have e : (T : ℝ) * ln * (b * ln + b + 2) = T * (ln * (b * ln + b + 2)) := by ring
        linarith only [hp25, keyr, s2, e]
      have hD : (0 : ℝ) < ln * (b * ln + b + 2) := by positivity
      refine le_trans (min_le_left _ _) ?_
      rw [div_le_iff₀ (by positivity)]
      have e : (T : ℝ) * (5 / 2 * ln * (b * ln + b + 2)) = 5 / 2 * (T * (ln * (b * ln + b + 2))) := by ring
      rw [e]; linarith only [s4]

/-- The hypotheses of `param_choice_bit` hold for `n = 2 ^ 40`, `b = 1`, `S = 0`, `h = 19`, `p = 2 ^ 19`, and the
bound it gives exceeds 2, so the conclusion is not met by every `T`. -/
theorem param_choice_bit_nonvacuous :
    let n : ℕ := 2 ^ 40; let b : ℕ := 1; let S : ℕ := 0; let h : ℕ := 19; let p : ℕ := 2 ^ 19
    256 ≤ n ∧ 1 ≤ b ∧ 64 * (S + 1) ≤ n ∧
    (2 : ℝ) ^ h ≤ min (√(n : ℝ) / 2) ((n : ℝ) / (32 * (S + 1))) ∧
    min (√(n : ℝ) / 2) ((n : ℝ) / (32 * (S + 1))) < 2 ^ (h + 1) ∧
    p = n / (4 * 2 ^ h) ∧
    2 < min (√(n : ℝ) / (5 / 2 * logb 2 n * (b * logb 2 n + b + 2))) ((n : ℝ) / (64 * (S + 1))) := by
  intro n b S h p
  have hsq : √((n : ℕ) : ℝ) = 2 ^ 20 := by
    show √(((2 ^ 40 : ℕ) : ℝ)) = 2 ^ 20
    rw [show ((2 ^ 40 : ℕ) : ℝ) = (2 ^ 20) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlb : logb 2 ((n : ℕ) : ℝ) = 40 := by
    show logb 2 (((2 ^ 40 : ℕ) : ℝ)) = 40
    rw [show ((2 ^ 40 : ℕ) : ℝ) = 2 ^ (40 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  simp only [hsq, hlb]
  norm_num

end BdspSpace
