import Mathlib

/-!
# The parameter choice of Theorem 1

With `λ = ⌊log₂ n⌋`, `L = λ - 2`, `X = min (√n / 2) (n L / (32 (S + 1)))`, `2 ^ h` the largest power of two at most
`X` (so `ℓ + 1 = 2 ^ h`), `p = ⌊n / (4 · 2 ^ h)⌋`, `N` the least integer with `N L ≥ 4 (S + 1) 2 ^ h` and
`B = b ⌈log₂ n⌉`, the instance `G(M)` has at most `n` nodes (`1 + N + p + |P|` with
`|P| = p 2 ^ h + 2 ^ (h + 1) - 1`), its weights are at most `n` (`H = 2 · 2 ^ L + 2 ^ h + 1`), and
inequality (★) or `T ≥ ℓ + 1` gives the bound of Theorem 1. For the instance of Theorem 4, in which a chain of `N`
further nodes starts at `s`, at most `n / 16` pendant nodes pad the batches, and
`H = (N + 1)(2 ^ L + N) + 2 · 2 ^ L + 2 ^ h + 3`, the node count is at most `n` and the weights are at most `n ^ 2`.

* `log_facts`: `⌊log₂ n⌋` and `⌈log₂ n⌉` against `logb 2 n`.
* `param_choice`: the statements above, for both instances.
* `param_choice_nonvacuous`: all hypotheses hold for `n = 2 ^ 16`, `S = 0`, `b = 1`, and the bound exceeds 2.
-/

namespace BdspSpace

open Real

theorem log_facts (n : ℕ) (hn : 256 ≤ n) :
    8 ≤ Nat.log 2 n ∧ ((Nat.log 2 n : ℕ) : ℝ) ≤ logb 2 n ∧ logb 2 n < (Nat.log 2 n : ℝ) + 1 ∧
    ((Nat.clog 2 n : ℕ) : ℝ) ≤ logb 2 n + 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hlo : ((Nat.log 2 n : ℕ) : ℝ) ≤ logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hn0, Real.rpow_natCast]; exact_mod_cast h1
  have hhi : logb 2 n < (Nat.log 2 n : ℝ) + 1 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hn0,
      show ((Nat.log 2 n : ℝ) + 1) = ((Nat.log 2 n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact_mod_cast h2
  refine ⟨Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega), hlo, hhi, ?_⟩
  have : Nat.clog 2 n ≤ Nat.log 2 n + 1 := Nat.clog_le_of_le_pow h2.le
  have : ((Nat.clog 2 n : ℕ) : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast this
  linarith

set_option maxHeartbeats 800000 in
theorem param_choice (n b S h p N : ℕ) (hn : 256 ≤ n) (hb : 1 ≤ b)
    (hS : 64 * (S + 1) ≤ n * (Nat.log 2 n - 2))
    (hh1 : (2 : ℝ) ^ h ≤ min (√(n : ℝ) / 2) ((n : ℝ) * ((Nat.log 2 n - 2 : ℕ) : ℝ) / (32 * (S + 1))))
    (hh2 : min (√(n : ℝ) / 2) ((n : ℝ) * ((Nat.log 2 n - 2 : ℕ) : ℝ) / (32 * (S + 1))) < 2 ^ (h + 1))
    (hp : p = n / (4 * 2 ^ h))
    (hN1 : 4 * (S + 1) * 2 ^ h ≤ N * (Nat.log 2 n - 2))
    (hN2 : N * (Nat.log 2 n - 2) < 4 * (S + 1) * 2 ^ h + (Nat.log 2 n - 2)) :
    (1 + N + p + (p * 2 ^ h + (2 ^ (h + 1) - 1)) ≤ n ∧
      1 + 2 * N + p + (p * 2 ^ h + (2 ^ (h + 1) - 1)) + n / 16 ≤ n) ∧
    (2 * 2 ^ (Nat.log 2 n - 2) + 2 ^ h + 1 ≤ n ∧
      (N + 1) * (2 ^ (Nat.log 2 n - 2) + N) + 2 * 2 ^ (Nat.log 2 n - 2) + 2 ^ h + 3 ≤ n ^ 2) ∧
    ∀ T : ℕ, (2 ^ h ≤ T ∨ N * p * (Nat.log 2 n - 2) ≤
        (S + 1) * (p * 2 ^ h + (2 ^ (h + 1) - 1)) + N * T * h * (b * Nat.clog 2 n + 2)) →
      min (√(n : ℝ) / (5 * (b * logb 2 n + b + 2))) ((n : ℝ) * (logb 2 n - 3) / (64 * (S + 1))) ≤ T := by
  obtain ⟨hl8, hl1, hl2, hcl⟩ := log_facts n hn
  set lam := Nat.log 2 n with hlam
  set ln := logb 2 n with hln
  set L := lam - 2 with hL
  have hLr : (L : ℝ) = lam - 2 := by rw [hL, Nat.cast_sub (by omega)]; norm_num
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsq : (16 : ℝ) ≤ √(n : ℝ) := by
    rw [show (16 : ℝ) = √256 by rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hsqsq : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn0.le
  have hS1 : (0 : ℝ) < S + 1 := by positivity
  have hln8 : (8 : ℝ) ≤ ln := le_trans (by exact_mod_cast hl8) hl1
  have hlam8 : (8 : ℝ) ≤ lam := by exact_mod_cast hl8
  have hL6 : (6 : ℝ) ≤ L := by rw [hLr]; linarith
  have hLln : ln - 3 ≤ (L : ℝ) := by rw [hLr]; linarith
  have h2a : (2 : ℝ) ^ h ≤ √(n : ℝ) / 2 := le_trans hh1 (min_le_left _ _)
  have h2b : (2 : ℝ) ^ h ≤ (n : ℝ) * L / (32 * (S + 1)) := le_trans hh1 (min_le_right _ _)
  have hq0 : (0 : ℝ) < 2 ^ h := by positivity
  -- h ≥ 1
  have hX2 : (2 : ℝ) ≤ min (√(n : ℝ) / 2) ((n : ℝ) * L / (32 * (S + 1))) := by
    apply le_min (by linarith)
    rw [le_div_iff₀ (by positivity)]
    have : ((64 * (S + 1) : ℕ) : ℝ) ≤ ((n * L : ℕ) : ℝ) := by exact_mod_cast hS
    push_cast at this; linarith
  have hh : 1 ≤ h := by
    by_contra h0; push Not at h0
    have : h = 0 := by omega
    have e : (2 : ℝ) ^ (h + 1) = 2 := by rw [this]; norm_num
    linarith [hh2, hX2]
  -- 2 h + 2 ≤ log n
  have h2h : 2 * (h : ℝ) + 2 ≤ ln := by
    have e : (2 : ℝ) ^ (2 * h + 2) ≤ n := by
      have : (2 : ℝ) ^ (h + 1) ≤ √(n : ℝ) := by rw [pow_succ]; linarith
      calc (2 : ℝ) ^ (2 * h + 2) = 2 ^ (h + 1) * 2 ^ (h + 1) := by ring
        _ ≤ √(n : ℝ) * √(n : ℝ) := mul_le_mul this this (by positivity) (by positivity)
        _ = n := hsqsq
    rw [hln, Real.le_logb_iff_rpow_le (by norm_num) hn0]
    rw [show 2 * (h : ℝ) + 2 = ((2 * h + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]; exact e
  -- p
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
  have hNr : (N : ℝ) * L < 4 * (S + 1) * 2 ^ h + L := by exact_mod_cast hN2
  have hq : 4 * ((S : ℝ) + 1) * 2 ^ h ≤ n * L / 8 := by
    have := mul_le_mul_of_nonneg_left h2b (by positivity : (0 : ℝ) ≤ 4 * (S + 1))
    calc 4 * ((S : ℝ) + 1) * 2 ^ h ≤ 4 * (S + 1) * ((n : ℝ) * L / (32 * (S + 1))) := this
      _ = n * L / 8 := by field_simp; ring
  have hN8 : (N : ℝ) < n / 8 + 1 := by
    have : (N : ℝ) * L < (n / 8 + 1) * L := by linarith
    exact lt_of_mul_lt_mul_right this (by linarith)
  have hp8 : (p : ℝ) ≤ n / 8 := by
    have := mul_le_mul_of_nonneg_right hq2 (by positivity : (0 : ℝ) ≤ p)
    linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · -- node count
    have hR : (1 : ℝ) + N + p + 2 * (p * 2 ^ h) < n := by linarith
    have hR' : 1 + N + p + 2 * (p * 2 ^ h) < n := by exact_mod_cast hR
    linarith
  · -- node count of the instance of Theorem 4 (chain of N nodes beside s, at most n / 16 pads)
    have h16 : ((n / 16 : ℕ) : ℝ) ≤ n / 16 := Nat.cast_div_le
    have hR : (1 : ℝ) + 2 * N + p + 2 * (p * 2 ^ h) + ((n / 16 : ℕ) : ℝ) ≤ n := by linarith
    have hR' : 1 + 2 * N + p + 2 * (p * 2 ^ h) + n / 16 ≤ n := by exact_mod_cast hR
    linarith
  · -- weights
    have e0 : (2 : ℝ) ^ lam = 2 ^ L * 4 := by
      rw [show lam = L + 2 by omega, pow_add]; norm_num
    have e1 : (2 : ℝ) ^ lam ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
    have : ((2 * 2 ^ L + 2 ^ h + 1 : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  · -- weights of the instance of Theorem 4, H = (N + 1)(W + N) + 2 W + l + 4 ≤ n ^ 2
    have e0 : (2 : ℝ) ^ lam = 2 ^ L * 4 := by
      rw [show lam = L + 2 by omega, pow_add]; norm_num
    have e1 : (2 : ℝ) ^ lam ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
    have hW : (2 : ℝ) ^ L ≤ n / 4 := by linarith
    have hA : (N : ℝ) + 1 ≤ n / 4 := by linarith
    have hB : (2 : ℝ) ^ L + N ≤ n / 2 := by linarith
    have hAB : ((N : ℝ) + 1) * (2 ^ L + N) ≤ n / 4 * (n / 2) :=
      mul_le_mul hA hB (by positivity) (by positivity)
    have : (((N + 1) * (2 ^ L + N) + 2 * 2 ^ L + 2 ^ h + 3 : ℕ) : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast this
  · intro T hT
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have hbl : (0 : ℝ) ≤ b * ln := mul_nonneg (by positivity) (by linarith)
    have hQ : (0 : ℝ) < b * ln + b + 2 := by linarith
    rcases hT with hT | hT
    · -- T ≥ ℓ + 1 = 2 ^ h > X / 2
      have hT' : (2 : ℝ) ^ h ≤ T := by exact_mod_cast hT
      have e : (2 : ℝ) ^ (h + 1) = 2 * 2 ^ h := by ring
      have hhalf : min (√(n : ℝ) / 2) ((n : ℝ) * L / (32 * (S + 1))) / 2 < 2 ^ h := by linarith
      rw [← min_div_div_right (by norm_num : (0 : ℝ) ≤ 2)] at hhalf
      refine le_trans (le_of_lt (lt_of_le_of_lt ?_ hhalf)) hT'
      apply min_le_min
      · calc √(n : ℝ) / (5 * (b * ln + b + 2)) ≤ √(n : ℝ) / 4 :=
            div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by norm_num) (by linarith)
          _ = √(n : ℝ) / 2 / 2 := by ring
      · calc (n : ℝ) * (ln - 3) / (64 * (S + 1)) ≤ n * L / (64 * (S + 1)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLln hn0.le) (by positivity)
          _ = n * L / (32 * (S + 1)) / 2 := by field_simp; ring
    · -- counting branch
      have hN0 : 0 < N := by
        rcases Nat.eq_zero_or_pos N with h0 | h0
        · rw [h0] at hN1; simp at hN1
        · exact h0
      have key : p * L ≤ 2 * T * h * (b * Nat.clog 2 n + 2) := by
        have a0 := Nat.mul_le_mul_left (S + 1) hP
        have a2 := Nat.mul_le_mul_right p hN1
        have a1 : 2 * ((S + 1) * (p * 2 ^ h + (2 ^ (h + 1) - 1))) ≤ N * p * L := by
          calc 2 * ((S + 1) * (p * 2 ^ h + (2 ^ (h + 1) - 1))) ≤ 2 * ((S + 1) * (2 * (p * 2 ^ h))) := by omega
            _ = 4 * (S + 1) * 2 ^ h * p := by ring
            _ ≤ N * L * p := a2
            _ = N * p * L := by ring
        have : N * (p * L) ≤ N * (2 * T * h * (b * Nat.clog 2 n + 2)) := by
          have e1 : N * (p * L) = N * p * L := by ring
          have e2 : N * (2 * T * h * (b * Nat.clog 2 n + 2)) = 2 * (N * T * h * (b * Nat.clog 2 n + 2)) := by ring
          rw [e1, e2]; omega
        exact Nat.le_of_mul_le_mul_left this hN0
      have keyr : (p : ℝ) * L ≤ 2 * T * h * (b * Nat.clog 2 n + 2) := by exact_mod_cast key
      have hBr : (b : ℝ) * Nat.clog 2 n + 2 ≤ b * ln + b + 2 := by nlinarith
      have hT0 : (0 : ℝ) ≤ T := by positivity
      have hp25 : √(n : ℝ) * 2 / 5 ≤ p := by linarith
      have s1 : √(n : ℝ) * 2 / 5 * (ln - 3) ≤ p * L :=
        mul_le_mul hp25 hLln (by linarith) (by positivity)
      have s2 : 2 * (T : ℝ) * h * (b * Nat.clog 2 n + 2) ≤ T * (ln - 2) * (b * ln + b + 2) := by
        have : 2 * (h : ℝ) ≤ ln - 2 := by linarith
        have hc : (0 : ℝ) ≤ b * Nat.clog 2 n + 2 := by positivity
        calc 2 * (T : ℝ) * h * (b * Nat.clog 2 n + 2) = T * (2 * h) * (b * Nat.clog 2 n + 2) := by ring
          _ ≤ T * (ln - 2) * (b * ln + b + 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left this hT0) hBr hc (mul_nonneg hT0 (by linarith))
      have s3 : √(n : ℝ) / 5 * (ln - 2) ≤ T * (b * ln + b + 2) * (ln - 2) := by
        have h4 := mul_le_mul_of_nonneg_left (show ln - 2 ≤ 2 * (ln - 3) by linarith only [hln8]) (Real.sqrt_nonneg (n : ℝ))
        have : √(n : ℝ) / 5 * (ln - 2) ≤ √(n : ℝ) * 2 / 5 * (ln - 3) := by linarith only [h4]
        have e : (T : ℝ) * (ln - 2) * (b * ln + b + 2) = T * (b * ln + b + 2) * (ln - 2) := by ring
        linarith only [this, s1, keyr, s2, e]
      have s4 : √(n : ℝ) / 5 ≤ T * (b * ln + b + 2) := le_of_mul_le_mul_right s3 (by linarith only [hln8])
      refine le_trans (min_le_left _ _) ?_
      rw [div_le_iff₀ (by positivity)]; linarith only [s4]

/-- The hypotheses of `param_choice` hold for `n = 2 ^ 16`, `b = 1`, `S = 0`, `h = 7`, `p = 128`, `N = 37`, and the
bound it gives exceeds 2, so the conclusion is not met by every `T`. -/
theorem param_choice_nonvacuous :
    let n := 65536; let b := 1; let S := 0; let h := 7; let p := 128; let N := 37
    256 ≤ n ∧ 1 ≤ b ∧ 64 * (S + 1) ≤ n * (Nat.log 2 n - 2) ∧
    (2 : ℝ) ^ h ≤ min (√(n : ℝ) / 2) ((n : ℝ) * ((Nat.log 2 n - 2 : ℕ) : ℝ) / (32 * (S + 1))) ∧
    min (√(n : ℝ) / 2) ((n : ℝ) * ((Nat.log 2 n - 2 : ℕ) : ℝ) / (32 * (S + 1))) < 2 ^ (h + 1) ∧
    p = n / (4 * 2 ^ h) ∧ 4 * (S + 1) * 2 ^ h ≤ N * (Nat.log 2 n - 2) ∧
    N * (Nat.log 2 n - 2) < 4 * (S + 1) * 2 ^ h + (Nat.log 2 n - 2) ∧
    2 < min (√(n : ℝ) / (5 * (b * logb 2 n + b + 2))) ((n : ℝ) * (logb 2 n - 3) / (64 * (S + 1))) := by
  intro n b S h p N
  have hlog : Nat.log 2 n = 16 := by
    show Nat.log 2 65536 = 16
    rw [show (65536 : ℕ) = 2 ^ 16 by norm_num, Nat.log_pow (by norm_num)]
  have hsq : √((n : ℕ) : ℝ) = 256 := by
    show √((65536 : ℕ) : ℝ) = 256
    rw [show ((65536 : ℕ) : ℝ) = 256 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlb : logb 2 ((n : ℕ) : ℝ) = 16 := by
    show logb 2 ((65536 : ℕ) : ℝ) = 16
    rw [show ((65536 : ℕ) : ℝ) = 2 ^ (16 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  simp only [hlog, hsq, hlb]
  norm_num

end BdspSpace
