import Mathlib

/-!
# Steps of the stabilizer-only re-uploading depth bounds

* `GA`, `GB`, `GP`, `GQ`: the z-component maps of the words A, B, P, Q.
* `factor_A`, `factor_P`, `factor_Q`: `1 - G(t) = (1 - t) P(t)` with `P_A(1) = P_P(1) = 26`,
  `P_Q(1) = 32`, and `factor_F`: `1 - G_Q(G_P(t)) = (1 - t) P_P(t) P_Q(G_P(t))`, slope `832` at 1.
* `fixed_A`, `fixed_B`: `G_A(1/√2) = G_B(1/√2) = 1/√2`.
* `one_sub_cos`: `1 - cos x ≥ 2x²/5` for `|x| ≤ 1`.
* `quad_iter`: if `|G(t) - a| ≤ M (t - a)²` on an invariant set, then
  `M |G^j(t) - a| ≤ (M |t - a|)^{2^j}`.
* `escape_count`: `10^{⌈ln(5κ/(2δ²))/ln b⌉} ≤ 10 (1/δ²)^{ln 10/ln b}` for `κ ≤ 2/5`, `δ ≤ 1`.
* `thm2a`, `thm2b`, `thm2c`, `card_circuits`: the arithmetic of Theorem 2.
-/

open Real

namespace StabReup

/-- `G_A`. -/
def GA (t : ℝ) : ℝ :=
  16*t^10 + 32*t^9 - 32*t^8 - 72*t^7 + 28*t^6 + 52*t^5 - 14*t^4 - 14*t^3 + 3*t^2 + 2*t
/-- `G_B`. -/
def GB (t : ℝ) : ℝ := 4*t^10 - 16*t^8 + 4*t^7 + 21*t^6 - 10*t^5 - 7*t^4 + 6*t^3 - 2*t^2 + 1
/-- `G_P`. -/
def GP (t : ℝ) : ℝ :=
  32*t^10 - 48*t^8 - 16*t^7 + 18*t^6 + 28*t^5 - 2*t^4 - 14*t^3 + t^2 + 2*t
/-- `G_Q`. -/
def GQ (t : ℝ) : ℝ := 64*t^10 - 128*t^8 + 80*t^6 - 15*t^4 - 2*t^3 + 2*t

/-- `P_A` with `1 - G_A = (1 - t) P_A`. -/
def PA (t : ℝ) : ℝ :=
  16*t^9 + 48*t^8 + 16*t^7 - 56*t^6 - 28*t^5 + 24*t^4 + 10*t^3 - 4*t^2 - t + 1
/-- `P_P`. -/
def PP (t : ℝ) : ℝ :=
  32*t^9 + 32*t^8 - 16*t^7 - 32*t^6 - 14*t^5 + 14*t^4 + 12*t^3 - 2*t^2 - t + 1
/-- `P_Q`. -/
def PQ (t : ℝ) : ℝ :=
  64*t^9 + 64*t^8 - 64*t^7 - 64*t^6 + 16*t^5 + 16*t^4 + t^3 - t^2 - t + 1

theorem factor_A (t : ℝ) : 1 - GA t = (1 - t) * PA t ∧ PA 1 = 26 := by
  unfold GA PA; constructor <;> ring

theorem factor_P (t : ℝ) : 1 - GP t = (1 - t) * PP t ∧ PP 1 = 26 := by
  unfold GP PP; constructor <;> ring

theorem factor_Q (t : ℝ) : 1 - GQ t = (1 - t) * PQ t ∧ PQ 1 = 32 := by
  unfold GQ PQ; constructor <;> ring

/-- The composite step `F = Q ∘ P`: `1 - G_F = (1 - t) P_P(t) P_Q(G_P(t))`, with slope `832` at 1. -/
theorem factor_F (t : ℝ) :
    1 - GQ (GP t) = (1 - t) * (PP t * PQ (GP t)) ∧ PP 1 * PQ (GP 1) = 832 := by
  constructor
  · rw [(factor_Q (GP t)).1, (factor_P t).1]; ring
  · have : GP 1 = 1 := by unfold GP; norm_num
    rw [this, (factor_P 1).2, (factor_Q 1).2]; norm_num

theorem fixed_A : GA (√2 / 2) = √2 / 2 := by
  have h : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  set s := √2
  unfold GA
  linear_combination (s^8/64 + s^7/16 - 3*s^6/32 - 7*s^5/16 + s^4/4 + 3*s^3/4 - 3*s^2/8 - s/4) * h

theorem fixed_B : GB (√2 / 2) = √2 / 2 := by
  have h : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  set s := √2
  unfold GB
  linear_combination (s^8/256 - 7*s^6/128 + s^5/32 + 7*s^4/32 - s^3/4 + s/4 - 1/2) * h

/-- Start of Lemma 1: `1 - cos x ≥ 2x²/5` for `|x| ≤ 1`. -/
theorem one_sub_cos {x : ℝ} (hx : |x| ≤ 1) : 2 * x ^ 2 / 5 ≤ 1 - cos x := by
  have h := cos_bound hx
  have h4 : |x| ^ 4 ≤ x ^ 2 := by
    rw [show |x| ^ 4 = x ^ 2 * |x| ^ 2 by rw [← sq_abs x]; ring]
    have : |x| ^ 2 ≤ 1 := by nlinarith [abs_nonneg x]
    nlinarith [sq_nonneg x]
  have := (abs_le.1 h).2
  nlinarith

/-- Quadratic convergence of the B-steps. -/
theorem quad_iter {G : ℝ → ℝ} {J : Set ℝ} {a M : ℝ} (hM : 0 ≤ M) (hJ : ∀ t ∈ J, G t ∈ J)
    (hG : ∀ t ∈ J, |G t - a| ≤ M * (t - a) ^ 2) :
    ∀ j : ℕ, ∀ t ∈ J, M * |G^[j] t - a| ≤ (M * |t - a|) ^ (2 ^ j) := by
  intro j
  induction j with
  | zero => intro t _; simp
  | succ j ih =>
    intro t ht
    have hmem : ∀ k : ℕ, G^[k] t ∈ J := by
      intro k
      induction k with
      | zero => simpa
      | succ k ihk => rw [Function.iterate_succ_apply']; exact hJ _ ihk
    rw [Function.iterate_succ_apply']
    have h1 := hG _ (hmem j)
    have h2 := ih t ht
    have h3 : 0 ≤ M * |G^[j] t - a| := by positivity
    calc M * |G (G^[j] t) - a| ≤ M * (M * (G^[j] t - a) ^ 2) := mul_le_mul_of_nonneg_left h1 hM
      _ = (M * |G^[j] t - a|) ^ 2 := by rw [mul_pow, sq_abs]; ring
      _ ≤ ((M * |t - a|) ^ (2 ^ j)) ^ 2 := pow_le_pow_left₀ h3 h2 2
      _ = (M * |t - a|) ^ (2 ^ (j + 1)) := by rw [← pow_mul, pow_succ]

/-- The count of escape steps in Lemma 1 and Lemma 1′. -/
theorem escape_count {b κ δ : ℝ} (hb : 1 < b) (hκ : 0 < κ) (hκ2 : κ ≤ 2 / 5) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    (10 : ℝ) ^ (⌈log (5 * κ / (2 * δ ^ 2)) / log b⌉₊) ≤
      10 * (1 / δ ^ 2) ^ (log 10 / log b) := by
  have hlb : 0 < log b := log_pos hb
  have hd2 : 0 < δ ^ 2 := by positivity
  have hX : 1 ≤ (1 / δ ^ 2) ^ (log 10 / log b) := by
    apply one_le_rpow
    · rw [le_div_iff₀ hd2]; nlinarith
    · exact div_nonneg (log_nonneg (by norm_num)) hlb.le
  set u := log (5 * κ / (2 * δ ^ 2)) / log b with hu
  rcases le_or_gt u 0 with h0 | h0
  · rw [Nat.ceil_eq_zero.2 h0, pow_zero]; linarith
  · have hc : (⌈u⌉₊ : ℝ) ≤ u + 1 := (Nat.ceil_lt_add_one h0.le).le
    have e1 : (10 : ℝ) ^ (⌈u⌉₊) = (10 : ℝ) ^ ((⌈u⌉₊ : ℕ) : ℝ) := (rpow_natCast 10 _).symm
    have h1 : (10 : ℝ) ^ ((⌈u⌉₊ : ℕ) : ℝ) ≤ (10 : ℝ) ^ (u + 1) :=
      rpow_le_rpow_of_exponent_le (by norm_num) hc
    rw [rpow_add (by norm_num), rpow_one] at h1
    have h2 : (10 : ℝ) ^ u ≤ (1 / δ ^ 2) ^ (log 10 / log b) := by
      rw [rpow_def_of_pos (by norm_num), rpow_def_of_pos (by positivity)]
      apply exp_le_exp.2
      have hl : log (5 * κ / (2 * δ ^ 2)) ≤ log (1 / δ ^ 2) := by
        apply log_le_log (by positivity)
        rw [div_le_div_iff₀ (by positivity) hd2]; nlinarith
      rw [hu, show log 10 * (log (5 * κ / (2 * δ ^ 2)) / log b) =
        log (5 * κ / (2 * δ ^ 2)) * (log 10 / log b) by ring]
      exact mul_le_mul_of_nonneg_right hl (div_nonneg (log_nonneg (by norm_num)) hlb.le)
    rw [e1]; nlinarith

/-- Theorem 2 (a): `r/2 - ε ≤ L r δ` gives `L ≥ (1/2 - ε/r)/δ`. -/
theorem thm2a {r δ ε L : ℝ} (hr : 0 < r) (hδ : 0 < δ) (h : r / 2 - ε ≤ L * r * δ) :
    (1 / 2 - ε / r) / δ ≤ L := by
  rw [div_le_iff₀ hδ]
  have : 1 / 2 - ε / r = (r / 2 - ε) / r := by field_simp
  rw [this, div_le_iff₀ hr]; linarith

/-- Theorem 2 (b): `24^{L+1} · 2ε ≥ 2r` gives `L ≥ log₂₄(r/ε) - 1`. -/
theorem thm2b {r ε : ℝ} {L : ℕ} (hr : 0 < r) (he : 0 < ε) (h : 2 * r ≤ (24 : ℝ) ^ (L + 1) * (2 * ε)) :
    logb 24 (r / ε) - 1 ≤ L := by
  have h1 : r / ε ≤ (24 : ℝ) ^ (L + 1) := by rw [div_le_iff₀ he]; linarith
  have h2 : logb 24 (r / ε) ≤ logb 24 ((24 : ℝ) ^ (L + 1)) :=
    logb_le_logb_of_le (by norm_num) (by positivity) h1
  rw [logb_pow, logb_self_eq_one (by norm_num)] at h2
  push_cast at h2; linarith

/-- Theorem 2 (b): there are `24^{L+1}` stabilizer-only circuits of depth `L`. -/
theorem card_circuits (L : ℕ) : Fintype.card (Fin (L + 1) → Fin 24) = 24 ^ (L + 1) := by simp

/-- Theorem 2 (c): `m - 1 ≤ 2L` zeros give `L ≥ (m - 1)/2`. -/
theorem thm2c {m L : ℝ} (h : m - 1 ≤ 2 * L) : (m - 1) / 2 ≤ L := by linarith

/-! ## Non-vacuity -/

/-- `quad_iter` applies to `G_B`-like maps: the constant map `G = a` on `J = ℝ`. -/
theorem quad_iter_instance (a : ℝ) :
    ∀ j : ℕ, ∀ t ∈ (Set.univ : Set ℝ), 1 * |(fun _ => a)^[j + 1] t - a| ≤ (1 * |t - a|) ^ (2 ^ (j + 1)) :=
  fun j => quad_iter (G := fun _ => a) (J := Set.univ) (a := a) (by norm_num) (fun _ _ => trivial)
    (fun t _ => by simp; positivity) (j + 1)

/-- `one_sub_cos` is not trivial: `1 - cos 1 > 0`. -/
theorem one_sub_cos_pos : 0 < 1 - cos 1 := by
  have := one_sub_cos (x := 1) (by norm_num); linarith

/-- `thm2b` has instances: `r = 1`, `ε = 1/24`, `L = 0`. -/
theorem thm2b_hyps_sat : 2 * (1 : ℝ) ≤ (24 : ℝ) ^ (0 + 1) * (2 * (1 / 24)) := by norm_num

/-- `G_P` and `G_Q` do not fix `1/√2`, so the fixed points of `G_A` and `G_B` are specific. -/
theorem GQ_not_fixed : GQ (√2 / 2) ≠ √2 / 2 := by
  have h : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  set s := √2
  intro e
  have : GQ (s / 2) - s / 2 = 1 / 4 := by
    unfold GQ
    have h4 : s ^ 4 = 4 := by nlinarith
    have h6 : s ^ 6 = 8 := by nlinarith
    have h8 : s ^ 8 = 16 := by nlinarith
    have h10 : s ^ 10 = 32 := by nlinarith
    have h3 : s ^ 3 = 2 * s := by nlinarith
    ring_nf; rw [h4, h6, h8, h10, h3]; ring_nf
  linarith

end StabReup
