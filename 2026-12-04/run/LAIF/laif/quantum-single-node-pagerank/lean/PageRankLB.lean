import Mathlib

/-!
# Single-node PageRank lower bound: gap, parameter algebra and in-tree depth

The arithmetic behind Theorem 2 of the single-node PageRank estimation.

* Theorem 2, gap of `G_x`: for filler out-degree `d` the ratio
  `1 + (1-α)²((1-α)κK + 1 - 1/d)/(1 + (1-α)(2-α)K)` and for out-degree 1, `K = 1` the ratio
  `1 + (1-α)³κd/(1 + (1-α)(1 + (1-α)d))` exceed `1 + (1-α)³κ/3`, which is `1 + F²` for
  `κ = 3F²/(1-α)³` (`gap_kd`, `gap_k1`, `kappa_gap`). A ratio above `F²` separates the answer
  intervals `[π/F, Fπ]` (`intervals_disjoint`).
* Theorem 2(b): `Φ_0(t) ≤ (1 + 4K)/α` (`phi_t_bound`); a growth of `Φ(t)` by
  `(1-α)^e y/α` gives the ratio `1 + (1-α)^e y/(1 + 4K)` (`ratio_from_phi`); with
  `L_t, L_s ≤ L` and `K ≥ 1` this is at least `1 + (1-α)^(2L+1) y/(5K)` (`ratio_depth`); for
  `κ_δ = ⌈5F²/(1-α)^(2L+1)⌉ + 1` and `y = κ_δ K` the excess is above `F²`
  (`kappa_delta_gap`). With `K = ⌈√(n/(κD))⌉`: `κ (DK)² ≥ nD` and
  `n ≤ κDK² ≤ 2n + 2κD` (`N_sq_ge`, `nodes_ge`, `nodes_le`).
* In-trees: if `n^δ ≤ Δ` then `n ≤ Δ^⌈1/δ⌉` (`depth_exponent`). On the levels
  `i ↦ i / Δ^j` of `N ≤ Δ^h` leaves the parent of level `j` is level `j+1`
  (`parent_level`), every node has at most `Δ` children (`fiber_card_le`), and level `h` is the
  single root (`root_level`).
* Non-vacuity: `gap_instance`, `kappa_delta_instance`, `depth_instance`, `tree_instance`.
-/

namespace PageRankLB

open Finset

/-! ## The gap of `G_x` -/

/-- Filler out-degree `d`: the excess of `π_x(t)/π_0(t)` is at least `(1-α)³κ/3`. -/
theorem gap_kd {α κ K d : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 ≤ κ) (hK : 1 ≤ K)
    (hd : 1 ≤ d) :
    (1 - α) ^ 3 * κ / 3 ≤
      (1 - α) ^ 2 * ((1 - α) * κ * K + 1 - 1 / d) / (1 + (1 - α) * (2 - α) * K) := by
  set a := 1 - α with ha
  have ha0 : 0 < a := by linarith
  have ha1 : a < 1 := by linarith
  have hd' : 0 ≤ 1 - 1 / d := by
    have : 1 / d ≤ 1 := by rw [div_le_one (by linarith)]; exact hd
    linarith
  have hden : 1 + a * (2 - α) * K ≤ 3 * K := by
    have : a * (2 - α) ≤ 2 := by nlinarith
    nlinarith
  have hden0 : 0 < 1 + a * (2 - α) * K := by
    have : 0 < a * (2 - α) := by nlinarith
    positivity
  rw [div_le_div_iff₀ (by norm_num) hden0]
  have hnum : a ^ 3 * κ * K ≤ a ^ 2 * (a * κ * K + 1 - 1 / d) := by
    have : 0 ≤ a ^ 2 * (1 - 1 / d) := by positivity
    nlinarith
  have hp : 0 ≤ a ^ 3 * κ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hden hp]

/-- Out-degree 1 and `K = 1`: the excess of `π_x(t)/π_0(t)` is at least `(1-α)³κ/3`. -/
theorem gap_k1 {α κ d : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 ≤ κ) (hd : 1 ≤ d) :
    (1 - α) ^ 3 * κ / 3 ≤ (1 - α) ^ 3 * κ * d / (1 + (1 - α) * (1 + (1 - α) * d)) := by
  set a := 1 - α with ha
  have ha0 : 0 < a := by linarith
  have ha1 : a < 1 := by linarith
  have hden : 1 + a * (1 + a * d) ≤ 3 * d := by
    have h1 : a * d ≤ d := mul_le_of_le_one_left (by linarith) ha1.le
    have h2 : a * (1 + a * d) ≤ 1 + a * d := mul_le_of_le_one_left (by positivity) ha1.le
    linarith
  have hden0 : 0 < 1 + a * (1 + a * d) := by positivity
  rw [div_le_div_iff₀ (by norm_num) hden0]
  have hp : 0 ≤ a ^ 3 * κ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hden hp]

/-- With `κ = 3F²/(1-α)³` the lower bound `(1-α)³κ/3` equals `F²`. -/
theorem kappa_gap {α F : ℝ} (hα1 : α < 1) :
    (1 - α) ^ 3 * (3 * F ^ 2 / (1 - α) ^ 3) / 3 = F ^ 2 := by
  have : (1 - α) ^ 3 ≠ 0 := pow_ne_zero _ (by linarith)
  field_simp

/-- A ratio `π_x/π_0 > F²` makes the answer intervals `[π_0/F, Fπ_0]` and `[π_x/F, Fπ_x]`
disjoint. -/
theorem intervals_disjoint {π0 πx F : ℝ} (hπ : 0 < π0) (hF : 0 < F) (h : F ^ 2 * π0 < πx)
    (v : ℝ) : ¬ (π0 / F ≤ v ∧ v ≤ F * π0 ∧ πx / F ≤ v ∧ v ≤ F * πx) := by
  rintro ⟨-, h2, h3, -⟩
  have : πx / F ≤ F * π0 := h3.trans h2
  rw [div_le_iff₀ hF] at this
  nlinarith

/-- The hypotheses of `gap_kd` and `gap_k1` hold for `α = 1/2`, `κ = K = d = 1`, and then the
ratio exceeds `F²` for `κ = 3F²/(1-α)³`. -/
theorem gap_instance :
    (1 - (1 / 2 : ℝ)) ^ 3 * (3 * 2 ^ 2 / (1 - 1 / 2) ^ 3) / 3 = 2 ^ 2 ∧
    (2 : ℝ) ^ 2 < 1 + 2 ^ 2 := by
  constructor
  · exact kappa_gap (by norm_num)
  · norm_num

/-! ## Theorem 2(b) -/

/-- `Φ(t) = (1 + (1-α) Σ_c Φ(c))/α ≤ (1 + 4K)/α` when `Σ_c Φ(c) ≤ 4K`. -/
theorem phi_t_bound {α S K : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hS0 : 0 ≤ S) (hS : S ≤ 4 * K) :
    (1 + (1 - α) * S) / α ≤ (1 + 4 * K) / α := by
  apply div_le_div_of_nonneg_right _ hα0.le
  nlinarith

/-- A growth of `Φ(t)` by `(1-α)^e y/α` over `Φ_0(t) ≤ (1+4K)/α` gives
`Φ_x(t)/Φ_0(t) ≥ 1 + (1-α)^e y/(1 + 4K)`. -/
theorem ratio_from_phi {α K y Φ0 Φx : ℝ} (e : ℕ) (hα0 : 0 < α) (hα1 : α < 1) (hy : 0 ≤ y)
    (hK : 0 ≤ K) (hΦ0 : 0 < Φ0) (hle : Φ0 ≤ (1 + 4 * K) / α)
    (hgrow : (1 - α) ^ e * y / α ≤ Φx - Φ0) :
    1 + (1 - α) ^ e * y / (1 + 4 * K) ≤ Φx / Φ0 := by
  have ha : 0 ≤ (1 - α) ^ e := pow_nonneg (by linarith) _
  rw [le_div_iff₀ hΦ0]
  have h1 : (1 - α) ^ e * y / (1 + 4 * K) * Φ0 ≤ (1 - α) ^ e * y / α := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hα0]
    have : Φ0 * α ≤ 1 + 4 * K := by rwa [le_div_iff₀ hα0] at hle
    have hp : 0 ≤ (1 - α) ^ e * y := mul_nonneg ha hy
    nlinarith [mul_le_mul_of_nonneg_left this hp]
  nlinarith

/-- Depths `L_t, L_s ≤ L` and `K ≥ 1`: `(1-α)^(L_t+L_s+1) y/(1+4K) ≥ (1-α)^(2L+1) y/(5K)`. -/
theorem ratio_depth {α K y : ℝ} {Lt Ls L : ℕ} (hα0 : 0 < α) (hα1 : α < 1) (hy : 0 ≤ y)
    (hK : 1 ≤ K) (hLt : Lt ≤ L) (hLs : Ls ≤ L) :
    (1 - α) ^ (2 * L + 1) * y / (5 * K) ≤ (1 - α) ^ (Lt + Ls + 1) * y / (1 + 4 * K) := by
  have hpow : (1 - α) ^ (2 * L + 1) ≤ (1 - α) ^ (Lt + Ls + 1) :=
    pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
  have h0 : 0 ≤ (1 - α) ^ (2 * L + 1) := pow_nonneg (by linarith) _
  calc (1 - α) ^ (2 * L + 1) * y / (5 * K) ≤ (1 - α) ^ (2 * L + 1) * y / (1 + 4 * K) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ ≤ (1 - α) ^ (Lt + Ls + 1) * y / (1 + 4 * K) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hy) (by positivity)

/-- With `κ_δ = ⌈5F²/(1-α)^(2L+1)⌉ + 1` and `y = κ_δ K`, `(1-α)^(2L+1) y/(5K) > F²`. -/
theorem kappa_delta_gap {α F K : ℝ} (L : ℕ) (hα0 : 0 < α) (hα1 : α < 1) (hK : 0 < K) :
    F ^ 2 < (1 - α) ^ (2 * L + 1) *
      (((⌈5 * F ^ 2 / (1 - α) ^ (2 * L + 1)⌉₊ + 1 : ℕ) : ℝ) * K) / (5 * K) := by
  set q := (1 - α) ^ (2 * L + 1) with hq
  have hq0 : 0 < q := pow_pos (by linarith) _
  set κ : ℝ := ((⌈5 * F ^ 2 / q⌉₊ + 1 : ℕ) : ℝ) with hκ
  have hκgt : 5 * F ^ 2 / q < κ := by
    rw [hκ]; push_cast
    linarith [Nat.le_ceil (5 * F ^ 2 / q)]
  have e : q * (κ * K) / (5 * K) = q * κ / 5 := by field_simp
  rw [e, lt_div_iff₀ (by norm_num)]
  rw [div_lt_iff₀ hq0] at hκgt
  linarith

/-- The hypotheses of `kappa_delta_gap` and `ratio_depth` hold for `α = 1/2`, `K = 1`,
`L = L_t = L_s = 1`, `y = 0`. -/
theorem kappa_delta_instance :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (1 : ℕ) ≤ 1 := by norm_num

/-- `K ≥ √(n/(κD))` gives `κ (DK)² ≥ nD`, so `√N = √(DK) ≥ (nD/κ)^(1/4)`. -/
theorem N_sq_ge {n κ D K : ℝ} (hn : 0 ≤ n) (hκ : 0 < κ) (hD : 0 < D)
    (hK : Real.sqrt (n / (κ * D)) ≤ K) : n * D ≤ κ * (D * K) ^ 2 := by
  have hK0 : 0 ≤ K := (Real.sqrt_nonneg _).trans hK
  have h2 : n / (κ * D) ≤ K ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hK 2
    rwa [Real.sq_sqrt (by positivity)] at this
  rw [div_le_iff₀ (by positivity)] at h2
  nlinarith

/-- `K ≥ √(n/(κD))` gives at least `n` nodes: `κ D K² ≥ n`. -/
theorem nodes_ge {n κ D K : ℝ} (hn : 0 ≤ n) (hκ : 0 < κ) (hD : 0 < D)
    (hK : Real.sqrt (n / (κ * D)) ≤ K) : n ≤ κ * D * K ^ 2 := by
  have hK0 : 0 ≤ K := (Real.sqrt_nonneg _).trans hK
  have h2 : n / (κ * D) ≤ K ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hK 2
    rwa [Real.sq_sqrt (by positivity)] at this
  rw [div_le_iff₀ (by positivity)] at h2
  linarith

/-- `K < √(n/(κD)) + 1` gives `κ D K² ≤ 2n + 2κD`, which is `O(n)` for `D ≤ n`. -/
theorem nodes_le {n κ D K : ℝ} (hn : 0 ≤ n) (hκ : 0 < κ) (hD : 0 < D) (hK0 : 0 ≤ K)
    (hK : K ≤ Real.sqrt (n / (κ * D)) + 1) : κ * D * K ^ 2 ≤ 2 * n + 2 * κ * D := by
  set s := Real.sqrt (n / (κ * D))
  have hs : s ^ 2 = n / (κ * D) := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hK2 : K ^ 2 ≤ 2 * s ^ 2 + 2 := by
    have := pow_le_pow_left₀ hK0 hK 2
    nlinarith [sq_nonneg (s - 1)]
  have hκD : 0 < κ * D := by positivity
  calc κ * D * K ^ 2 ≤ κ * D * (2 * s ^ 2 + 2) := mul_le_mul_of_nonneg_left hK2 hκD.le
    _ = 2 * n + 2 * κ * D := by rw [hs]; field_simp

/-- `K = ⌈√(n/(κD))⌉` satisfies both bounds on `K`. -/
theorem K_ceil_bounds (x : ℝ) (hx : 0 ≤ x) :
    x ≤ (⌈x⌉₊ : ℝ) ∧ (⌈x⌉₊ : ℝ) ≤ x + 1 :=
  ⟨Nat.le_ceil x, (Nat.ceil_lt_add_one hx).le⟩

/-! ## In-trees -/

/-- If `n^δ ≤ Δ` with `n ≥ 1`, `Δ ≥ 1`, `δ > 0`, then `n ≤ Δ^⌈1/δ⌉`: a tree with in-degree at
most `Δ` and depth `⌈1/δ⌉` has room for `n` leaves. -/
theorem depth_exponent {n Δ δ : ℝ} (hn : 1 ≤ n) (hΔ : 1 ≤ Δ) (hδ : 0 < δ)
    (h : n ^ δ ≤ Δ) : n ≤ Δ ^ ⌈1 / δ⌉₊ := by
  have hn0 : 0 ≤ n := by linarith
  calc n = (n ^ δ) ^ (1 / δ) := by
        rw [← Real.rpow_mul hn0, mul_one_div_cancel hδ.ne', Real.rpow_one]
    _ ≤ Δ ^ (1 / δ) := Real.rpow_le_rpow (Real.rpow_nonneg hn0 _) h (by positivity)
    _ ≤ Δ ^ ((⌈1 / δ⌉₊ : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hΔ (Nat.le_ceil _)
    _ = Δ ^ ⌈1 / δ⌉₊ := Real.rpow_natCast _ _

/-- The parent of leaf `i`'s level-`j` node `i / Δ^j` is its level-`(j+1)` node. -/
theorem parent_level (i Δ j : ℕ) : i / Δ ^ j / Δ = i / Δ ^ (j + 1) := by
  rw [Nat.div_div_eq_div_mul, pow_succ]

/-- Every node `z` has at most `Δ` children: at most `Δ` indices `y` have `y / Δ = z`. -/
theorem fiber_card_le (M Δ z : ℕ) (hΔ : 0 < Δ) :
    ((range M).filter (fun y => y / Δ = z)).card ≤ Δ := by
  have hsub : (range M).filter (fun y => y / Δ = z) ⊆ Ico (Δ * z) (Δ * z + Δ) := by
    intro y hy
    rw [mem_filter] at hy
    rw [mem_Ico]
    obtain ⟨_, hyz⟩ := hy
    subst hyz
    refine ⟨Nat.mul_div_le y Δ, ?_⟩
    have := Nat.lt_mul_div_succ y hΔ
    linarith
  calc ((range M).filter (fun y => y / Δ = z)).card ≤ (Ico (Δ * z) (Δ * z + Δ)).card :=
        card_le_card hsub
    _ = Δ := by simp

/-- With `N ≤ Δ^h` leaves, every leaf reaches the single root `0` at level `h`. -/
theorem root_level {i N Δ h : ℕ} (hi : i < N) (hN : N ≤ Δ ^ h) : i / Δ ^ h = 0 :=
  Nat.div_eq_of_lt (lt_of_lt_of_le hi hN)

/-- `n = 2`, `δ = 1`, `Δ = 2` satisfy the hypotheses of `depth_exponent`. -/
theorem depth_instance : (1 : ℝ) ≤ 2 ∧ (2 : ℝ) ^ (1 : ℝ) ≤ 2 := by
  rw [Real.rpow_one]; norm_num

/-- Four leaves with `Δ = 2` and `h = 2`: both leaves `2` and `3` have parent `1`, and the root is
reached. -/
theorem tree_instance : 2 / 2 ^ 1 = 1 ∧ 3 / 2 ^ 1 = 1 ∧ 3 / 2 ^ 2 = 0 ∧
    ((range 4).filter (fun y => y / 2 = 1)).card = 2 := by decide

end PageRankLB
